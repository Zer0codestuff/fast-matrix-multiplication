"""Public rational 4x4 48 variants: exact replay then gauge-invariant p=2 contractions."""
from itertools import product,combinations
from fractions import Fraction as F
import hashlib,math,json,collections
from pathlib import Path
import numpy as np
from verify_tensor import check
from invariant_gauge import norm

def val2(a):
    if not a:return 10000
    a=F(a);return (a.numerator&-a.numerator).bit_length()-(a.denominator&-a.denominator).bit_length()
def read_sms(path):
    raw=Path(path).read_bytes();head,*lines=[z for z in raw.decode('ascii').splitlines() if not z.lstrip().startswith('#') and z.strip()]
    m,n,*_=head.split();m=int(m);n=int(n)
    out=[[F(0)]*n for _ in range(m)]
    for row in lines:
        if not row.strip():continue
        i,j,v=row.split();i,j=int(i),int(j)
        if i==0:assert (i,j,F(v))==(0,0,0);break
        assert out[i-1][j-1]==0;out[i-1][j-1]=F(v)
    return out,hashlib.sha256(raw).hexdigest()
def trs(q,n=4):
    return [q[j*n+i] for i,j in product(range(n),repeat=2)]
def check_variant(key):
    rows,sha=zip(*(read_sms(Path('plinopt-inputs')/(key+'_'+k+'.sms')) for k in 'LRP'))
    A,B,C=rows
    if len(A)==16:A=list(zip(*A))
    if len(B)==16:B=list(zip(*B))
    if len(C)==16:C=list(zip(*C))
    assert len(A)==len(B)==len(C)==48
    orbit_ok=[]
    for ta,tb,tc in product((False,True),repeat=3):
        q=[(F(1),*([[(i,a) for i,a in enumerate(trs(vm) if tr else vm) if a] for tr,vm in zip((ta,tb,tc),trip)])) for trip in zip(A,B,C)]
        # Clear vector denominators as verify_tensor.read does.
        tmp=[]
        for w,*fs in q:
            g=[]
            for f in fs:
                d=math.lcm(*(z.denominator for _,z in f));w/=d
                g.append([(i,int(a*d)) for i,a in f])
            tmp.append((w,*g))
        out=check((4,4,4),tmp,'Q')
        if not out['violations']:orbit_ok.append(((ta,tb,tc),tmp))
    assert len(orbit_ok)==1,(key,len(orbit_ok))
    orient,q=orbit_ok[0]
    return q,dict(orient=orient,sha=sha)
def audit(q,P=2):
    n=len(q);norms=[norm(f,w) for w,*f in q];D=[]
    for j in range(3):
        M=np.zeros((n,16),dtype=np.int64)
        for k,(_,a) in enumerate(norms):
            for i,z in a[j]:M[k,i]=z
        D.append(M.reshape(n,4,4))
    U,V,W=D
    C=max(int(np.max(np.abs(a))) for a in D);assert 16**2*4*C**6<2**63
    Z=[val2(w) for w,_ in norms]
    singles={}
    for i,lev in enumerate(Z):
        if lev>=0:continue
        X=U[i]@V[i]@W[i];A=X.copy();w=norms[i][0]
        if 4**6*C**12>=2**63:continue # no powering in that overlarge case
        vals=[]
        for h in range(1,5):
            if h>1:A=A@X
            tr=w**h*int(np.trace(A));e=val2(tr)
            if e<0:vals.append((-e,h,str(tr)))
        if vals:
            e,h,tr=max(vals,key=lambda p:F(p[0],p[1]))
            singles[i]=[math.ceil(F(e,h)),h,tr]
    adj={i:[] for i in range(n)};edges={};full={i:[] for i in range(n)}
    for i,j in combinations(range(n),2):
        ll=norms[i][0]*norms[j][0]
        if val2(ll)>=0:continue
        aux=(i,j);best=None
        for a,b in product((0,1),repeat=2):
            A=U[i]@V[aux[a]]@W[aux[b]]
            B=U[j]@V[aux[1-a]]@W[aux[1-b]]
            for conn,K in [(True,int(np.trace(A@B))),(False,int(np.trace(A))*int(np.trace(B)))]:
                q=ll*K;v=val2(q)
                if v<0 and (best is None or v<best[0]):best=(v,a,b,conn,str(q))
        if best:
            edges[i,j]=best;adj[i].append(j);adj[j].append(i)
            if best[0]==Z[i]+Z[j]:full[i].append(j);full[j].append(i)
    # match dirty-clean full-weight edges, then a maximum no-overlap pair subset for remaining cases
    g={};blocked=set(singles)
    def augment(i,seen):
        for j in full[i]:
            if j in seen or Z[j]!=0:continue
            seen.add(j)
            if j not in g or augment(g[j],seen):g[j]=i;return True
        return False
    for i in sorted(range(n),key=lambda j:(Z[j],len(full[j]))):
        if Z[i]<0 and i not in blocked:augment(i,set())
    match=[]
    for i,j in g.items():
        p=tuple(sorted((i,j)));match.append((p,edges[p]));blocked.update(p)
    for (i,j),q in sorted(edges.items(),key=lambda x:x[1][0]):
        if i not in blocked and j not in blocked:match.append(((i,j),q));blocked.update([i,j])
    return dict(raw_profile=collections.Counter(Z),raw_total=sum(max(0,-v) for v in Z),singles=singles,
        edges=len(edges),strong_edges=len([e for e in edges.values() if e[0]<=-2]),pair_certs=sorted(match),
        lower_bad_count=len(singles)+len(match), lower_deficit=sum(b[0] for b in singles.values())-sum(item[1][0] for item in match))
out={}
for key in ('rational','accurate','accurate_261','201','canonical'):
    try:
        q,p=check_variant(key);v=audit(q);out[key]=dict(p,**v)
        print(key,{k:v[k] for k in ('raw_profile','raw_total','edges','strong_edges','lower_bad_count','lower_deficit')},flush=True)
    except AssertionError as e:
        print(key,'failed format/exact verification',str(e),flush=True)
with Path('gauge_plinopt48_result.json').open('x') as q:json.dump(out,q,indent=2);q.write('\n')
