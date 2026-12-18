"""Find new external shared-leg contacts reachable without degrading a local Smith profile."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from pathlib import Path
import math,json,sys
from verify_tensor import read
from invariant_gauge import val3
from next_double_flip import primitive
sys.path.insert(0,str(Path('../astra-A').resolve()))
import fmm_a26_integral_smith_basis as S

def echelon(B):
    K={}
    for i,sp in enumerate(B):
        x={j:F(z) for j,z in enumerate(sp) if z}
        tag=[F(int(i==j)) for j in range(len(B))]
        while x:
            a=min(x);u=x[a]
            if a not in K:
                K[a]=({j:z/u for j,z in x.items()},[b/u for b in tag]);break
            y,t=K[a];tag=[a-u*b for a,b in zip(tag,t)]
            for j,c in y.items():
                z=x.get(j,0)-u*c
                if z:x[j]=z
                else:x.pop(j,None)
        assert x
    return K

def membership(Q,z,t):
    v={i:F(x) for i,x in z};b=[F(0)]*t
    while v:
        a=min(v);u=v[a]
        if a not in Q:return None
        y,w=Q[a];b=[c+u*d for c,d in zip(b,w)]
        for j,c in y.items():
            z=v.get(j,0)-u*c
            if z:v[j]=z
            else:v.pop(j,None)
    return b
def run(path):
    d,tt,r,l,h=read(path);n,m,p=d;N=(n*m,m*p,p*n)
    T=[]
    for wt,*f in tt:
        fs=[]
        for F0 in f:
            a,b=primitive(F0);fs.append(a);wt*=b
        T.append((wt,tuple(fs)))
    G=[]
    for s in range(3):
        q=defaultdict(list)
        for i,(_,a) in enumerate(T):q[a[s]].append(i)
        G.append(q)
    result=[]
    for s in range(3):
     v,w=(s+1)%3,(s+2)%3
     for a,ids in G[s].items():
      k=len(ids)
      if k<2:continue
      A=[[F(0)]*N[w] for _ in range(N[v])]
      for i in ids:
        wt,f=T[i]
        for j,c in f[v]:
            for q,z in f[w]:A[j][q]+=wt*c*z
      D=math.lcm(*(x.denominator for row in A for x in row));P=[[int(x*D) for x in row] for row in A]
      e,B,C=S.smith(P);assert len(e)==k
      ev=[val3(F(x,D)) for x in e]
      for mode,U in ((v,B),(w,C)):
        K=echelon(U)
        support={j for b in U for j,a in enumerate(b) if a}
        for z,others in G[mode].items():
            if any(z==T[i][1][mode] for i in ids):continue
            if any(i not in support for i,_ in z):continue
            assert not(set(others)&set(ids))
            bb=membership(K,z,k)
            if bb is None:continue
            assert all(x.denominator==1 for x in bb)
            t=max(ev[j]-val3(x) for j,x in enumerate(bb) if x)
            ok=[j for j,x in enumerate(bb) if x and ev[j]==t and val3(x)==0]
            result.append(dict(group=ids,axis=s,requested_axis=mode,external_ids=others,coeff=list(map(int,bb)),threshold=t,
                       smith=ev,can_attach_without_deficit=int(bool(ok)),admissible_axis_positions=ok))
    return dict(input=Path(path).name,sha=h,external_lines=len(result),admissible_lines=sum(r['can_attach_without_deficit'] for r in result),rows=result)

Z=[run(p) for p in sys.argv[2:]]
with Path(sys.argv[1]).open('x') as q:json.dump(Z,q,indent=2);q.write('\n')
print(json.dumps([{k:r[k] for k in ('input','external_lines','admissible_lines')} for r in Z]))
