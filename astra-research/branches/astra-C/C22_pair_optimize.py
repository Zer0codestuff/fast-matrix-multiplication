"""Exact rank lowering in a paired-column dependency space over Q.
Finite-field fingerprints locate pivots; every dependency/lowering is checked over Q.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import gzip, json, math, sys, subprocess
from lita_exact_block_rank import BASE,OLD,normalize,write,dense,add,chart

PRIMES=(1000000007,1000000009)

def wire_read(f):
    with gzip.open(f,'rt') as g:
        h=g.readline().split();dat=[]
        for l in g:
            vals=list(map(int,l.split()));w=F(*vals[:2]);j=2;T=[]
            for i in range(3):
                k=vals[j];j+=1;v=tuple(vals[j:j+2*k]);j+=2*k;T.append(v)
            dat.append((w,*T))
    assert len(dat)==int(h[4]);return tuple(map(int,h[1:4])),dat

def rational(x,p):
    a,b,u,v=p,x,0,1
    while 2*b*b>p:
        cof=a//b;a,b=b,a-cof*b;u,v=v,u-cof*v
    if not v or 2*v*v>p or math.gcd(b,v)!=1:raise ArithmeticError('rational outside bound')
    assert (b-v*x)%p==0
    return F(b,v)

def crt(a,b):
    p,q=PRIMES;return a+((b-a)*pow(p,-1,q)%q)*p

def extract(D,axis,one,two):
    assert one['free']==two['free'],(axis,one['free'],two['free'])
    h=[]
    for i,(V1,V2) in enumerate(zip(one['basis'],two['basis'])):
        a,b=dict(V1),dict(V2);v={k:rational(crt(a.get(k,0),b.get(k,0)),math.prod(PRIMES)) for k in a.keys()|b.keys()}
        check(D,axis,v);h.append(v)
    return h

def check(D,axis,v):
    a,b=(axis+1)%3,(axis+2)%3;den=math.lcm(*(w.denominator for w in v.values()));W={}
    for i,z in v.items():
        U,V=dense(D[i][1+a]),dense(D[i][1+b]);q=int(z*den)
        for l,p in U.items():
            for m,k in V.items():
                t=(l,m);z=W.get(t,0)+p*k*q
                if z:W[t]=z
                else:W.pop(t,None)
    assert not W,(axis,len(W),list(W.items())[:2]);return True

def inverse(A):
    d=len(A);B=[list(r)+[F(int(j==i)) for j in range(d)] for i,r in enumerate(A)]
    for i in range(d):
        j=next((k for k in range(i,d) if B[k][i]),None)
        if j is None:return None
        B[i],B[j]=B[j],B[i];v=B[i][i];B[i]=[x/v for x in B[i]]
        for k,r in enumerate(B):
            if k!=i and r[i]:B[k]=[x-r[i]*y for x,y in zip(r,B[i])]
    return [r[d:] for r in B]

def raw_rows(D,axis,V):
    z={}
    for j,w in enumerate(V):
        for i,v in w.items():z.setdefault(i,[F(0)]*len(V))[j]=v
    return {i:(u,{k:v*D[i][0] for k,v in dense(D[i][ax+1]).items()}) for ax in [axis] for i,u in z.items()}

def partition(rows):
    G=defaultdict(list)
    for i,(x,y) in rows.items():
        scale=next(t for t in x if t)
        q=(tuple(t/scale for t in x),tuple((k,v/scale) for k,v in y.items()))
        G[q].append(i)
    return G

def projective_fingers(rows):
    # Full (kernel-coordinate, weighted-free-factor) tuples are sampled on two primes.
    out=[];r=Random(190115)
    for p in (65521,65519):
        hi=next(iter(rows))[0]
        nx=len(hi);ny=1+max(max(q for q,_ in B) for A,B in rows)
        R=[[r.randrange(p) for _ in range(nx+ny)] for _ in range(3)]
        def to_mod(y):return int(y.numerator)*pow(int(y.denominator),-1,p)%p
        proj=[]
        for A,B in rows:
            coeff=[(i,to_mod(v)) for i,v in enumerate(A) if v]+[(nx+j,to_mod(v)) for j,v in B]
            proj.append([sum(a*h[j] for j,a in coeff)%p for h in R])
        out.append(proj)
    return out

def plan(D,axis,V,nkeep=5):
    rows=raw_rows(D,axis,V);G=partition(rows);d=len(V)
    keys=list(G);N=len(keys)
    if d==1:
        return [(len(G[r]),[G[r][0]]) for r in sorted(keys,key=lambda q:-len(G[q]))[:nkeep]]
    if d!=2:raise ValueError(f'not yet optimizing dimension {d}')
    A,B=projective_fingers(keys);inp=str(N)+'\n'+'\n'.join(' '.join(map(str,a+b)) for a,b in zip(A,B))+'\n'
    p=subprocess.run([str(BASE/'projective_lines.run')],input=inp,text=True,stdout=subprocess.PIPE,check=True)
    pot={}
    def addpair(s,t,score):
        if s==t:return
        if keys[s][0][0]*keys[t][0][1]==keys[t][0][0]*keys[s][0][1]:return
        pair=tuple(sorted((G[keys[s]][0],G[keys[t]][0])));pot[pair]=max(pot.get(pair,0),score)
    naive=sorted(range(N),key=lambda j:-len(G[keys[j]]))[:min(36,N)]
    dirs=defaultdict(list)
    for i,k in enumerate(keys):dirs[k[0]].append(i)
    for v in dirs.values():v.sort(key=lambda i:-len(G[keys[i]]))
    ds=sorted(dirs.values(),key=lambda z:-len(G[keys[z[0]]]))[:12]
    for u,v in combinations(ds,2):
        for s,t in ((s,t) for s in u[:8] for t in v[:8]):addpair(s,t,len(G[keys[s]])+len(G[keys[t]]))
    for s,t in combinations(naive,2):addpair(s,t,len(G[keys[s]])+len(G[keys[t]]))
    for l in p.stdout.splitlines():
        Q=sorted(map(int,l.split()),key=lambda i:-len(G[keys[i]]));z=sum(len(G[keys[i]]) for i in Q)
        for s,t in combinations(Q[:5],2):addpair(s,t,z)
    return [(v,list(k)) for k,v in sorted(pot.items(),key=lambda z:(-z[1],z[0]))[:nkeep]]

def apply(D,axis,V,P):
    R=raw_rows(D,axis,V);U=inverse([R[i][0] for i in P]);assert U is not None
    X=[R[i][1] for i in P];res=[];dead=[]
    for i,r in enumerate(D):
        if i not in R:res.append(r);continue
        a,B=R[i];B=B.copy();q=[sum(x*y for x,y in zip(a,col)) for col in zip(*U)]
        for c,h in zip(q,X):
            if c:add(B,h,-c)
        z,w=normalize(B)
        if not w:dead.append(i);continue
        f=list(r[1:]);f[axis]=z;res.append((w,*f))
    assert set(P).issubset(dead)
    return res,dead

def external_scan(f,d):
    z=[]
    for j in PRIMES:
        cache=BASE/f'{f.name.removesuffix(chr(46)+"txt.gz")}-p{j}-kernel.json'
        if cache.exists():y=json.loads(cache.read_text())
        else:
            result=subprocess.run([str(BASE/f'pair_kernel_C22_p{j}.run'),str(f)],check=True,text=True,capture_output=True)
            y=json.loads(result.stdout);cache.write_text(result.stdout);print(str(f.name),j,result.stderr.strip(),flush=True)
        z.append(y)
    return [extract(d,i,z[0][i],z[1][i]) for i in range(3)]

def main():
    f=Path(sys.argv[1]);axis=int(sys.argv[2]);suffix=sys.argv[3] if len(sys.argv)>3 else 'best';dims,D=wire_read(f)
    j=[BASE/f'C-FMM-23-C22-pair-kernel-p{p}.jsonl' for p in PRIMES]
    if f.name in ['22x28x28_m9130_patched_C22_Q.txt.gz','22x28x28_m9131_raw_C22_Q.txt.gz']:
        index=int('patched' in f.name);M=[json.loads(i.read_text().splitlines()[index]) for i in j]
        V=extract(D,axis,M[0][axis],M[1][axis]);
    else:V=external_scan(f,D)[axis]
    print('parameters',f.name,axis,len(V),flush=True)
    if not V:return
    Z=plan(D,axis,V,8)
    candidates=[]
    for score,P in Z:
        R,dead=apply(D,axis,V,P);candidates.append((len(dead),len(R),P,dead,R));print('candidate',score,P,len(dead),flush=True)
    g,n0,P,K,Y=max(candidates,key=lambda x:x[0]);out=BASE/f'{dims[0]}x{dims[1]}x{dims[2]}_m{n0}_C22_axis{axis}_{suffix}_Q.txt.gz'
    write(out,dims,Y)
    rec=dict(input=f.name,output=out.name,axis=axis,deleted=g,pivots=P,terms_removed=K,search=[dict(p=v[2],deleted=v[0]) for v in candidates])
    with (BASE/('C-FMM-23-optimize-'+suffix+'-axis'+str(axis)+'.json')).open('x') as q:json.dump(rec,q,indent=2);q.write('\n')

if __name__=='__main__':main()
