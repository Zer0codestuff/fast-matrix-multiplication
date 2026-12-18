"""Merge true equal factor pairs after exact sign normalization; stream files."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import blake2b
from math import gcd,lcm
from pathlib import Path
import gzip,json,sys
HERE=Path(__file__).resolve().parent


def load(s):
    g,*shape,r=s.readline().split();assert g=='FMMQ1';return tuple(map(int,shape)),int(r)


def read(L):
    a=list(map(int,L.split()));w=F(*a[:2]);j=2;f=[]
    for i in range(3):
        n=a[j];f.append(tuple(zip(a[j+1:j+1+2*n:2],a[j+2:j+1+2*n:2],strict=True)));j+=1+2*n
    assert j==len(a);return w,tuple(f)


def norm(t):
    g=gcd(*(a for _,a in t));c=g if t[0][1]>0 else -g
    return tuple((i,x//c) for i,x in t),c


def digest(t):return blake2b((','.join(str(v) for p in t for v in p)).encode(),digest_size=16).digest()


def scan(p,j):
    G=defaultdict(list);a,b=(j+1)%3,(j+2)%3
    with gzip.open(p,'rt') as s:
        shape,n=load(s)
        for k,L in enumerate(s):
            _,f=read(L);u,c=norm(f[a]);v,d=norm(f[b]);G[digest(u)+digest(v)].append(k)
        assert k+1==n
    return shape,n,[q for q in G.values() if len(q)>1]


def normalize(S):
    den=lcm(*(x.denominator for x in S.values()));D=[(k,int(v*den)) for k,v in sorted(S.items()) if v]
    if not D:return F(0),[]
    g=gcd(*(a for k,a in D));return F(g,den),[(k,a//g) for k,a in D]


def combine(G,P,j):
    Q=defaultdict(F);a,b=(j+1)%3,(j+2)%3;U=V=None
    for k in G:
        w,f=P[k];x,i=norm(f[a]);y,t=norm(f[b]);U=x if U is None else U;V=y if V is None else V
        assert U==x and V==y,('nonidentical checksum collision',G,k)
        for u,v in f[j]:Q[u]+=w*i*t*v
    w,A=normalize(Q);r=[None]*3;r[j],r[a],r[b]=A,U,V
    return w,r


def write(out,w,r):
    nums=[w.numerator,w.denominator]
    for f in r:nums.extend([len(f),*(v for t in f for v in t)])
    out.write((' '.join(map(str,nums))+'\n').encode())


def go(p,j, expected=None):
    shape,n,G=scan(p,j);keys={k for group in G for k in group};P={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in keys:P[i]=read(L)
    Q={g[0]:combine(g,P,j) for g in G};new=n-len(keys)+sum(bool(q[0]) for q in Q.values())
    if expected is not None:assert expected==new,(n,new,[(k,len(v)) for k,v in enumerate(G)])
    name='x'.join(map(str,shape))+f'_m{new}_Q_pairmerged'
    with gzip.open(p,'rt') as s,open(HERE/f'{name}.txt.gz','wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=5) as z:
        load(s);z.write((' '.join(map(str,['FMMQ1',*shape,new]))+'\n').encode());n0=0
        for i,L in enumerate(s):
            if i not in keys:z.write(L.encode());n0+=1
            elif i in Q and Q[i][0]:write(z,*Q[i]);n0+=1
        assert n0==new
    summary=dict(input=p,output=f'{name}.txt.gz',factor=j,shape=shape,old_rank=n,rank=new,groups=G)
    (HERE/f'{name}.json').write_text(json.dumps(summary,indent=2));print(name,flush=True)

if __name__=='__main__':go(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else None)
