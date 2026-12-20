"""Dense full-Hadamard-Gram null relations by CRT and complete exact replay."""
from pathlib import Path
from math import lcm,isqrt
from fractions import Fraction as F
from collections import Counter
import gzip,json,sys,time
from install_E51_column_aggregate import load,read
from E35_masked_pair_gram_probe import gram,apply
from E35_odd_triangle_star_potential_materialize import verify

def rational(a,m):
    r,s=m,a;u,v=0,1;b=isqrt(m//2)
    while abs(s)>b:
        q=r//s;r,s=s,r-q*s;u,v=v,u-q*v
    if not v or abs(v)>b:return None
    x=F(s,v)
    if (x.numerator-x.denominator*a)%m:return None
    return x

def verify_pair(U,k,W):
    a,b=(k+1)%3,(k+2)%3
    x=lcm(*(c.denominator for j in W for q,c in U[j][1][a]))
    y=lcm(*(c.denominator for j in W for q,c in U[j][1][b]))
    z=lcm(*(c.denominator for c in W.values()));S={};n=0
    for j,c in W.items():
        w=int(c*z);A=tuple((idx,int(v*x)*w)for idx,v in U[j][1][a]);B=tuple((q,int(v*y))for q,v in U[j][1][b]);n+=len(A)*len(B)
        for i,v in A:
            for t,u in B:
                q=(i,t);S[q]=S.get(q,0)+u*v
    return not any(S.values()),len(S),n

def run(cert,k=1):
    p=Path(cert);J=json.loads(p.read_bytes());src=Path(J['physical']['archive']);M=[J[v+'_holes']for v in 'ABC'];t0=time.monotonic()
    with gzip.open(src,'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(U)
    W=None;out=[];m=1
    for p0 in (65521,1000003,1000033,999983,1000037,1000039):
        A=gram(U,S,k,p0);N,z=A.nullspace();del A
        q=dict(prime=p0,nullity=z,seconds=time.monotonic()-t0);out.append(q);print(q,flush=True)
        if z!=1:continue
        X=[int(N[i,0])for i in range(r)];first=next(i for i,v in enumerate(X)if v)
        if W is not None and pivot!=first:continue
        f=pow(X[first],-1,p0);X=[v*f%p0 for v in X];pivot=first
        if W is None: m=p0;W=X
        else:
            c=pow(m,-1,p0);W=[a+m*((b-a)*c%p0)for a,b in zip(W,X,strict=True)];m*=p0
        T={i:rational(a,m)for i,a in enumerate(W)if a}
        if any(c is None for c in T.values()):continue
        assert T[pivot]==1;yes,rows,summands=verify_pair(U,k,T);q.update(candidate_support=len(T),rows=rows,summands=summands,pass_exact=yes)
        if not yes:continue
        V=apply(U,k,[(pivot,tuple((j,-c)for j,c in T.items()if j!=pivot))])
        name='x'.join(map(str,S))+f'_m{len(V)}_Q_B-ODD-POTENTIAL-STAR-EXACT-DENSE-PAIR-from{r}'
        H=verify(S,V,name,M);H=dict(shape=S,rank=len(V),original=r,certificate=cert,physical=H,mode=k,pivot=pivot,relation=[(j,str(c))for j,c in T.items()],probes=out,**{v+'_holes':J[v+'_holes']for v in 'ABC'})
        Path(name+'-certificate.json').write_text(json.dumps(H,indent=2)+'\n');print({k:v for k,v in H.items()if k not in ('relation','A_holes','B_holes','C_holes')},flush=True);return
    p.with_name(p.name.removesuffix('-certificate.json')+'-dense-lift-scout.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 1)
