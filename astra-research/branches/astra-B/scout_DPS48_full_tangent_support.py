"""Find sparse exact rational ambient tangent rays, not a rank exclusion."""
from pathlib import Path
from itertools import product
from random import Random
from fractions import Fraction as F
from math import lcm,gcd
from flint import nmod_mat,fmpq_mat
import sys,time,json
P=65521

def run(name,reps,cap=40):
    J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[];n=2304
    for X in J['vectors']:
        v=[0]*n
        for i,x in X:v[i]=int(x)
        K.append(v)
    d=len(K);terms=[]
    for r in range(48):
        X=[tuple(U[(a*48+r)*16+i]for U in K)for a,i in product(range(3),range(16))]
        Y,k=nmod_mat(X,P).rref();terms.append((X,[tuple(int(Y[i,j])for j in range(d))for i in range(k)]))
    R=Random(692593);fr=set(J['frozen_slots']);top={};g0=time.monotonic()
    def merge(A,B):
        X={i:list(v)for i,v in A.items()}
        for z in B:
            v=list(z)
            for i,r in sorted(X.items()):
                c=v[i]
                if c:v=[(a-c*b)%P for a,b in zip(v,r,strict=True)]
            if not any(v):continue
            if len(X)==d-1:return None
            i=next(i for i,v in enumerate(v)if v)
            c=pow(v[i],-1,P);v=[c*w%P for w in v]
            for j,r in X.items():
                c=r[i]
                if c:X[j]=[(a-c*b)%P for a,b in zip(r,v,strict=True)]
            X[i]=v
        return X
    def ray(X):
        assert len(X)==d-1
        z=next(i for i in range(d)if i not in X)
        return tuple((-X[i][z])%P if i in X else 1 for i in range(d))
    def fix(v,i):return all(sum(a*b for a,b in zip(w,v,strict=True))%P==0 for w in terms[i][1])
    for q in range(reps):
        O=list(range(48));R.shuffle(O)
        if q%4==0:O.sort(key=lambda i:len(terms[i][1]))
        if q%4==1:O.sort(key=lambda i:i not in fr)
        if q%4==2:O.sort(key=lambda i:i in fr)
        G={};used=[]
        for i in O:
            Y=merge(G,terms[i][1])
            if Y is not None:G=Y;used.append(i)
            if len(G)==d-1:break
        if len(G)!=d-1:continue
        L=ray(G)
        if L not in top:
            F0=[i for i in range(48)if fix(L,i)]
            top[L]=F0,used
    U=sorted(top.items(),key=lambda z:(-len(z[1][0]),-len(set(z[1][0])&fr),z[0]));out=[]
    for L,(F0,used)in U[:cap]:
        A=fmpq_mat([w for i in used for w in terms[i][0]]);B,k=A.rref()
        if k!=d-1:continue
        pc=[next(i for i in range(d)if B[j,i])for j in range(k)];ff=next(i for i in range(d)if i not in pc);v=[F(0)]*d;v[ff]=F(1)
        for j,i in enumerate(pc):v[i]=-F(int(B[j,ff].numerator),int(B[j,ff].denominator))
        assert tuple(x.numerator*pow(x.denominator,-1,P)%P for x in v)==L
        X=[i for i in range(48)if all(sum(a*b for a,b in zip(w,v,strict=True))==0 for w in terms[i][0])];assert X==F0
        den=lcm(*(x.denominator for x in v));z=[int(x*den)for x in v];g=gcd(*z);z=[v//g for v in z]
        row=dict(fixed_terms=X,fixed_frozen=len(set(X)&fr),changed=48-len(X),changed_frozen=len(fr-set(X)),coords=list(map(str,z)),terms_used=used)
        out.append(row)
    O=dict(name=name,prime=P,trials=reps,distinct_rays=len(U),top=out,seconds=time.monotonic()-g0,scope='greedy exact-lift support search in the fixed ambient quotient chart; no maximality theorem')
    Path(f'DPS48-FULL-TANGENT-{name}-SPARSE-SCOUT.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='top'else [{q:w for q,w in a.items()if q not in ('fixed_terms','terms_used')}for a in v[:12]]for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 600)
