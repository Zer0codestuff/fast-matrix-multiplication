"""Find finite-field rank drops in whole common-factor blocks, not just equal pairs."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
import json,sys,math
import modular_pair_pruning as q
from e12_circuit import circuit
from evaluate_mod_fmm import clone

class SparseRows:
 def __init__(self,C,p):self.C=C;self.p=p;self.memo={0:{}}
 def row(self,j):
    X=self.memo;C=self.C;p=self.p;s=1 if j>=0 else -1;j=abs(j)
    if j not in X:
        if j<=C.n:X[j]={j-1:1}
        else:
            k,a,b=C.code[j];B={}
            for u,v in [(a,1),(b,1)] if k=='A' else [(a,b)]:
                for i,z in self.row(u).items():
                    r=(B.get(i,0)+z*v)%p
                    if r:B[i]=r
                    else:B.pop(i,None)
            X[j]=B
    return X[j] if s>0 else {i:(-v)%p for i,v in X[j].items()}

def chart(cols,p):
    Q=[];lead=[];A=[]
    for col in cols:
        v=col.copy();x={}
        for i,k in enumerate(lead):
            h=v.get(k,0)
            if h:
                x[i]=h
                for j,q in Q[i].items():
                    z=(v.get(j,0)-h*q)%p
                    if z:v[j]=z
                    else:v.pop(j,None)
        if v:
            k=min(v);h=v[k];y=pow(h,-1,p)
            x[len(lead)]=h;lead.append(k);Q.append({j:q*y%p for j,q in v.items()})
        A.append(x)
    return Q,A,lead

def stats(T,S,p):
    R=[SparseRows(t,p) for t in T];C=Counter();L=[]
    for f in range(3):
        J=[j for j in range(3) if j!=f];V=defaultdict(list)
        for w,*s in S:V[s[f]].append((w,*[s[j] for j in J]))
        for z,B in V.items():
            n=len(B)
            if n<2:continue
            u,v=(R[j] for j in J)
            U,A,ix=chart([u.row(a) for w,a,b in B],p)
            W,D,jx=chart([v.row(b) for w,a,b in B],p)
            M=[defaultdict(int) for _ in W]
            for (w,x,y),a,b in zip(B,A,D,strict=True):
                for i,k in a.items():
                    for j,r in b.items():M[j][i]=(M[j][i]+k*r*w)%p
            D0=[{i:q for i,q in r.items() if q} for r in M];V0,K,l0=chart(D0,p);rank=len(l0)
            C[f,n,rank]+=1
            if rank<n:
                L.append(dict(shared_phase=f,common_signal=z,old=n,new=rank,
                    modes=J,pvs=[len(U),len(W)],indices=B,
                    left_coordinates=[sorted(x.items()) for x in A],
                    right_coordinates=[sorted(x.items()) for x in D],
                    merged_chart=[sorted(x.items()) for x in V0],
                    right_chart=[sorted(x.items()) for x in K]))
    return [(f,n,r,k) for (f,n,r),k in sorted(C.items())],L

def run(d,v,p):
    assert p>3 and all(p%q for q in range(2,math.isqrt(p)+1)) and d%p not in ({0,1,2,4} if v=='homogeneous' else {0,1,2})
    if v=='e20':shape,T,out,W,*_=circuit(d,variant=v)
    else:
        from c26_circuit import compile
        shape,T,out,W,*_=compile(d,v,integral=True)
    U,O=zip(*(clone(t,o,p) for t,o in zip(T,out,strict=True)),strict=True)
    def mod(x):f=F(x);return f.numerator*pow(f.denominator,-1,p)%p
    S=list(zip(map(mod,W),*O));r0=len(S);S,profiles=q.normalize(U,S,p,71103)
    data,drop=stats(U,S,p)
    D=dict(shape=shape,d=d,variant=v,prime=p,rank_before=r0,modes=data,lower_block_ranks=drop,
           projective_classification=profiles,claim='exact rank of every repeated-one-factor block; independent block savings are not automatically additive')
    Path(f'FMM-FIELD-COMMON-FACTOR-d{d}-{v}-p{p}.json').write_text(json.dumps(D,indent=2)+'\n')
    print({k:v if k!='lower_block_ranks' else v[:3] for k,v in D.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
