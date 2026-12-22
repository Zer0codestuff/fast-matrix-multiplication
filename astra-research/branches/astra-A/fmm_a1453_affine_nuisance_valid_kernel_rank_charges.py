"""Valid sequential opposite-axis charges uniform over all six free pin corrections."""
from pathlib import Path
import itertools as it,json,collections as co,time
import sympy as sp
from fractions import Fraction as Q
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1240_pole_packet_ranks import commutator
from fmm_a1451_high_degree_exact_koszul import k2

def contractions(T,d,h):
    a,b=(h+1)%3,(h+2)%3
    F=sp.zeros(d[a]*d[b],d[h])
    for t,v in T.items():F[t[a]*d[b]+t[b],t[h]]=v
    return F
def fulls(shape,E):
    R=[]
    for h,Z in E:
        if any(not any(v)for v in Z.values()):continue
        for i in range(shape[h]):
            L=[([int(j==i)for j in range(shape[g])]if g==h else Z[g])for g in range(3)]
            R.append({t:sp.prod(L[k][t[k]]for k in range(3))for t in it.product(*(range(len(W))for W in L))if all(L[k][t[k]]for k in range(3))})
    return R
def proj(T,d,E,h,P):
    T1=project(T,h,P);d1=list(d);d1[h]=len(P)
    E1=[(j,{g:([sp.Matrix(v).dot(q)for q in P]if g==h else v)for g,v in A.items()})for j,A in E]
    E1=[(j,A)for j,A in E1 if all(any(v)for v in A.values())]
    return T1,d1,E1
def charge(B,C,a,h):
    T,d,E,F=B;T1,d1,E1,F1=C
    assert h!=a and d[h]==d1[h]
    M=[contractions(Z,d1,h)for Z in [T1,*F1]]
    rows=set(tuple(m.row(i))for m in M for i in range(m.rows)if any(m.row(i)))
    X=sp.Matrix(list(rows))if rows else sp.zeros(0,d[h]);K=X.nullspace()
    if not K:return 0
    q=sp.Matrix.hstack(*K);P=contractions(T,d,h)*q
    W=[contractions(Z,d,h)*q for Z in F]
    F0=sp.Matrix.hstack(*W)if W else sp.zeros(P.rows,0)
    return sp.Matrix.hstack(F0,P).to_DM().rank()-F0.to_DM().rank()
def ranklo(T):
    V,J=reductions(T);d=list(map(len,J));X={k:Q(v)for k,v in V.items()}
    lower,_=commutator(X,d,15)
    for h in range(3):
        for p in range(1,d[h]):
            if any(z.denominator%2==0 for z in X.values()):continue
            R,_=k2(X,d,h,p);f=__import__('math').comb(d[h]-1,p);lower=max(lower,(R+f-1)//f)
    return d,lower
def main():
 H=next(A for A in json.loads(Path('FMM-A1429-dense-clean-completion-residuals-result.json').read_text())if A['idx']==4)
 T=readtensor(H['tensor']);d=H['shape'];E=[]
 for w in H['pin_vectors']:
    Z={int(i):list(map(sp.Rational,z))for i,z in w.items()};h=next(i for i in range(3)if i not in Z);E.append((h,Z))
 B=T,d,E,fulls(d,E)
 # Enumerate exactly one annihilated fixed factor per pin, plus full all-factor masks.
 tt=time.monotonic();rec=[];hist=co.Counter();best=0
 for a in it.product(*(sorted(Z)for h,Z in E)):
    if time.monotonic()-tt>85:break
    P=[sp.Matrix([E[j][1][h]for j,m in enumerate(a)if m==h]).nullspace()if h in a else None for h in range(3)]
    p=[h for h,W in enumerate(P)if W is not None]
    K={():B};V={}
    for n in range(1,len(p)+1):
      for I in it.combinations(p,n):
        C0=K[I[:-1]];F=proj(*C0[:3],I[-1],P[I[-1]]);K[I]=(*F,fulls(F[1],F[2]))
    C=K[tuple(p)];assert not C[2]
    e,lb=ranklo(C[0]);Q0=[]
    for r in it.permutations(p):
        last=();slots=[]
        for h in r:
            nxt=tuple(sorted((*last,h)))
            k=(last,h)
            if k not in V:V[k]=[charge(K[last],K[nxt],h,g)for g in range(3)if g!=h]
            slots.append((h,V[k]));last=nxt
        v=lb+sum(max(y)for h,y in slots)
        hist[v]+=1
        if v>best:
            best=v;Q0.append(slots);print('new',v,'projection',a,'after',e,'base',lb,'charges',slots,flush=True)
        if v>=15:break
    rec.append(dict(assignment=a,shape=e,rank=lb,best=best,certificates=Q0))
    if best>=15:break
 with Path('FMM-A1453-affine-nuisance-kernel-charge-result.json').open('x')as file:json.dump(dict(best=best,hist=hist,test=rec),file,indent=2)
if __name__=='__main__':main()
