"""Recover Strassen completion blocks and test their shared factors across slices."""
from pathlib import Path
import itertools as it,collections as co,random,json
from fractions import Fraction as Q
import sympy as sp
from fmm_a1240_pole_packet_ranks import P,slices,mat_inv,mm,rank_dense
from fmm_a1324_joint_commutator_subspace_barrier import matlin,space,meet
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def supp(R):
    return {i*7+j:Q(v)for i,U in enumerate(R)for j,v in enumerate(U)if v}
def flatten(A,B):
    return {i*7+j:Q(u*v)for i,u in A.items()for j,v in B.items()}
def comm(A,B):
    C=mm(A,B);D=mm(B,A)
    return [[(a-b)%P for a,b in zip(u,v)]for u,v in zip(C,D)]
def fit(C,f):
    R=dependencies(C+[f],P)[1]
    d=next((x for x in R if x.get(len(C))),None)
    if d is None:return
    q=d.pop(len(C));a=pow(q,-1,P)
    return {i:-v*a%P for i,v in d.items()}
def model(R0,A,B):
    C0={}
    for i,j in it.combinations(range(len(A)),2):
        X,Y=A[i],A[j]
        r=comm(R0[i],R0[j])
        cols=[flatten(a,b)for a in Y for b in B[i]]+[{k:-v for k,v in flatten(a,b).items()}for a in X for b in B[j]]
        if len(dependencies(cols,P)[0])<8:continue
        Z=fit(cols,supp(r))
        if Z is None:return dict(kind='no off-diagonal decomposition',pair=[i,j])
        C0[j,i]=[[Z.get(2*a+b,0)for b in range(2)]for a in range(2)]
        C0[i,j]=[[Z.get(4+2*a+b,0)for b in range(2)]for a in range(2)]
    for i,j,k,l in it.permutations(range(len(A)),4):
        if not all(z in C0 for z in [(i,j),(k,j),(k,l),(i,l)]):continue
        U=mat_inv(C0[k,j])
        if U is None:continue
        V=mm(mm(C0[i,j],U),C0[k,l])
        if V!=C0[i,l]:
            return dict(kind='rectangle identity',indices=[i,j,k,l],blocks=[[l,m,C0[l,m]]for (l,m)in [(i,j),(k,j),(k,l),(i,l)]],test=V)
    return dict(kind='passes',blocks=len(C0))
def main():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    X={tuple(k):Q(v)for k,v in H['compact_tensor']};rng=random.Random(1325)
    R=[]
    for h in range(3):
      L=slices(X,H['shape'],h)
      for q in range(4):
        z=[rng.randrange(-5,6)for i in L];T=mat_inv(matlin(L,z))
        if T is None:continue
        U=[mm(A,T)for A in L]
        W=[[rng.randrange(-5,6)for i in L]for k in range(14)]
        X0=[matlin(U,w)for w in W];A=[];B=[];V=[];good=[]
        for i,X1 in enumerate(X0):
            C=None;E=None;wit=[]
            for j,Y in enumerate(X0):
                D=comm(X1,Y)
                if rank_dense(D)==4:
                    G,F=space(D,0),space(D,1)
                    C=G if C is None else meet(C,G)
                    E=F if E is None else meet(E,F)
                    wit.append(j)
            if C is None or min(len(C),len(E))<2:continue
            if len(C)==len(E)==2:
                A.append(C);B.append(E);V.append(X1);good.append([i,wit])
        T=model(V,A,B);T.update(mode=h,reference=z,slice_words=W,good=good)
        R.append(T)
        print(h,q,T['kind'],len(good),T.get('indices'),flush=True)
        if T['kind']!='passes':break
    with Path('FMM-A1325-rank9-offdiag-commutator-block-result.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
