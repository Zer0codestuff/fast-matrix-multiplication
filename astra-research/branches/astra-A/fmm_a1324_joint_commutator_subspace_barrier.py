"""Simultaneous upper-support obstructions beyond single commutator ranks."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,random,json
from fmm_a1240_pole_packet_ranks import P,slices,mat_inv,mm,rank_dense,ratpol_comb
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def matlin(L,c):
    return [[sum(w*T[i][j]for w,T in zip(c,L))%P for j in range(len(L[0]))]for i in range(len(L[0]))]
def space(M,h):
    L=M if h else list(zip(*M))
    U=[{i:Q(v)for i,v in enumerate(R)if v}for R in L]
    p,K=dependencies(U,P);D={max(x)for x in K}
    return [V for i,V in enumerate(U)if i not in D]
def meet(A,B):
    p,K=dependencies(A+B,P);Q0=[]
    for z in K:
        R=co.defaultdict(int)
        for i,v in z.items():
            if i<len(A):
                for j,u in A[i].items():R[j]=(R[j]+int(u)*v)%P
        Q0.append({k:Q(x)for k,x in R.items()if x})
    return Q0
def maxcase(T,d,need):
    rng=random.Random(1324);R=[]
    C=co.Counter()
    for h in range(3):
        q=min(d[(h+1)%3],d[(h+2)%3]);s0=need-1-q
        if s0<0:continue
        L=slices(T,d,h)
        refs=[[rng.randrange(-5,6)for i in L]for k in range(12)]
        for z in refs:
            A=matlin(L,z);V=mat_inv(A)
            if not V:continue
            R0=[mm(B,V)for B in L]
            vectors=[([int(j==i)for j in range(len(L))],B)for i,B in enumerate(R0)]
            vectors.extend((c,matlin(R0,c))for c in [[rng.randrange(-5,6)for i in L]for k in range(12)])
            for j,(u,X) in enumerate(vectors):
                spans=[None,None]
                E=[]
                for k,(v,Y) in enumerate(vectors):
                    W=mm(X,Y);Z=mm(Y,X);D=[[(a-b)%P for a,b in zip(C,F)]for C,F in zip(W,Z)]
                    rk=rank_dense(D);C[str((h,rk))]+=1
                    if rk>2*s0:return dict(mode=h,reference=z,fixed=u,test=v,comm_rank=rk,r=q,reason='individual'),C
                    if rk==2*s0:
                        E.append(v)
                        for i in range(2):
                            V0=space(D,i)
                            spans[i]=V0 if spans[i]is None else meet(spans[i],V0)
                        if min(map(len,spans))<s0:
                            return dict(mode=h,reference=z,fixed=u,rankmaximal_tests=E,colrow_intersections=list(map(len,spans)),r=q,reason='intersection'),C
            break
    return None,C
def main():
    H=json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text());R=[]
    for E in H:
        if E['rank_lower']>=E['old']:continue
        T={tuple(k):Q(v)for k,v in E['compact_tensor']}
        c,h=maxcase(T,E['shape'],E['old'])
        print(E['index'],c,dict(h),flush=True);R.append(dict(index=E['index'],certificate=c,counts=h))
    with Path('FMM-A1324-joint-commutator-subspace-barrier-result.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
