"""Find new exact tangent directions in 21-product core, modulo obvious flips and ambient isotropy."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import residue,outer,pivots
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1371_realize_connected_contact_cascade import flip

def stabilize(T,d):
    A=[];N=[]
    for h in range(3):
        for i,j in it.product(range(d[h]),repeat=2):
            A.append({(*t[:h],i,*t[h+1:]):v for t,v in T.items()if t[h]==j})
            N.append((h,i,j))
    U,K=dependencies(A);return N,K

def tangents(S):
    d=tuple(map(len,marginal_pivots(tensor(S))))
    assert d==(13,13,13)
    P=marginal_pivots(tensor(S))
    T=[ [{i:F[h][t]for i,t in enumerate(P[h])if t in F[h]}for h in range(3)]for F in S]
    J=[];names=[]
    for i,F in enumerate(T):
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            for j in range(13):
                if h<2 and j==min(F[h]):continue
                q={}
                for u,v in it.product(F[a],F[b]):
                    k=tuple({h:j,a:u,b:v}[g]for g in range(3));q[k]=F[a][u]*F[b][v]
                names.append((i,h,j));J.append(q)
    F=[]
    for p in (101,65537,m.P):
        A,K=dependencies(J,p);F.append(dict(p=p,rank=len(A),columns=len(J),nullity=len(K)))
    A,K=dependencies(J)
    def gauge(Y):
        Q1=[]
        for i,F in enumerate(Y):
            R0=[V.copy()for V in F]
            for h in (0,1):
                k=min(T[i][h]);c=R0[h].get(k,0)/T[i][h][k]
                if c:
                    m.add(R0[h],T[i][h],-c);m.add(R0[2],T[i][2],c)
            Q1.append(R0)
        return {k:Q1[i][h][j]for k,(i,h,j)in enumerate(names)if Q1[i][h].get(j,0)}
    zero=lambda :[[{}for _ in range(3)]for _ in T]
    flips=[];FF=[]
    for h in range(3):
      for i,j in it.permutations(range(len(T)),2):
        if m.ray(T[i][h])!=m.ray(T[j][h]):continue
        X0,Y0=flip(T[i],T[j],h,Q(0));X1,Y1=flip(T[i],T[j],h,Q(1))
        D=zero()
        for k,U,V in [(i,X0,X1),(j,Y0,Y1)]:
            weights=[T[k][g][min(U[g])]/U[g][min(U[g])]for g in range(3)]
            assert weights[0]*weights[1]*weights[2]==1
            for g in range(3):
                W=V[g].copy();m.add(W,U[g],-1)
                D[k][g]={a:c*weights[g]for a,c in W.items()}
        flips.append(gauge(D));FF.append([h,i,j])
    X=stabilize(tensor(T),d);sym=[]
    for a0 in X[1]:
        D=zero()
        for k,c in a0.items():
            h,i,j=X[0][k]
            for w,U in enumerate(T):
                if q:=U[h].get(j,0):m.add(D[w][h],{i:q*c},1)
        sym.append(gauge(D))
    def evalp(W):
        R={}
        for i,c in W.items():m.add(R,J[i],c)
        assert not R
    for U in flips+sym:evalp(U)
    Pf=pivots(flips);Ps=pivots([*Pf.values(),*sym])
    Q0=[residue(W,Ps)for W in K];Q1=list(pivots(Q0).values())
    for U in Q1:evalp(U)
    print('jac exact',len(A),len(K),'flip',len(Pf),'stabilizer',len(X[1]),'combined',len(Ps),'nonstructural',len(Q1),flush=True)
    for W in Q1:print('tangent support',sorted({names[i][0]for i in W}),'vars',len(W),flush=True)
    return dict(exact=dict(rank=len(A),nullity=len(K),columns=len(J),flip_dim=len(Pf),stabilizer_dim=len(X[1]),combined=len(Ps),nonstructural=len(Q1)),mod=F,variables=names,
                basis_P=P,kernel=[[[i,str(v)]for i,v in W.items()]for W in Q1])
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json')
 D=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text());A=m.evaluation(m.A['base'])
 out=[]
 for label,T in [('new',S[-21:]),('stock',[A[j]for j in D['large']])]:
    print(label,flush=True);out.append(dict(seed=label,**tangents(T)))
 with Path('FMM-A1465-width21-nonnative-tangent-atlas-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':main()
