"""Necessary complementary invariant three-spaces for saturated rank12 quotient."""
import itertools as it,json,random
from pathlib import Path
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fractions import Fraction as Q

def alg_dim(B):
    K={};F=[]
    def add(M):
        a={i:v%P for i,v in enumerate(it.chain(*M))if v%P}
        while a:
            j=min(a);z=a[j]
            if j not in K:
                iv=pow(z,-1,P);K[j]={i:v*iv%P for i,v in a.items()};F.append(M);return True
            for i,v in K[j].items():
                q=(a.get(i,0)-z*v)%P
                if q:a[i]=q
                else:a.pop(i,None)
        return False
    add([[int(i==j)for j in range(6)]for i in range(6)])
    for M in F:
        for B0 in B:add(mm(M,B0))
        if len(F)==36:break
    return len(F)

def main():
    T=exact();T.pop((9,9,9));R=[]
    rr=random.Random(7467238)
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        M=[[[int(T.get(tuple((k if g==h else i if g==a else j)for g in range(3)),0))%P for j in range(9)]for i in range(9)]for k in range(8)]
        def draw(w):return [[sum(x*V[i][j]for x,V in zip(w,M))%P for j in range(9)]for i in range(9)]
        D=[]
        for j in range(100):
            w,u,v=[[rr.randint(-3,3)for _ in range(8)]for _ in range(3)]
            S0=mat_inv(draw(w))
            if S0 is None:continue
            X,Y=mm(draw(u),S0),mm(draw(v),S0)
            def comm(A,B):return [[(v-w)%P for v,w in zip(x,y)]for x,y in zip(mm(A,B),mm(B,A))]
            K=comm(X,Y)
            c,ker=dependencies([{i:Q(v[i])for i in range(9)if v[i]}for v in zip(*K)],P)
            if len(c)!=6:continue
            rows=sorted(c)
            J=[K[i]for i in rows];c,ker=dependencies([{i:Q(x)for i,x in enumerate(row)if x}for row in J],P)
            cols=sorted(c);B0=mat_inv([[K[i][j]for j in cols]for i in rows]);assert B0
            R0=[[mm([[K1[i][j]for j in cols]for i in rows],B0)for W in M for K1 in [comm(Z,mm(W,S0))]]for Z in (X,Y)]
            dims=[alg_dim(A)for A in R0]
            print(h,j,dims,flush=True)
            D.append(dict(reference=w,x=u,y=v,rows=rows,cols=cols,dims=dims,mod=P))
            if len(D)>=8 or max(dims)==36:break
        R.append(dict(axis=h,checks=D))
    with Path('FMM-A1539-C-L-commutator-extension-flags-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
