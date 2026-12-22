"""Explicit linear/cubic certificates for physical 11-/12-packet cores."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1409_physical_core_quadratic_rank_two_clique_certificate import solve
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fractions import Fraction as Q
def det3(X,R,C):
    Z={}
    for p,s in (((0,1,2),1),((0,2,1),-1),((1,0,2),-1),((1,2,0),1),((2,0,1),1),((2,1,0),-1)):
        for t in it.product(*(X[r][C[i]].items()for r,i in zip(R,p))):
            a=tuple(sorted(q[0]for q in t));v=s*t[0][1]*t[1][1]*t[2][1]+Z.get(a,0)
            if v:Z[a]=v
            else:Z.pop(a,None)
    return Z
def main():
 H=json.loads(Path('FMM-A1431-physical-thirteen-packet-cores-result.json').read_text());W=[]
 for idx in (11,12):
    F=next(a for a in H if a['packet_count']==idx);d=F['peeled_shape']
    h=d.index(max(d));a,b=(h+1)%3,(h+2)%3;n=d[h];X={tuple(t):sp.Rational(v)for t,v in F['peeled']};x=sp.symbols('x:'+str(n))
    M=sp.zeros(d[a],d[b]);A=sp.zeros(d[h],d[a]*d[b]);D=[[{}for j in range(d[b])]for i in range(d[a])]
    for t,v in X.items():
        M[t[a],t[b]]+=x[t[h]]*v;A[t[h],t[a]*d[b]+t[b]]=v
        D[t[a]][t[b]][t[h]]=Q(v)
    assert A.rank()==n
    if idx==11:
        L=solve(M,x,2,[x[3]**2,x[4]**2]);W.append(dict(packet=idx,shape=d,degree2_list=L))
        continue
    E={}
    for I,J in it.product(it.combinations(range(M.rows),3),it.combinations(range(M.cols),3)):
        Z=det3(D,I,J)
        if not Z:continue
        p=min(Z);v=Z[p];k=tuple(sorted((i,c/v)for i,c in Z.items()))
        E.setdefault(k,dict(rows=I,cols=J,coefficient=str(1/v)))
    Q0=[tuple(i)for i in it.combinations_with_replacement(range(n),3)];N={p:i for i,p in enumerate(Q0)}
    V=[{N[p]:v for p,v in L}for L in E]
    P,K=dependencies(V)
    units=[]
    from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
    d3=[V[i]for i in P]
    e0=list(E.values())
    for i,p in enumerate(Q0):
        C=coordinate_target(d3,{i:Q(1)})
        if C is not None:
            R=[dict(e0[P[j]],coefficient=str(Q(e0[P[j]]['coefficient'])*v))for j,v in C.items()]
            units.append(dict(monomial=p,proof=R))
    print('cubic span',len(V),'rank',len(P),'units',len(units),[z['monomial'] for z in units if len(set(z['monomial']))==1],flush=True)
    k2=[i for i in range(n)if any(tuple(z['monomial'])==(i,i,i)for z in units)]
    print('x forced zero rank<=2',k2,flush=True)
    C2={}
    for I,J in it.product(it.combinations(range(M.rows),2),it.combinations(range(M.cols),2)):
        z=sp.expand(M[I[0],J[0]]*M[I[1],J[1]]-M[I[0],J[1]]*M[I[1],J[0]])
        if z:C2.setdefault(sp.Poly(z,*x).monic().as_expr(),(I,J))
    W.append(dict(packet=idx,shape=d,degree3_rank=len(P),degree3_units=units,degree2=[dict(rows=I,cols=J,monic=str(p))for p,(I,J)in C2.items()]))
 with Path('FMM-A1439-physical-core-secant-obstruction-result.json').open('x')as file:json.dump(W,file,indent=2)
if __name__=='__main__':main()
