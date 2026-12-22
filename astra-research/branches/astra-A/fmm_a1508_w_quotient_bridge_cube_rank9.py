"""Uniform lower9 after quotienting W: rank-one boundary cube Koszul pencils."""
from pathlib import Path
import itertools as it,json,time,math,random
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1460_quotient_shared_line_affine_koszul import kcols
from fmm_a1238_portal_parallel_exact_rebase import dependencies
z=sp.Symbol('t')

def mat(A,B,q):
    R=[]
    for X,Y in zip(A,B):
        W=X.copy();m.add(W,Y,q);R.append(W)
    return R
def minor_pencil(A,B,q,k,sh,prime):
    V=mat(A,B,q);P,K=dependencies([V[i]for i in sh],prime)
    if len(P)<k:return len(P),None
    dep={max(W)for W in K};J=[i for n,i in enumerate(sh)if n not in dep][:k]
    I,_=dependencies([V[i]for i in J],prime);assert len(I)==k
    M=sp.Matrix([[sp.Rational(V[j].get(i,0))for j in J]for i in I])
    G=sp.Matrix([[sp.Rational(B[j].get(i,0))for j in J]for i in I])
    if not any(G):return k,dict(q=q,col=J,row=I,poly='1')
    U,V=G.rank_decomposition()
    inv=M.to_DM().inv().to_Matrix()
    D=V*inv*U
    # The normalizing constant is det(M) ≠ 0, irrelevant to roots.
    f=sp.Poly((sp.eye(D.rows)+(z-q)*D).det(method='domain-ge'),z,domain=sp.QQ)
    return k,dict(q=q,col=J,row=I,poly=str(f.as_expr()))
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());W={15:Q(1),20:Q(1)};Z=[]
 L=sp.Matrix([[W.get(j,0)for j in range(36)]]).nullspace()
 t0=time.monotonic();rr=random.Random(1508)
 for i,I in enumerate((range(7),range(7,14))):
    k0=tensor(F for j in I for F in M[j]);C={t:sp.Rational(v)for t,v in k0.items()};V=[{int(k):Q(q)for k,q in E[i]['part'][h].items()}for h in range(3)]
    Y={t:Q(sp.prod(V[h][t[h]]for h in range(3)))for t in it.product(*(V[h].keys()for h in range(3)))}
    for h in range(3):C=project(C,h,L);Y=project(Y,h,L)
    d0=marginal_pivots({t:Q(v)for t,v in C.items()});d=list(map(len,d0));assert d==[6]*3
    d1=[{j:k for k,j in enumerate(I)}for I in d0]
    def compact(U):return {tuple(d1[h][t[h]]for h in range(3)):Q(v)for t,v in U.items()if all(t[h]in d1[h]for h in range(3))}
    T0=compact(C);U0=compact(Y);records=[];gcd=None;r0=0
    for p,h in it.product((2,3,1,4,0,5),(0,1,2)):
        if time.monotonic()-t0>125:break
        A=kcols(T0,d,h,p);B=kcols(U0,d,h,p);k=8*math.comb(5,p)+1
        for n in range(12):
            q=[0,1,-1,2,-2,3,-3][n%7]
            sh=list(range(len(A)))
            if n:rr.shuffle(sh)
            r,V=minor_pencil(A,B,q,k,sh,m.P);r0=max(r0,r)
            if V is None:continue
            f=sp.Poly(sp.sympify(V['poly']),z,domain=sp.QQ)
            c=f.monic()if gcd is None else sp.gcd(f,gcd).monic()
            if gcd is None or c!=gcd:
                gcd=c;records.append(dict(p=p,h=h,minor=V,gcd=str(gcd.as_expr())))
                print('side',i,'p,h',p,h,'target',k,'gcd',gcd.as_expr(),flush=True)
            if gcd.degree()==0 or time.monotonic()-t0>125:break
        if gcd is not None and gcd.degree()==0:break
    print(i,'max raw rank',r0,'gcd',str(gcd.as_expr())if gcd is not None else None,flush=True)
    Z.append(dict(side=i,cert=records,gcd=str(gcd.as_expr())if gcd is not None else None,full_uniform_lower=9 if gcd is not None and gcd.degree()==0 else None))
 with Path('FMM-A1508-w-quotient-bridge-cube-rank9-result.json').open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
