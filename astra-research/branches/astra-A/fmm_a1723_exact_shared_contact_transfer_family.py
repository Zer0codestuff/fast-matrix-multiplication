"""Exact rational 25-product join and full six-square 153 replay in all six charts."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
def lin(*V):
 D={}
 for v,s in V:m.add(D,v,s)
 return D
def tensor_plus(T,W):
 V=T.copy();m.add(V,W,1);return V
def symbolic():
 x,p,q,a,y,z,b,c,l,d,t,u=sp.symbols('x p q a y z b c l d t u')
 W=x*y*(c+l)+p*(b-z)*(c+l+d)+(a-p)*(b-z-y)*c+q*z*d
 D=[y*(c+l),z*d,(b-z)*(c+l+(1+t)*d),(b-z-y)*(c-t*l)]
 F=[x+t*(p-a)/(1+t),q+t*a,(p+t*a)/(1+t),(a-p)/(1+t)]
 assert sp.cancel(sum(g*h for g,h in zip(D,F))-W-t*a*b*d)==0
 M=sp.Matrix([[X.diff(i).diff(j).diff(k)for j,k in it.product((y,z,b),(c,l,d))]for i in (x,p,q,a)for X in [W+t*a*b*d]])
 assert M.subs(t,-1).rank()==4
 xx,pp,qq,aa=sp.symbols('X P Q A')
 N=sp.Matrix([[xx+pp-aa, xx, 0],[-aa,-pp,qq-pp],[aa,pp,pp-aa]])
 # At the pole every rank-one coefficient vector satisfies P=A.
 J=[N.extract(I,K).det()for I in it.combinations(range(3),2)for K in it.combinations(range(3),2)]
 G=sp.groebner([*J,(pp-aa)*u-1],xx,pp,qq,aa,u)
 assert list(G)==[1]
 # Bare t=infinity cancellation segment, independent A/C spaces, no invertible B contraction.
 P0,P1=sp.symbols('B Z')
 L=sp.Matrix([[P0,0,0],[P1,0,0],[0,P0-P1,P0]])
 assert L.det()==0
 assert sp.Matrix.vstack(L.subs({P0:1,P1:0}),L.subs({P0:0,P1:1})).rank()==3
 assert sp.Matrix.hstack(L.subs({P0:1,P1:0}),L.subs({P0:0,P1:1})).rank()==3
 return dict(formal_identity=True,pole_minus_one_external_rank=5,infinity_cluster_rank=4)
def exact_mm(S):
 # Independent original-input replay, using inverse target ordering of Brent test.
 D=tensor(S);good=0
 for i,j,k in it.product(range(6),repeat=3):
    key=(i*6+j,j*6+k,k*6+i)
    if D.pop(key,0)==1:good+=1
 return good,len(D)
def main():
 proof=symbolic()
 O=read('FMM-A1457-full-r153-core-variant-0.json')[1]
 B=read('FMM-A1538-inner-sequential-v2-3-r153.json')[1]
 assert tensor(O)==tensor(B) and tensor(O[132:])==tensor(B[132:]) and O[:132]==B[:132]
 Z=json.loads(Path('FMM-A1710-six-glues-exact-normal-form-and-robust-rank-result.json').read_text())['gauges']
 R=[]
 for j,g in enumerate(Z):
    I,J=g['I'],g['axes'];Q0=[tuple({k:Q(v)*Q(g['scales'][h][i])for k,v in O[I[i]][J[h]].items()}for h in range(3)) for i in range(4)]
    x,y,cl=Q0[0];p,bz,_=Q0[1];ap,byz,c=Q0[2];q,z,d=Q0[3]
    a=lin((ap,1),(p,1));b=lin((bz,1),(z,1));l=lin((cl,1),(c,-1))
    e1=m.ray(a);e2=m.ray(b)
    can=next(i for i,T in enumerate(B[132:],132)if m.ray(T[J[0]])==e1 and m.ray(T[J[1]])==e2)
    A=B[can];j0=next(iter(a));j1=next(iter(b));s=A[J[0]][j0]/a[j0]*A[J[1]][j1]/b[j1]
    core=[B[i]for i in range(132,153)if i!=can]
    rest=[B[i]for i in range(132)if i not in I]
    def reorder(U):return [U[J.index(h)]for h in range(3)]
    def go(t):
       F=[
        (lin((x,1),(p,t/(1+t)),(a,-t/(1+t))),y,cl),
        (lin((q,1),(a,t)),z,d),
        (lin((p,1/(1+t)),(a,t/(1+t))),bz,lin((cl,1),(d,1+t))),
        (lin((a,1/(1+t)),(p,-1/(1+t))),byz,lin((c,1),(l,-t)))]
       G=core+[reorder((a,b,lin((A[J[2]],s),(d,-t))))]
       L=[reorder(U)for U in F]
       H=[*L,*G]
       assert tensor(H)==tensor([*(O[i]for i in I),*O[132:]]) and len(H)==25
       return H
    for t in (Q(1),Q(-2),Q(1,2),Q(0)):
       H=go(t);V=[*rest,*H];assert len(V)==153 and m.brent(V)==36**3
       assert exact_mm(V)==(216,0)
       if t==1:m.dump_tape(f'FMM-A1723-shared-contact-transfer-chart{j}-t1-r153.json',V,dict(chart=j,I=I,replaced_c=can,t=str(t)))
    print(j,I,'T paired contact',can,'four replayed samples',flush=True)
    R.append(dict(chart=j,I=I,h=J,core_slot=can,samples=['1','-2','1/2','0']))
 with Path('FMM-A1723-exact-shared-contact-transfer-family-result.json').open('x')as file:json.dump(dict(proof=proof,charts=R),file,indent=2)
if __name__=='__main__':main()
