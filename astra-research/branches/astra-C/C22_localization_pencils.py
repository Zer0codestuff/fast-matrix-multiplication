"""Search actual-factor charts with only source LITA units in all three pencil patches."""
from itertools import product,combinations
import json,sys
from sympy import symbols,Poly,QQ, factor, Matrix,cancel,factorint
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,dot,inverse_det,C
from C22_symbolic_pencils import chart,det,mul
v=symbols('m');lam=symbols('lambda')


def poly_ok(p):
 c,ps=Poly(p,v,domain=QQ).factor_list();a,b=c.as_numer_denom();
 return all(all(k in (2,3) for k in factorint(abs(int(q)))) for q in (a,b)) and all(z.monic().as_expr() in (v+4,v+5,v+6) for z,e in ps)

def ok(x,unit=False):
 a,b=cancel(x.as_expr()).as_numer_denom();return poly_ok(b) and (not unit or (x and poly_ok(a)))

def options(F,n):
 S=[[x.get(j,zero) for j in range(n)] for x in F];out=[]
 for I in combinations(range(len(S)),n):
  H=[S[i] for i in I];
  if not det(H):continue
  U,_=inverse_det(H);Q=mul(S,U)
  if all(ok(x) for r in Q for x in r):out.append((I,Q))
 return out

def run(k):
 d=14;L,R=basis_pivots(d,k);Z=E_labels(d);G=[Joint([E_symbolic(Z[i],d) for i in P],ax) for ax,P in [(0,L),(2,R)]];M=[]
 for r in (0,2,3):
  S=[('boundary',(r,),z) for z in [14,16,15,23,0]];bs=[];hs=[]
  for a in (2,0,1):
   B=[]
   for T in S:
    H={}
    for u,v0 in coords(T,a) if a!=1 else coords(T,2):
     for v1 in [v0] if a!=1 else [(h,j) for h in range(2) for j in range(6)]+[v0]:
      H[u,v1]=G[a//2].linear(T,u,v1) if a!=1 else co(0,a,T,u,v1)
    B.append({k:v for k,v in H.items() if v})
   H,K0=chart(B);bs.append(H);hs.append(K0)
  sh=list(map(len,bs));assert sh==[2,4,4]
  O=[options(F,n) for F,n in zip(hs,sh)];print(r,'viable actual bases',list(map(len,O)),flush=True)
  found=None
  for (P,X),(B,Y),(C0,Z0) in product(*O):
   T=[[[sum((X[i][a]*Y[i][b]*Z0[i][c] for i in range(5)),zero) for c in range(4)] for b in range(4)] for a in range(2)]
   A,N=T
   for alpha in (0,1,2,-1,-2,3,-3):
    W=[[a+alpha*b for a,b in zip(u,v)] for u,v in zip(A,N)];δ=det(W)
    if not ok(δ,unit=True):continue
    Wi,_=inverse_det(W);X0=mul(Wi,N);XX=Matrix([[x.as_expr() for x in u] for u in X0]);poly=Poly(XX.charpoly(lam).as_expr(),lam,domain=QQ.frac_field(v));roots=poly.ground_roots();
    if sum(roots.values())!=4:continue
    L0=[K.from_expr(k) for k in roots]
    if not all(ok(x) for x in L0) or not all(ok(x-y,unit=True) for x,y in combinations(L0,2)):continue
    U=[[one if i==j else zero for j in range(4)] for i in range(4)]
    for a0 in L0:U=mul(U,[[x-a0*int(i==j) for j,x in enumerate(row)] for i,row in enumerate(X0)])
    if any(x for row in U for x in row):continue
    found=dict(site=r,bases=[P,B,C0],coordinates=[[[str(x) for x in u] for u in G0] for G0 in (X,Y,Z0)],slice_alpha=alpha,det_slice=str(factor(δ.as_expr())),eigenvalues={str(k):w for k,w in roots.items()},symbolic_annihilator=True);break
   if found:break
  M.append(found);print({k:v for k,v in found.items() if k!='coordinates'} if found else None,flush=True)
 (C/f'C-FMM-33-localization-pencils-k{k}.json').write_text(json.dumps(M,indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]))
