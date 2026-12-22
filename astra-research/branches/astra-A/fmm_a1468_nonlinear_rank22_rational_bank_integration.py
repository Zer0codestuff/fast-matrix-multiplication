"""Integrate quadratic escape directions with an unrestricted rational opposite bank."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1467_rank22_exact_curves_endpoints import lift,coefs
from fmm_a1373_bridge_local_flip_beam import factor_key
t=sp.Symbol('t')
def redbank(C,h):
 a,b=(h+1)%3,(h+2)%3;P={}
 def red(W):
  X=W.copy();R={}
  for k,(A,L)in P.items():
   if v:=X.get(k,0):m.add(X,A,-v);m.add(R,L,v)
  return R,X
 for i,F in enumerate(C):
  A,Z=red(outer(F[a],F[b]));assert Z
  k=min(Z);v=Z[k];L={i:Q(1)};m.add(L,A,-1)
  P[k]=({j:x/v for j,x in Z.items()},{j:x/v for j,x in L.items()})
 return red
def lp(A,B,t):
 D={k:sp.Rational(v)for k,v in A.items()}
 for k,v in B.items():D[k]=D.get(k,0)+sp.Rational(v)*t
 return D
def integrate(S,D,h):
 a,b=(h+1)%3,(h+2)%3;red=redbank(S,h)
 ids=sorted(i for i,A in D.items()if A[a]or A[b])
 if not ids:return None
 R=[];E=[];F=[]
 for i in ids:
  O=S[i];U=D[i]
  A0={i:Q(1)};B0=outer(U[a],O[b]);m.add(B0,outer(O[a],U[b]),1);C0=outer(U[a],U[b])
  A1,E1=red(B0);A2,E2=red(C0)
  R.append({j:sp.Rational(A0.get(j,0))+sp.Rational(A1.get(j,0))*t+sp.Rational(A2.get(j,0))*t*t for j in A0.keys()|A1.keys()|A2.keys()})
  E.append({j:sp.Rational(E1.get(j,0))+sp.Rational(E2.get(j,0))*t for j in E1.keys()|E2.keys()})
  F.append(lp(O[a],U[a],t));F.append(lp(O[b],U[b],t))
 M=sp.Matrix([[W.get(j,0)for W in R]for j in ids]);f=sp.factor(M.det());assert f.subs(t,0)==1
 H=sp.Matrix([[sp.Rational(S[i][h].get(j,0))for j in range(36)]for i in ids])
 T=(M.inv()*H).applyfunc(sp.cancel)
 Q0=sp.Matrix([[W.get(j,0)for W in E]for j in sorted(set().union(*(W.keys()for W in E)))])
 if Q0.rows:
    Z=(Q0*T).applyfunc(sp.cancel)
    nz=sum(bool(z)for z in Z)
    if nz:return dict(valid=False,axis=h,ids=ids,det=str(f),nonzero=nz,start_obstruction=str(next(z for z in Z if z)))
 K=[]
 for i,F0 in enumerate(S):
    N=[{j:sp.Rational(v)for j,v in W.items()}for W in F0]
    if i in ids:
        i0=ids.index(i);N[a],N[b]=F[2*i0],F[2*i0+1]
        N[h]={r:T[i0,r]for r in range(36)if T[i0,r]}
    else:
        N[h]={r:sp.cancel(sp.Rational(F0[h].get(r,0))-sum(W.get(i,0)*T[j,r]for j,W in enumerate(R)))for r in range(36)}
        N[h]={r:v for r,v in N[h].items()if v}
    K.append(N)
 return dict(valid=True,axis=h,ids=ids,det=str(f),curve=K)
def solve_at(S,cur,h,r):
 a,b=(h+1)%3,(h+2)%3
 F=[]
 for i,G in enumerate(cur):
    W=[V.copy()for V in S[i]]
    for k in (a,b):W[k]={j:Q(q)for j,z in G[k].items()if (q:=z.subs(t,r))}
    F.append(W)
 D=[outer(A[a],A[b])for A in F];Y=tensor(S);U={}
 for j in range(36):
    V={36*k[a]+k[b]:v for k,v in Y.items()if k[h]==j}
    w=coordinate_target(D,V)
    if w is None:return
    for i,z in w.items():U.setdefault(i,{})[j]=z
 for i,A in enumerate(F):A[h]=U.get(i,{})
 F=[A for A in F if all(A)]
 assert tensor(F)==Y
 return F
def critical(K,h,f):
 out=set(sp.polys.polytools.ground_roots(sp.Poly(f,t),t))
 for g in range(3):
    for i,j in it.combinations(range(len(K)),2):
        A=K[i][g];B=K[j][g];d=None
        for p,q in it.combinations(A.keys()|B.keys(),2):
            z=sp.Poly(sp.cancel(A.get(p,0)*B.get(q,0)-A.get(q,0)*B.get(p,0)).as_numer_denom()[0],t,domain=sp.QQ)
            if z.is_zero:continue
            d=z if d is None else d.gcd(z)
            if d.degree()==0:break
        if d is not None and d.degree()>=1:out.update(sp.polys.polytools.ground_roots(d,t))
 return sorted(out)
def main():
 H0,S0=__import__('fmm_a1445_exact_finite_flip_breakpoints',fromlist=['read']).read('FMM-A1457-full-r153-core-variant-0.json');other=S0[:-21]
 rec=[];seen=set();best=21
 for n in (3,4):
    H=json.loads(Path(f'FMM-A1466-rank22-exact-tangent-seed-{n}.json').read_text())
    S=[[{i:Q(v)for i,v in W}for W in U]for U in H['formula']]
    D=lift(H,S,H['tangent']['kernel'][0]);rr=coefs(S,D);assert rr[2]
    for h in (2,1,0):
        O=integrate(S,D,h)
        if O is None:continue
        if not O['valid']:print(n,h,'no',O,flush=True);rec.append(dict(seed=n,**O));continue
        K=O.pop('curve');f=sp.sympify(O['det']);X=critical(K,h,f);Y=[]
        for r in sorted(set(X)|{sp.Integer(1),sp.Integer(-1)}):
            if not r:continue
            F=solve_at(S,K,h,r)
            if F is None:Y.append([str(r),None]);continue
            V=shorten(F);assert tensor(V)==rr[0]
            print(n,h,'end',r,'width',len(V),flush=True);Y.append([str(r),len(V)])
            q=factor_key(V)
            if len(V)>21 or q in seen:continue
            seen.add(q);assert m.brent([*other,*V])==36**3
            best=min(best,len(V))
            m.dump_tape(f'FMM-A1468-bank-{n}-{h}-endpoint-{len(seen)}-rank-{len(other)+len(V)}.json',[*other,*V],dict(source=n,bank=h,param=str(r),local_rank=len(V)))
        T=[[[[i,str(v)]for i,v in W.items()]for W in F]for F in K]
        rec.append(dict(seed=n,**O,curve=T,end=Y));print(n,h,O,'points',Y,flush=True)
 with Path('FMM-A1468-nonlinear-rank22-bank-integration-result.json').open('x')as file:json.dump(dict(seeds=rec,best=best),file,indent=2)
if __name__=='__main__':main()
