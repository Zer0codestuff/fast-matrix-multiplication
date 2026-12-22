"""Exact one-variable reciprocal-family arcs: paired dictionary determinant
divisors via Euclidean row-module elimination over Q[t]."""
from pathlib import Path
import collections as co,itertools as it,time,json,math
from fractions import Fraction as Q
import sympy as sp
from flint import fmpq as QF,fmpq_poly as FP
import fmm_a1237_portal_native_shears as m
from fmm_a1724_six_parameter_shared_contact_family import make,eval as make_eval
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor
def f(q):return QF(q.numerator,q.denominator)
def rays(S,H,exps,c):
 A=[[(W,{},0,Q(0))for W in T]for T in S]
 for g in H:
    z=exps[g['j']];k=c[g['j']]
    for i,W in zip(g['I'],g['V']):
       for h,(p,q)in zip(g['axis'],W):
          # Each numerator is scaled by t^{-min(0,z)} only if needed.
          if z==0:
             r=p.copy();m.add(r,q,k);assert r;A[i][h]=(r,{},0,Q(0))
          else:A[i][h]=(p,q,z,k)
 return A
def polycols(A,h):
 out=[]
 for U in A:
    a,b=(h+1)%3,(h+2)%3;u,v=U[a],U[b]
    E=co.defaultdict(dict)
    for (p,e),(q,z) in it.product([(u[0],max(0,-u[2])),(u[1],max(0,u[2]))],[(v[0],max(0,-v[2])),(v[1],max(0,v[2]))]):
       b0=u[3] if p is u[1] else Q(1)
       c0=v[3] if q is v[1] else Q(1)
       m.add(E[e+z],outer(p,q),b0*c0)
    out.append(dict((z,V)for z,V in E.items()if V))
 return out
def coefficient_rows(cols):
 static=[Z[0] for Z in cols if set(Z)=={0}];P=pivots(static)
 assert len(P)==len(static)
 rows=co.defaultdict(dict);nn=0
 for Z in cols:
    if set(Z)=={0}:continue
    D=co.defaultdict(dict)
    for e,U in Z.items():
       for j,v in residue(U,P).items():D[j][e]=v
    for j,U in D.items():rows[j][nn]=FP([f(U.get(k,Q(0)))for k in range(max(U)+1)])
    nn+=1
 return list(rows.values()),nn,len(static)
def eliminate(rows,n):
 """Unimodular row ops only: row swap, row minus a polynomial multiple
    of another, scaling by nonzero rational units."""
 D=[r.copy()for r in rows];diag=[];i=0
 for j in range(n):
    inds=[k for k in range(i,len(D))if D[k].get(j)]
    if not inds:continue
    k=min(inds,key=lambda k:D[k][j].degree());D[i],D[k]=D[k],D[i]
    while True:
       a=D[i][j];reduced=False
       for k in range(i+1,len(D)):
          b=D[k].get(j)
          if not b:continue
          q,r=divmod(b,a)
          for l,u in D[i].items():
             v=D[k].get(l,FP([]))-q*u
             if v:D[k][l]=v
             else:D[k].pop(l,None)
          if r:
             assert D[k][j]==r
             D[i],D[k]=D[k],D[i];reduced=True;break
       if not reduced:break
    a=D[i][j];c=a.leading_coefficient();D[i]={k:u/c for k,u in D[i].items()}
    assert all(not U.get(j)for U in D[i+1:])
    diag.append(D[i][j]);i+=1
 for k in range(i,len(D)):assert not D[k]
 return diag
def ff(z): return Q(int(z.numerator),int(z.denominator))
def report(P):
 t=sp.Symbol('t')
 S=sp.Poly.from_list([sp.Rational(ff(z))for z in reversed(P.coeffs())],t,domain=sp.QQ)
 return [[str(sp.Poly(z,t).as_expr()),int(k)]for z,k in S.factor_list()[1]],list(map(Q,sp.ground_roots(S)))
def work():
 S,H=make();base=tensor(S);U=[]
 for p in list(it.product(range(-1,2),repeat=3)):
    if p==(0,0,0)or next(v for v in p if v)<0:continue
    U.append((p,(1,1,1)))
 U.extend([((1,1,1),(1,2,3)),((1,-1,1),(1,2,3)),((1,0,0),(1,-2,3)),((1,1,-1),(1,3,-2))])
 O=[];best=153;start=time.monotonic()
 for e,c in U:
    print('arc',e,c,flush=True)
    A=rays(S,H,[*e,*(-k for k in e)],[*map(Q,c),*(1/Q(k)for k in c)])
    roots=set();D=[]
    # Verify that at t=1 (or another good value) each numerical dictionary
    # consists of the same column rays as this polynomial representation.
    q=next(Q(j)for j in (1,2,3,4)if -1 not in [Q(k)*Q(j)**i for i,k in zip(e,c)])
    x=[Q(k)*q**i for i,k in zip(e,c)]
    T=make_eval(S,H,[*x,*(1/k for k in x)])
    for h in range(3):
       cols=polycols(A,h)
       for X,F in zip(cols,T):
          W={};M=outer(F[(h+1)%3],F[(h+2)%3])
          for i,V in X.items():m.add(W,V,q**i)
          assert m.ray(W)==m.ray(M)
       R,N,L=coefficient_rows(cols)
       pp=eliminate(R,N);p=FP([1])
       for a in pp:p*=a
       fs,T0=report(p);roots.update(T0)
       r=dict(axis=h,numeric_fixed=L,dynamic=N,rows=len(R),generic_rank=L+len(pp),factor=fs)
       print(' ',r,flush=True);D.append(r)
       if L+len(pp)<153:roots.add(q)
    for s in sorted(roots):
       if not s:continue
       u=[Q(k)*s**i for i,k in zip(e,c)]
       if -1 in u:continue
       W=make_eval(S,H,[*u,*(1/k for k in u)])
       Z=shorten(W)
       if len(Z)<153:
          assert tensor(Z)==base and m.brent(Z)==36**3
          best=min(best,len(Z))
          m.dump_tape(f'FMM-A1767-reciprocal-polynomial-dict-{len(O)}-r{len(Z)}.json',Z,dict(e=e,c=c,t=str(s)))
          print('VERIFIED',len(Z),e,c,s,flush=True)
    O.append(dict(e=e,c=c,modes=D,roots=list(map(str,sorted(roots)))))
    if best<153 or time.monotonic()-start>110:break
 with Path('FMM-A1767-reciprocal-pair-module-result.json').open('x')as file:json.dump(dict(best=best,arcs=O),file,indent=2)
if __name__=='__main__':work()
