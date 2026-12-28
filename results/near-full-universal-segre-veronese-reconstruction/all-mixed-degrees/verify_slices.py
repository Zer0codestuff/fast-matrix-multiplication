#!/usr/bin/env python3
from multi import *
def run(na,ha,da,ny,sizes,ss,seed):
 rng=random.Random(seed); ny=tuple(ny); ns=na+ny; hs=ha+(1,)*len(ny); d0=da+(2,)*len(ny); ma=mmons(na,ha); mh=mmons(ns,hs); off={m:i for i,m in enumerate(mh)}; taus=list(product(*(range(n) for n in ny))); assert len(taus)==len(sizes)==len(ss); W=[]; pts=[]; loc=[]
 for tau,R,s in zip(taus,sizes,ss):
  p=[]; w=[]
  for i in range(s):
   z=tuple(tuple(rng.randrange(1,P) for _ in range(n)) for n in na); assert all(sum(x)%P for x in z); p.append(z); w.append(sp([ev(z,m) for m in ma])); pts.append(z+tuple(tuple(int(i==j) for i in range(n)) for n,j in zip(ny,tau)))
  w.extend(sp([rng.randrange(P) for _ in ma]) for _ in range(R-s)); E=echelon(w); assert len(E)==R; K=kernel(E,len(ma)); loc.append((p,K))
  W.extend({off[ma[i]+tuple((v,) for v in tau)]:a for i,a in row.items()} for row in w)
 R=sum(sizes); s=sum(ss); E=echelon(W); assert len(E)==R; K=kernel(E,len(mh)); inc=tuple(d+h for d,h in zip(da,ha)); pairchecks=0
 for d in (da,inc):
  m=mmons(na,d); locE=[]
  for p,KK in loc:
   EE,ff,_=mk_macaulay(na,ha,d,KK); assert len(ff)==len(p); locE.append(EE)
  for i in range(len(loc)):
   for j in range(i):
    p=loc[i][0]+loc[j][0]; assert len(echelon(sp([ev(z,a) for a in m]) for z in p))==len(p); assert len(echelon(iter(list(locE[i].values())+list(locE[j].values()))))==len(m); pairchecks+=1
 ds=[d0,inc+d0[len(na):]]+[tuple(d+int(j==l) for l,d in enumerate(d0)) for j in range(len(na),len(ns))]; info=[mk_macaulay(ns,hs,d,K) for d in ds]; assert all(len(f)==s for _,f,_ in info)
 assert all(len(echelon(sp([ev(z,mmons(ns,d)[j]) for j in f]) for z in pts))==s for d,(_,f,_) in zip(ds,info))
 # Actual global common coordinate maps: anchor uses all degree-ha monomial increments.
 if s:
  fd=info[0][1]; md=mmons(ns,d0); mats=[]
  E1,f1,_=info[1]; me=mmons(ns,ds[1]); idx={m:i for i,m in enumerate(me)}
  Ts=[]
  for a in ma:
   Ts.append(transpose([reduce(E1,f1,{idx[mul(md[j],a+((),)*len(ny))]:1}) for j in fd]))
  # H_A multinomial coefficient per anchor monomial.
  from math import factorial
  def coeff(a):
   z=1
   for m in a:
    z*=factorial(len(m))//prod(factorial(m.count(i)) for i in set(m))
   return z
  H=inv(lincomb(Ts,[coeff(a) for a in ma]));
  for j,n in enumerate(na):
   for i in range(n):
    # x_i H_j^(h_j−1) times other H_l^h_l: coefficient scales by count(i)/h_j.
    cc=[coeff(a)*a[j].count(i)*pow(ha[j],-1,P)%P for a in ma]
    mats.append(mm(H,lincomb(Ts,cc)))
  for ix,n in enumerate(ny):
   j=len(na)+ix; E1,f1,_=info[ix+2]; idx={m:i for i,m in enumerate(mmons(ns,ds[ix+2]))}; T=[transpose([reduce(E1,f1,{idx[mul(md[z],basis_unit(len(ns),j,i))]:1}) for z in fd]) for i in range(n)]; H=inv(lincomb(T,[1]*n)); mats.extend(mm(H,A) for A in T)
  assert all(mm(A,B)==mm(B,A) for A in mats for B in mats)
  for t in range(P):
   Z=lincomb(mats,[pow(t,i,P) for i in range(len(mats))]); f=charpoly(Z); roots=[l for l in range(P) if polval_desc(f,l)==0]
   if len(roots)==s: break
  else: raise AssertionError('separator')
  output=[]
  for l in roots:
   Q=echelon(sp([(Z[i][j]-l*int(i==j))%P for j in range(s)]) for i in range(s)); ker=kernel(Q,s); assert len(ker)==1; v=[ker[0].get(i,0) for i in range(s)]; jj=next(i for i,x in enumerate(v) if x); z=[mv(A,v)[jj]*pow(v[jj],-1,P)%P for A in mats]; output.append(tuple(z))
  assert sorted(output)==sorted(tuple(x*pow(sum(pj),-1,P)%P for pj in p for x in pj) for p in pts)
 return dict(anchor=na,ha=ha,da=da,leftover=ny,R=R,s=s,pairchecks=pairchecks,rows=[len(mmons(ns,d)) for d in ds],ranks=[len(A) for A,_,_ in info],recovered=s)
if __name__=='__main__':
 cfg=[((3,),(2,),(3,),(3,),(2,2,1),(0,1,1)),((3,),(2,),(3,),(3,),(2,2,1),(2,2,1)),((3,),(2,),(3,),(2,2),(1,2,1,1),(1,0,1,1)),((2,2),(1,1),(3,3),(3,),(1,1,1),(0,1,1)),((2,2),(1,1),(3,3),(2,2),(1,1,1,1),(1,0,1,0)),((2,2),(1,1),(3,3),(2,),(1,1),(0,0))]; cases=[run(*c,seed=1729+31*i) for i,c in enumerate(cfg)]; print(json.dumps(dict(prime=P,cases=cases,total_recovered=sum(c['recovered'] for c in cases),pairchecks=sum(c['pairchecks'] for c in cases)),sort_keys=True,indent=2))
