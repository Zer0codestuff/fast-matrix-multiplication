"""Exact fixed-B slice capacities in all four shortened C3 sectors."""
from fmm_a1934_short_C4_six_native_eval_obstruction import *
def main():
 S,*_=frame();R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100 or tuple(sorted(d))!=(3,6,8):continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);i=next(i for i,(_,N,_,_)in enumerate(L)if len(N)==3)
  V,N,_,_=L[i];U,N0,_,_=L[1-i]
  x=sp.symbols('p q r')
  M=sp.Matrix.hstack(*[Q0.T*sp.Matrix(x)for Q0 in V])
  gs=[M.extract(I,J0).det()for I,J0 in it.product(it.combinations(range(3),2),it.combinations(range(4),2))]
  G=sp.groebner(gs,*x)
  E0=sp.Matrix([1,0,0]if i==0 else [1,-1,0]);assert list(M.subs(dict(zip(x,E0)))) and M.subs(dict(zip(x,E0))).rank()==1
  for l in annih(E0):
   pass
  G0=annih(E0)
  assert all(G.reduce((G0*sp.Matrix(x))[j]**2)[1]==0 for j in range(2))
  stiff_r,stiffI=r1span(V);soft_r,softI=r1span(U);assert [stiff_r,soft_r]==[3,4]
  x0=sp.symbols('p:3')
  def rankone_charts(L,I,O):
   for j,J0 in enumerate(I):
    M=sp.Matrix([*x0[:j],1,*x0[j:]])
    Sol=sp.solve([sp.sympify(v,locals={str(x):x for x in x0})for v in J0],x0,dict=True)
    for s in Sol:
     v=M.subs(s)
     O.append(mat(L,v))
  soft_nat=[];rankone_charts(U,softI,soft_nat)
  items={}
  for W0 in soft_nat:
   B0=next(W0[:,j]for j in range(3)if any(W0[:,j]));B0=B0/next(x for x in B0 if x);b=tuple(B0)
   items.setdefault(b,[]).append(sp.Matrix(list(W0)))
  caps=[sp.Matrix.hstack(*Q0).rank()for Q0 in items.values()];assert sorted(caps)==[1,1,1,1],(caps,items)
  stiff_nat=[];rankone_charts(V,stiffI,stiff_nat)
  rays={}
  for W0 in stiff_nat:
   for j in range(3):
    v=W0[j,:]
    if not any(v)or v.free_symbols:continue
    v=v/next(x for x in v if x);r=tuple(v);rays[r]=v
  assert len(rays)==2
  r={}
  for key,P in rays.items():
   W0=[mat(V,v)for v in sp.Matrix.hstack(*[sp.Matrix(list(Q0*annih(P.T).T))for Q0 in V]).nullspace()]
   assert W0
   B=sp.Matrix.hstack(*W0).columnspace();r[key]=B
  assert sorted(map(len,r.values()))==[1,2] and sp.Matrix.hstack(*sum(r.values(),[])).det()
  # Every global native of the projected core is allowed to be mixed across B
  # sectors; only the individual fixed-line capacities are used.
  O=dict(target=J,core=k,stiff_rank1_B_eval_line=list(map(str,E0)),stiff_rank1_B_eval_ideal=list(map(str,G)),
    stiff_native_C=[dict(c=list(map(str,v)),Bspan=len(r[v]))for v in r],soft_native_B_widths=caps)
  print(O,flush=True)
  R.append(O)
 with open('FMM-A1936-short-C3-widths-native-replay-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
