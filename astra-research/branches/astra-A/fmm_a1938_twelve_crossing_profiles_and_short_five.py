"""Finite dimension replay at twelve and the sole low-width shortened five shape."""
from fmm_a1936_short_C3_widths_native_replay import *
from fmm_a1874_crossing_profile_gap_two import bound,partitions
def main():
 P={j:[d for d in it.product(range(2,j),repeat=3)if bound(d)>=j]for j in range(3,10)}
 cases={}
 for p in partitions(12):
  if len(p)<2 or len(p)>3 or any(q not in P for q in p):continue
  C=[d for d in it.product(*(P[j]for j in p))if 12-max(map(sum,zip(*d)))>2]
  if C:cases[p]=C
 print([(p,len(L))for p,L in cases.items()])
 assert [*cases]==[(3,3,6),(3,4,5),(3,9),(4,4,4),(4,8),(5,7),(6,6)]
 S,*_=frame();R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100 or tuple(sorted(d))!=(3,6,8):continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);i=next(i for i,(_,N,_,_)in enumerate(L)if len(N)==3)
  V,N,_,_=L[i];U,N0,_,_=L[1-i]
  m=next(v for v in N if v.rank()==2)
  # Compute the two fixed-C stiff bank kernels directly from their
  # projective rank-one line's C factors.
  c=sp.Matrix([0,1,0]if i==0 else [1,0,1]if J[0]==113 else [1,0,-1])
  P0=annih(c).T
  Q=[M*P0 for M in V]
  R0=sp.Matrix.hstack(*[sp.Matrix(list(A))for A in Q]).columnspace();assert len(R0)==2
  rank,I=r1span([sp.Matrix(3,2,tuple(A))for A in R0]);assert rank==1
  assert sp.Matrix.hstack(*Q).rank()==3
  Rs,Is=r1span(U);assert Rs==4
  xxx=sp.symbols('p:3');ls=[]
  for h,G in enumerate(Is):
   for s in sp.solve([sp.sympify(v,locals={str(x):x for x in xxx})for v in G],xxx,dict=True):
    Q0=mat(U,sp.Matrix([*xxx[:h],1,*xxx[h:]]).subs(s))
    b=next(Q0[:,n]for n in range(3)if any(Q0[:,n]));b=b/next(x for x in b if x)
    if list(b)not in ls:ls.append(list(b))
  assert len(ls)==4
  Q0=sp.Matrix(ls).T
  planes=[list(a)for a in it.combinations(range(4),3)if Q0[:,list(a)].det()==0]
  assert len(planes)==1
  R.append(dict(target=J,core=k,stiff_killed_C=list(c),quotient_whole_C_bank_dim=2,rank_lower=3,rank_upper=3,soft_B_plane_indices=planes))
  print(J,planes,flush=True)
 with open('FMM-A1938-twelve-crossing-profiles-and-short-five-result.json','x')as file:json.dump(dict(profiles=[dict(ranks=p,count=len(L))for p,L in cases.items()],core_replay=R),file,indent=2,default=str)
if __name__=='__main__':main()
