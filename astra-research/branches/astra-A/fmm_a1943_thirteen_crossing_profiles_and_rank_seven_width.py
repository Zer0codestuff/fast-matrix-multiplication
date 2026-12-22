"""Finite dimension replay and the decisive B4 exclusion for a full seven."""
from fmm_a1941_eight_packet_native_rank_one_screen import *
from fmm_a1874_crossing_profile_gap_two import bound,partitions
def main():
 P={j:[d for d in it.product(range(2,j),repeat=3)if bound(d)>=j]for j in range(3,11)}
 cases={}
 for p in partitions(13):
  if len(p)<2 or len(p)>3 or any(q not in P for q in p):continue
  C=[d for d in it.product(*(P[j]for j in p))if 13-max(map(sum,zip(*d)))>2]
  if C:cases[p]=C
 assert [*cases]==[(3,3,7),(3,4,6),(3,5,5),(3,10),(4,4,5),(4,9),(5,8),(6,7)]
 W=canonical();D=[[(1,0,0),(0,0,1)],[(1,0,0),(1,1,1)]]
 x=sp.symbols('p:4');X=sp.Matrix(2,2,x);D0=[];Q=[]
 for a,b in it.product(range(2),repeat=2):
  A0=[annih(sp.Matrix(D[0][a]))*M for M in W[0]];A1=[annih(sp.Matrix(D[1][b]))*M for M in W[1]]
  A01=sp.Matrix.hstack(*[sp.Matrix(list(V))for V in A1]);P0=annih(A01)
  J=sp.Matrix.vstack(*[P0*sp.Matrix(list(X*M))for M in A0])
  r=sp.linear_eq_to_matrix(list(J),x)[0].rank();assert r==4
  D0.append(dict(native_line_indices=(a,b),intertwiner_eq_rank=r))
 for j in range(2):
  for b in D[j]:
   A0=[annih(sp.Matrix(b))*M for M in W[j]]
   L=sp.Matrix.hstack(*[sp.Matrix(list(V))for V in A0]).columnspace()
   rank,G=r1span([sp.Matrix(2,4,tuple(V))for V in L])
   assert len(L)==3 and rank==2
   Q.append(dict(sector=j,B=b,quotient_dim=3,rankone_span=rank))
 with open('FMM-A1943-thirteen-crossing-profiles-and-rank-seven-width-result.json','x')as file:json.dump(dict(counts=[dict(p=p,shapes=len(C))for p,C in cases.items()],intertwining=D0,single_Bline_quotients=Q),file,indent=2,default=str)
 print([(p,len(L))for p,L in cases.items()],D0,Q)
if __name__=='__main__':main()
