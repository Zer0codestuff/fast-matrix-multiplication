"""Finite dimension replay for the first 11-crossing profiles."""
from fmm_a1881_native_slice_annihilator_screen import frame, prep, span, annih, sp, json, it
from fmm_a1874_crossing_profile_gap_two import bound,partitions
def main():
 P={j:[d for d in it.product(range(2,j),repeat=3)if bound(d)>=j]for j in range(3,9)}
 cases={}
 for p in partitions(11):
  if len(p)<2 or len(p)>3 or any(q not in P for q in p):continue
  C=[d for d in it.product(*(P[j]for j in p))if 11-max(map(sum,zip(*d)))>2]
  if C:cases[p]=C
 assert [*cases]==[(3,3,5),(3,4,4),(3,8),(4,7),(5,6)]
 assert all(any(a==b==3 for a,b in zip(V[1],V[2]))for V in cases[3,4,4])
 assert all(any(a==2 and b==6 for a,b in zip(*V))for V in cases[4,7]if max(V[1])>=6)
 assert all(max(V[1])<=6 for V in cases[3,8])
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 rec=[]
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)]
  L=prep(F,[d0.index(d)for d in [8,6,4]])
  C=sp.Matrix.vstack(*[a[2]for a in L]);assert C.rank()==2
  R=sp.Matrix.hstack(*C.nullspace())
  Cquot=[(sp.Matrix.hstack(*[sp.Matrix(list(V*R))for V in W]).rank(),sp.Matrix.hstack(*[sp.Matrix(list(V*R))for V in N]).rank())for W,N,*_ in L]
  assert Cquot==[(4,2),(4,2)]
  N0=[l[1]for l in L]
  for M,N,X,Y in L:
   assert Y.rank()==2
   for W in N:
    c=next(W[j,:]for j in range(3)if any(W[j,:]))
    assert sp.Matrix.vstack(*[(annih(c.T)*V.T)for V in M]).rank()==3
  rec.append(dict(block=k,C_mod_nativeB=C.rank(),full_C_quot_vs_native=Cquot,single_native_C_Bann=0,both_native_C_Bann=1))
 with open('FMM-A1901-eleven-crossing-profiles-result.json','x')as file:json.dump(dict(counts=[dict(p=p,shapes=len(C))for p,C in cases.items()],axis_extremes=rec),file,indent=2)
 print({p:len(C)for p,C in cases.items()},rec)
if __name__=='__main__':main()
