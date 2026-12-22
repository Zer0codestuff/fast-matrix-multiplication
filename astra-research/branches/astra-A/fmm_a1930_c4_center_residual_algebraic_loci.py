"""Exact 15 chart rank-drop / right-support deficient classification."""
from fmm_a1925_c4_gap_one_segre_projection import *
def main():
 a,b,c,d,w=sp.symbols('a b c d w')
 R=[]
 for k,h in [(0,0),(0,1),(1,1),(2,1)]:
  base,keep=newFam(k,h)
  AB=[(base[j]+[a,c][j-2]*keep[0]+[b,d][j-2]*keep[1])[2:,:]for j in [2,3]]
  D=sp.Matrix.hstack(*[(M).T for M in AB])
  I=list(it.combinations(range(6),4))
  dets=[sp.factor(D[:,J].det())for J in I]
  G=sp.groebner(dets,a,b,c,d)
  vigs=[]
  for J,delta in zip(I,dets):
   if delta==0:continue
   U=tuple(i for i in range(6)if i not in J);V=-D[:,J].adjugate()*D[:,U]
   Q=sp.zeros(6,2)
   for i,x in enumerate(J):Q[x,:]=V[i,:]
   for i,x in enumerate(U):Q[x,i]=delta
   assert (D*Q).applyfunc(sp.factor)==sp.zeros(4,2)
   S=sp.Matrix.vstack(*[sp.Matrix(2,3,list(Q[:,i]))for i in [0,1]])
   E=[S[I0,:].det().factor()for I0 in it.combinations(range(4),3)]
   H=sp.groebner([w*delta-1]+E,w,a,b,c,d)
   E0=[str(e)for e in H if w not in e.free_symbols]
   print(k,h,J,delta,E0,flush=True)
   vigs.append(dict(columns=J,delta=str(delta),equations=E0))
  R.append(dict(core=k,sector=h,rank_drop=list(map(str,G)),charts=vigs))
 with open('FMM-A1930-c4-center-residual-algebraic-loci-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
