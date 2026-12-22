"""Projective rank-two loci of B5 flattenings for the full A4/C4 packet."""
from fmm_a1922_full_a4_b5_c4_koszul_pilot import *
def bslices(L):
 return [sp.Matrix.vstack(*[M[j,:]for M in L])for j in range(5)]
def proj(M,r):
 n=len(M)
 x=sp.symbols('p:'+str(n-1));R=[]
 for h in range(n):
  a=iter(x);q=[sp.Integer(1)if j==h else next(a)for j in range(n)]
  T=sum((z*m for z,m in zip(q,M)),sp.zeros(*M[0].shape))
  I=[T.extract(I,J).det().expand()for I,J in it.product(it.combinations(range(T.rows),r+1),it.combinations(range(T.cols),r+1))]
  G=sp.groebner(I,*x);R.append(list(map(str,G)))
 return R
def main():
 R=[]
 for k,h in [(0,0),(0,1)]:
  base,keep=newFam(k,h)
  for b in range(4):
   r=random.Random(1930+b)
   T=sp.Matrix(4,2,[r.randint(-2,2)for _ in range(8)])if b else sp.zeros(4,2)
   M=[Z+T[j,0]*keep[0]+T[j,1]*keep[1]for j,Z in enumerate(base)]
   W=bslices(M)
   a=len(sp.Matrix.hstack(*[sp.Matrix(list(w))for w in W]).columnspace())
   if a!=5:continue
   j=proj(W,2);n=proj(W,1);out=dict(core=k,annihilated_sector=h,parameters=[int(z)for z in T],rank_two=j,rank_one=n)
   print(k,h,b,'rank2',j,'rank1',n,flush=True)
   R.append(out)
 with open('FMM-A1923-gap-one-rank-two-fiber-pilot-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
