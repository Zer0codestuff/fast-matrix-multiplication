"""One exact full-support rank-four center on each irreducible bad component."""
from fmm_a1925_c4_gap_one_segre_projection import *
def one(K):
 D=sp.Matrix.hstack(*[(M).T for M in K])
 assert D.rows==4 and D.cols==6
 if D.rank()!=4: return None
 N=[sp.Matrix(2,3,list(x))for x in D.nullspace()]
 R=sp.Matrix.vstack(*N).rank()
 return dict(kernel_support=R,centers=[str(x)for x in N])if R==3 else None
def main():
 R=[]
 for k,h in it.product(range(3),range(2)):
  base,keep=newFam(k,h)
  a,b,c,d=sp.symbols('a b c d')
  AB=[(base[j]+[a,c][j-2]*keep[0]+[b,d][j-2]*keep[1])[2:,:]for j in [2,3]]
  ss=1 if k==0 else -1
  eta=-1 if k==1 else 1
  eqs=[a*d-b*c,a,b+1,b+d,a+c+1]if h==0 else[a*d-b*c,b,a+1,ss*a+c,ss*(b-eta)+d]
  for i,eq in enumerate(eqs):
   ans=None;f=max(eq.free_symbols,key=str);sub=sp.solve(eq,f)[0]
   for A in it.product(range(-3,4),repeat=3):
    d0=dict(zip(sorted({a,b,c,d}-{f},key=str),A));val=sub.subs(d0)
    if not val.is_Rational:continue
    d0[f]=val
    if sum(Q0.subs(d0)==0 for Q0 in eqs)!=1:continue
    out=one([M.subs(d0)for M in AB])
    if out:
     ans=dict(param={str(k):str(v)for k,v in d0.items()},**out)
     break
   assert ans,(k,h,i,eq)
   R.append(dict(core=k,sector=h,component=i,eq=str(eq),**ans))
 print('30 independent exact specialization witnesses of full B support, separated by divisor')
 with open('FMM-A1929-generic-exceptional-centers-replay-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
