"""Determine the native C-ray relative to the primary ruling on each bad hypersurface."""
from fmm_a1925_c4_gap_one_segre_projection import *
def main():
 a,b,c,d=sp.symbols('a b c d')
 R=[]
 for k,h in [(0,0),(0,1),(1,1),(2,1)]:
  base,keep=newFam(k,h)
  AB=[(base[j]+[a,c][j-2]*keep[0]+[b,d][j-2]*keep[1])[2:,:]for j in [2,3]]
  AA=sp.Matrix.vstack(*[M[:2,:]for M in base[:2]])
  assert AA.det()
  ss=1 if k==0 else -1
  eta=-1 if k==1 else 1
  forms=[({d:b*c/a},[c,-a]),({a:0},[1,0]),({b:-1},[1,0]),({d:-b},[1,1]),({c:-a-1},[1,1])]if h==0 else [
    ({d:b*c/a},[c,-a]),({b:0},[1,0]),({a:-1},[1,0]),({c:-ss*a},[ss,1]),({d:ss*(eta-b)},[ss,1])]
  for h0,(sub,z) in enumerate(forms):
   K=[M.subs(sub)for M in AB]
   H=(z[0]*K[0]+z[1]*K[1]).T
   N=H.nullspace();assert len(N)==1
   K1=K[1]if z[0]else K[0]
   w=(N[0].T*K1).applyfunc(sp.factor)
   r=(w*AA.inv()).applyfunc(sp.factor)
   delta=sp.factor(sp.Matrix(2,2,list(r)).det())
   print(k,h,h0,'native',list(w),'primary',list(r),'decomp',delta,flush=True)
   R.append(dict(core=k,sector=h,component=h0,root=z,coordinates=list(map(str,r)),det=str(delta)))
 with open('FMM-A1926-one-center-native-ray-ruling-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
