"""Remaining decomposable native rays: exact exceptional-line incidence."""
from fmm_a1925_c4_gap_one_segre_projection import *
def main():
 a,b,c,d,p,q=sp.symbols('a b c d p q')
 R=[]
 for k,h in [(0,0),(0,1),(1,1),(2,1)]:
  base,keep=newFam(k,h)
  AB=[(base[j]+[a,c][j-2]*keep[0]+[b,d][j-2]*keep[1])[2:,:]for j in [2,3]]
  AA=sp.Matrix.vstack(*[M[:2,:]for M in base[:2]])
  ss=1 if k==0 else -1
  eta=-1 if k==1 else 1
  choices=[({b:-1},[1,0]),({c:-a-1},[1,1])]if h==0 else [({a:-1},[1,0]),({d:ss*(eta-b)},[ss,1])]
  for h0,(sub,z) in enumerate(choices):
   K=[M.subs(sub)for M in AB]
   H=(z[0]*K[0]+z[1]*K[1]).applyfunc(sp.factor)
   N=H.T.nullspace();assert len(N)==1
   K1=K[1]if z[0]else K[0]
   ell=(N[0].T*K1).applyfunc(sp.factor)
   r=(ell*AA.inv()).applyfunc(sp.factor)
   assert sp.Matrix(2,2,list(r)).det().factor()==0
   uu=next(v for v in sp.Matrix(2,2,list(r)).columnspace()if any(v))
   v0,v1=H.T.rref(simplify=True)[1]
   v=p*sp.eye(3)[v0,:]+q*sp.eye(3)[v1,:]
   c0=v*H;d0=v*K1
   R0=sp.Matrix([[uu[0],0,uu[1],0],[0,uu[0],0,uu[1]]])*AA
   G=[sp.factor(sp.Matrix.vstack(c0,d0,ell,R0[i,:]).det())for i in [0,1]]
   print(k,h,h0,'params',sub,'indices',[v0,v1],'g',G,'c=',c0,'ell=',ell,flush=True)
   R.append(dict(core=k,sector=h,component=h0,poly=list(map(str,G)),hook_coordinates=list(map(str,c0)),ray=list(map(str,ell))))
 with open('FMM-A1927-one-center-ruling-remnant-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
