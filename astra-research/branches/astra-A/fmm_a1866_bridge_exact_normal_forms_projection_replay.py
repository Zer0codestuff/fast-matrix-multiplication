"""Independent projector/zero-locus audit of the bridge proof over Q."""
import sympy as sp,json
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1865_bridge_pencil_two_ray_certificate import formulas,Qs
def M(X):return sp.Matrix(36,len(X),lambda i,j:sp.Rational(X[j].get(i,0)))
def main():
 S,I,_,_=frame();D=[M([S[i][h]for i in I])for h in range(3)]
 R=json.load(open('FMM-A1865-bridge-pencil-two-ray-certificate-result.json'));A=[]
 for z in R:
  J=z['E'];a,b,c=z['axes'];N=[M([S[i][h]for i in J])for h in range(3)]
  W=[sp.Matrix.hstack(*F.T.nullspace()).T*N[h]for h,F in enumerate(D)]
  assert W[a].rank()==1 and any(W[a][:,0]) and not any(W[a][:,1:])
  assert W[b][:,:2].rank()==W[c][:,:2].rank()==2
  assert W[b][:,[0,2]].rank()==1
  assert W[c][:,[0,2]].rank()==W[c][:,[1,2]].rank()==2
  p=sp.Rational(z['B_dependency'])
  assert W[b][:,2]==p*W[b][:,0] and any(N[b][:,2]-p*N[b][:,0]) and any(N[a][:,1]) and any(N[a][:,2])
  A.append(dict(E=J,first_pin=True,second_pin=True,third_pin=True,covered_rays=[str(p)]+list(z['C_coefficients'].values())))
 for J,W in Qs():
  if J[0]not in (12,15):continue
  B=[]
  for i,V in enumerate(W):
   if J[0]==12:
    rows=[(g[1,:] if i==0 else g[1,:]-g[2,:])for g in V];c0=[1,-1,1]
   else:
    rows=[(g[1,:] if i==0 else g[2,:]-g[1,:])for g in V];c0=[0,1,1]
   H=sp.Matrix.vstack(*rows)
   assert H.rank()==H.col_join(sp.Matrix([c0])).rank()==1
   x,y,z=sp.symbols('x y z');a,b,c=sp.symbols('a b c')
   f=sp.Matrix(formulas(V))
   assert f.subs(dict(zip((x,y,z),c0))).jacobian((a,b,c)).rank()==3
   B.append(dict(sector=i,rank_one_annihilator=[str(x)for x in H],fixed_C=c0,injective_at_fixed_C=True))
  A.append(dict(E=J,row_tests=B))
 with open('FMM-A1866-bridge-exact-normal-forms-projection-replay-result.json','x')as file:json.dump(A,file,indent=2)
if __name__=='__main__':main()
