"""Recompute the six physical bridge forms and certify their shared-C
ray obstruction with exact polynomial identities, not a finite field."""
from fmm_a1864_small_pencil_rank_one_geometry import *
from fmm_a1846_exceptional_near_isomorphism_census import iso
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target

def build(W):
 return {(4*k+a,3*k+b,c):int(M[b,c])for k,W0 in enumerate(W)for a,M in enumerate(W0)for b in range(3)for c in range(3)if M[b,c]}
def formulas(W):
 N=sp.Matrix.hstack(*[sp.Matrix(list(V))for V in W])
 U=sp.Matrix.hstack(*N.T.nullspace()).T
 x,y,z=sp.symbols('x y z');a,b,c=sp.symbols('a b c')
 f=U*sp.kronecker_product(sp.Matrix([a,b,c]),sp.Matrix([x,y,z]))
 return list(map(sp.expand,f))

def main():
 S,I,_,_=frame()
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 Y=[(J,W,build(W))for J,W in Qs()];R=[]
 for idx,(J,W,T) in enumerate(Y):
  rep=idx//3;I0=iso(T,Y[3*rep][2],(8,6,3));assert I0
  perm=I0['permutations'];sig=I0['signs']
  assert {tuple(perm[h][p[h]]for h in range(3)):z*sig[0][perm[0][p[0]]]*sig[1][perm[1][p[1]]]*sig[2][perm[2][p[2]]] for p,z in T.items()}==Y[3*rep][2]
  K=[ [residue(S[i][h],P[h])for i in J]for h in range(3)]
  a=next(j for j in range(3)if [bool(v)for v in K[j]]==[True,False,False])
  b=next(j for j in range(3)if len(pivots(K[j]))==2 and len(pivots([K[j][0],K[j][2]]))==1)
  c=3-a-b
  cv=coordinate_target(K[b][:2],K[b][2]);assert set(cv)=={0} and cv[0]
  ev=coordinate_target(K[c][:2],K[c][2]);assert set(ev)=={0,1} and all(ev.values())
  v=S[J[2]][a];b0=dict(S[J[2]][b]);m.add(b0,S[J[0]][b],-cv[0])
  q=[j for j in range(3)if not residue(v,pivots([S[i][a]for i in grp[j]]))]
  assert len(q)==1 and b0
  R.append(dict(E=J,rep=rep,isomorphism=I0,axes=[a,b,c],cut_block=q[0],B_dependency=str(cv[0]),C_coefficients={k:str(g)for k,g in ev.items()}))
  if idx not in (0,3):continue
  x,y,z=sp.symbols('x y z');a,b,c=sp.symbols('a b c')
  F,G=map(formulas,W)
  if rep==0:
   d=F;e=G
   assert all(sp.expand(u-v)==0 for u,v in zip(d,[a*z,b*(x+y),b*(z-x),c*x,b*x+c*z]))
   assert sp.expand(e[3]+e[4]-(c-b)*(y+z))==0
   assert sp.expand(e[2]-e[1]-e[4]-(b-c)*(z-x))==0
   assert sp.Matrix(e).subs(dict(zip((x,y,z),(1,-1,1)))).jacobian((a,b,c)).rank()==3
   assert sp.expand(d[0].subs(dict(zip((x,y,z),(1,-1,1))))-a)==0
   assert sp.Matrix(G).subs(dict(zip((x,y,z),(1,-1,1))))[3]==-c
   # Deficiency-one invisible linear row tests.
   Frow=[W[0][j][1,k]for j in range(4)for k in range(3)]
   assert any(Frow) and all(W[0][j][1,0]==-W[0][j][1,1]==W[0][j][1,2]for j in range(4))
   assert any(W[1][j][1,0]!=W[1][j][2,0]for j in range(4))
  else:
   d=[sp.expand(z0.subs(z,z-x))for z0 in G];e=F
   assert all(sp.expand(u-v)==0 for u,v in zip(d,[a*z,b*z,(c-b)*x,c*y,b*y+c*z-(c-b)*x]))
   assert sp.expand(d[3]+d[1]-(d[4]+d[2])-(c-b)*(y-z))==0
   assert sp.expand(e[1]-b*x)==0 and sp.expand(e[2]-b*(z-y))==0
   assert sp.Matrix(e).subs(dict(zip((x,y,z),(0,1,1)))).jacobian((a,b,c)).rank()==3
   assert any(W[1][j][2,1]!=W[1][j][1,1]for j in range(4))
   assert any(W[0][j][1,1]for j in range(4))
  R[-1]['normalforms']=[list(map(str,f))for f in (d,e)]
  # Quadratic elimination in the nonexceptional cases.
  t,D2,D3,D4,E1,E3,Eta=sp.symbols('t D2 D3 D4 E1 E3 Eta')
  if rep==0:
   v=sp.Symbol('v')
   assert sp.expand(t*(t+v*(t+D2)-D4) - (t+D2)*(v*t-D3))==sp.expand(t*t+(D3-D4)*t+D3*D2)
  else:
   v=sp.Symbol('v')
   assert sp.expand(t*(t+v*Eta-(E3-E1-Eta)) - Eta*(v*t-E1))==sp.expand(t*t-(E3-E1-Eta)*t+Eta*E1)
  print(J,'rep',rep,'checked chosen annihilator and degree-two identity',flush=True)
 with open('FMM-A1865-bridge-pencil-two-ray-certificate-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
