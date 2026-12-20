from itertools import combinations
import sympy as S,sys
rot=int(sys.argv[1]); sign=int(sys.argv[2])
l,d,T,kappa0,z=S.symbols('l d T e z')
if len(sys.argv)>3:l,d,T,kappa0=map(S.sympify,sys.argv[3:7])
def E(i,j):
 M=S.zeros(3);M[i-1,j-1]=1;return M
D=E(1,1)-E(2,2); P=E(1,1)+E(2,2)
h,k,x,y=E(1,3),E(3,1),E(2,3),E(3,2)
Xu,Xv=E(1,2),E(2,1)
m=-1/(2*d**2);kap=(-1)**rot*(1+1/l)/3
b=1/(m*kap)
eta=kappa0; tau=T
ub=-1-(1+1/l)*eta
prod=S.factor(((2 if not rot else -1)+sign)*kap-1)
vc=prod/ub; dv=sign*d/b
ru=d*D+ub*Xu;rv=dv*D+vc*Xv
raw=[S.Matrix([[2,b]])/3,S.Matrix([[-1,b]])/3,S.Matrix([[-1,-2*b]])/3]
if rot:raw.reverse()
H=m*sum((a.T*b for a,b in zip(raw,raw[1:]+raw[:1])),S.zeros(2))
CG=S.Matrix([[S.trace(A*B) for B in [ru,rv]] for A in [ru,rv]])
assert (H.inv()-CG-S.Matrix([[0,-1/l],[1,0]])).applyfunc(S.factor)==S.zeros(2)
gu=-d+l*b*kap**2+l*tau*vc; gv=-dv-l*kap**2
gh=-l*vc;gk=-l*ub;gy=-l*tau*vc
left=[(x-l*rv,-l*gv),(y+ru,gy+gu),(h,gh)]
right=[(x+rv,gv),(y-l*ru-l*tau*h,gy-l*gu-l*tau*gh),(k,gk)]
center=[(P,l),(x,0),(y,gy),(h,gh),(k,gk),(D,0),(Xu,0),(Xv,0)]
def raw_values(A):
 v=S.Matrix([A[1,2]+S.trace(ru*A),A[2,1]+S.trace(rv*A)])
 c=(A[0,0]+A[1,1])/2
 return [(f*v)[0]+c for f in raw]
def rawQ_values(A):
 v=A[2,0]
 return (tau*A[2,1]-(eta+1)*v,v,A[0,2]+eta*v)
def term(L,R,W):
 A,a=L; B,b=R; C,c=W
 u,v,w=map(raw_values,(A,B,C))
 rawP=m*sum(u[i]*v[(i+1)%3]*w[(i+2)%3] for i in range(3))
 u,v,w=map(rawQ_values,(A,B,C))
 rawQ=sum(u[i]*v[(i+1)%3]*w[(i+2)%3] for i in range(3))-u[1]*v[1]*w[1]
 def outer(A,B):return A[2,1]*(B[1,2]-tau*B[2,0])
 qord=outer(A,B)*c+outer(B,C)*a+outer(C,A)*b
 return S.factor(S.trace(A*B*C)-rawP-rawQ-qord)
M=S.Matrix([[term(left[i],right[j],W) for W in center] for i in range(3) for j in range(3)])
# g0(t) appears only on rows 3 and 5, with coefficients -1 and +tau.
M[5,:]=(M[5,:]+tau*M[3,:]).applyfunc(S.factor)
rows=[0,1,2,4,5,6,7,8]
M=M.extract(rows,list(range(M.cols)))
if len(sys.argv)>3:
 print(M.rank(),M,flush=True);raise SystemExit
for i,r in enumerate(M.tolist()):print(i,rows[i],r,flush=True)
assert M.extract([2,6,7],[6,7,0])==S.eye(3)
assert all(M[i,3]==0 for i in [0,1,2,3,5,6,7])
const={(0,1):1,(0,-1):S.Rational(1,3),(1,1):0,(1,-1):S.Rational(2,3)}[rot,sign]
assert S.factor(M[4,3]-(-T*(eta+const)*(l+1)/(eta*l+eta+l)))==0
eqs=[eta**2+eta+S.Rational(1,3)]
Gs=[d,T,l,eta,z]
sat=1-z*d*T*l*(l+1)*(l+(1+l)*eta)
for i in [0,1,3]:
 for j in [1,2,4,5]:
  value=S.factor(M[i,j]-sum(M[i,k]*M[rr,j] for k,rr in zip([6,7,0],[2,6,7])))
  print("SCHUR",i,j,value,flush=True)
  if value:eqs.append(S.fraction(value)[0])
G=S.groebner(eqs+[sat],*Gs,order="grevlex",domain=S.QQ)
print("BASIS",list(G),flush=True)
