from itertools import combinations
import sympy as S,sys
rot=int(sys.argv[1]); sign=int(sys.argv[2])
KK,DV,UB,ND,NB,NC,AL=S.symbols('k d p n b c a')
if len(sys.argv)>3:KK,DV,UB,ND,NB,NC,AL=map(S.sympify,sys.argv[3:10])
def E(i,j):
 M=S.zeros(3);M[i-1,j-1]=1;return M
D=E(1,1)-E(2,2);P=E(1,1)+E(2,2);h,k,x,y=E(1,3),E(3,1),E(2,3),E(3,2)
Xu,Xv=E(1,2),E(2,1)
cc=1;dd=-2*AL-1 # alpha=gamma because physically paired
m=-1/(2*DV**2); bb=1/(m*KK) # singleton raw m and b normalization
prod=S.factor(((2 if not rot else -1)+sign)*KK-1)
xi=1-(-1)**rot*3*KK
ru=DV*D+UB*Xu;rv=(sign*DV/bb)*D+(prod/UB)*Xv
rn=ND*D+NB*Xu+NC*Xv
U=-S.trace(rv*rn);V=-S.trace(ru*rn); N=S.trace(rn*rn)+2*U*V
raw=[S.Matrix([[2,bb]])/3,S.Matrix([[-1,bb]])/3,S.Matrix([[-1,-2*bb]])/3]
if rot:raw.reverse()
H=m*sum((a.T*b for a,b in zip(raw,raw[1:]+raw[:1])),S.zeros(2))
CG=S.Matrix([[S.trace(A*B) for B in [ru,rv]] for A in [ru,rv]])
assert (H.inv()-CG-S.Matrix([[0,xi],[1,0]])).applyfunc(S.factor)==S.zeros(2)
left=[rv+xi*x-cc*(xi-1)*U*h,k+cc*(rn-U*ru+V*x)-cc**2*N*h]
right=[ru+xi*y,rv+x,k,h+dd*(rn+V*x+U*y)]
center=[P]+[r-S.trace(rn*r)*(cc*h+dd*k) for r in [D,Xu,Xv]]
def rawP_values(A):
 v=S.Matrix([A[1,2]+S.trace(ru*A),A[2,1]+S.trace(rv*A)])
 c=(A[0,0]+A[1,1])/2
 return [(f*v)[0]+c for f in raw]
def rawQ_values(A):
 v=A[0,2]/cc+A[2,0]/dd+U*A[1,2]+V*A[2,1]+S.trace(rn*A)
 return (cc*A[2,0]+AL*v,v,dd*A[0,2]+AL*v)
def term(A,B,C):
 u,v,w=map(rawP_values,(A,B,C))
 rawP=m*sum(u[i]*v[(i+1)%3]*w[(i+2)%3] for i in range(3))
 u,v,w=map(rawQ_values,(A,B,C))
 rawQ=sum(u[i]*v[(i+1)%3]*w[(i+2)%3] for i in range(3))-u[1]*v[1]*w[1]
 a=S.factor(S.trace(A*B*C)-rawP-rawQ)
 return S.factor(S.rem(S.fraction(a)[0],3*AL**2+3*AL+1,AL)/S.fraction(a)[1]) if len(sys.argv)==3 else a
M=S.Matrix([[term(A,B,C) for C in center] for A in left for B in right])
for i,r in enumerate(M.tolist()):print(i,r,flush=True)
if len(sys.argv)>3:
 print("rank",M.rank());raise SystemExit
# Use a numeric specialization only to order candidate minors; algebraic stats below are exact.
M0=M.subs({KK:2,DV:3,UB:4,ND:2,NB:4,NC:1,AL:S.Rational(1,4)})
for I in combinations(range(M.rows),4):
 if M0.extract(I,range(4)).det()==0:continue
 det=S.factor(M.extract(I,range(4)).det(method='domain-ge'))
 num,den=S.fraction(det)
 nf=S.factor(S.rem(num,3*AL**2+3*AL+1,AL))
 print("MINOR",I,nf,den,flush=True)
 if I>(0,1,2,7):break
