"""Linear weighted-reciprocal equations for the last independent cubic chart."""
from sympy import *
import argparse
P=argparse.ArgumentParser();P.add_argument('--chart',choices=['pure-Y','generic'],required=True);P.add_argument('--orientation',type=int,required=True);a=P.parse_args();eps=a.orientation
X,Y,Z,p,q,a0,b0,c0,d0=symbols('X Y Z p q a b c d');
if a.chart=='pure-Y':F=Matrix([[a0,1,c0],[b0,1,d0],[0,1,0]]);G=Matrix([[a0,1,d0],[b0,1,c0],[0,1,0]])
else:F=Matrix([[1,1,1],[1,p,p/q],[1,q,p]]);G=Matrix([[1,1,p/q],[1,p,p],[1,q,1]])
x=symbols('x:3');y=symbols('y:3');v=x+y;E=Matrix([X,Y,Z]);K=factor((prod(F*E)-prod(G*E)).coeff(X,1))
K=factor(expand(prod(F*E)-prod(G*E)).coeff(X,1).coeff(Y,1).coeff(Z,1));tau=factor(F.det()-eps*G.det())
def h(j,k):
 return factor(sum(x[(i+2)%3]*F[i,j]*F[(i+1)%3,k]-y[(i-eps)%3]*G[i,j]*G[(i+eps)%3,k] for i in range(3)))
Dsk=factor(h(0,1)-h(1,0));S0=factor(h(0,1)+h(1,0));z0=h(2,2)
A,_=linear_eq_to_matrix([h(1,1),h(1,2),h(2,1),h(0,2)-h(2,0),Dsk*tau-K*S0],v)
# r_i=(Gamma weighted pair)/(product) are the inverse coefficients. 5 moment equations, six r_i.
J=[]
for j in range(6):
 r=factor((-1)**j*A[:,[i for i in range(6) if i!=j]].det(method='domain-ge'));J.append(r)
print('K and tau',K,tau,flush=True)
print('cofactor kernel',[factor(z) for z in J],flush=True)
if not any(J):raise SystemExit('rank <5 everywhere')
G0=gcd_list(J);V=[factor(z/G0) for z in J];print('common cofactor',factor(G0),flush=True);print('primitive candidate kernel',V,flush=True)
D=dict(zip(v,V));T=factor(Dsk.subs(D));U=factor(z0.subs(D));Pc=factor(prod(V[:3])-prod(V[3:]));print('d0,HZZ,prod diff',T,U,Pc,flush=True)
print('Gram defect',factor(3*K*K*Pc-T*T*U),flush=True)
