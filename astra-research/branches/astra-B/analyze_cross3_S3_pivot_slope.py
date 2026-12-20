"""Exact discriminant formula on the anchored −1/(p+2) binary chart."""
from sympy import symbols,factor,cancel
p,s=symbols('p s');la=p+2
T=(-1/la,s,-p-1-s)
R=[]
for i,t in enumerate(T):
    j,k=(T[v]for v in range(3)if v!=i)
    n=-1+j+k+la*j*k;w=factor(n/((t-j)*(t-k)))
    a=factor((2+j+k+la*j*k)/n);b=factor((la+j+k+2*j*k)/n)
    R.append((w,t,a,b));print('row',i,R[-1],flush=True)
H=[factor(6+(3*p if i in (0,3)else 0)-3*sum(w*a**(3-i)*b**i for w,t,a,b in R))for i in range(4)]
print('binary coefficients',H,flush=True)
a,b,c=factor(H[1]*H[3]-H[2]**2),factor(H[1]*H[2]-H[0]*H[3]),factor(H[0]*H[2]-H[1]**2)
D=factor(b*b-4*a*c);print('disc',D,flush=True)
for T in (0,1,p,p+1,p*(p+1)/(p+2),p*(p+2)/(p+3),p/(p+1),p/(p+2)):
 print(T,factor(D.subs(s,T)),flush=True)
