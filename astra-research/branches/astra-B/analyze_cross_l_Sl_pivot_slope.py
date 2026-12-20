"""Weighted crown with arbitrary cycle size, 3 S_l orbits plus binary residual."""
from sympy import symbols,factor
from pathlib import Path
import json
p,s,l=symbols('p s l');la=p+l-1;L=l-1
T=(-1/la,s,-la+1-s)
R=[]
for i,t in enumerate(T):
    j,k=(T[v]for v in range(3)if v!=i)
    n=-1+j+k+la*j*k;w=factor(n/((t-j)*(t-k)))
    a=factor((L+j+k+la*j*k)/n);b=factor((la+j+k+L*j*k)/n)
    R.append((w,t,a,b));print('row',i,R[-1],flush=True)
H=[factor(L+(p if i in (0,3)else 0)-sum(w*a**(3-i)*b**i for w,t,a,b in R))for i in range(4)]
print('binary coefficients',H,flush=True)
a,b,c=factor(H[1]*H[3]-H[2]**2),factor(H[1]*H[2]-H[0]*H[3]),factor(H[0]*H[2]-H[1]**2)
D=factor(b*b-4*a*c);print('disc',D,flush=True)
q=symbols('q')
Ds=factor(D.subs(s,(la-1)*(q-1)/2));print('conic',Ds,flush=True)
Path('B-E35-CROWN-ARBITRARY-Sl-ANCHOR-CONIC.json').write_text(json.dumps(dict(weights=[tuple(map(str,x))for x in R],binary=list(map(str,H)),disc=str(D),conic=str(Ds)),indent=2)+'\n')
