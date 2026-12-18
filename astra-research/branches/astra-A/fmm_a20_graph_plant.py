"""Plant a connected A-circuit on a genuinely noncommutative tensor."""
from fmm_a01_extract import *
from fmm_a03_targeted_flips import render
def basis(k):return tuple(F(j==k) for j in range(4))
p=argparse.ArgumentParser();p.add_argument('out',type=Path);z=p.parse_args()
T=[(basis(i*2+j),basis(j*2+k),basis(k*2+i)) for i in range(2) for j in range(2) for k in range(2)]
x,y=0,7;a,b,c=T[x];d,e,f=T[y]
assert all(a!=b for a,b in zip(T[x],T[y]))
R=[t for j,t in enumerate(T) if j not in (x,y)]
R.extend([(a,b,add(c,f)),(add(d,a,b=-1),b,f),(d,add(e,b,b=-1),f)])
render((2,2,2),R,z.out)
