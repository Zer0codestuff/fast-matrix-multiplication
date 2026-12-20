"""Find localized exact physical transvections affecting two native MM15 cells."""
import argparse,collections,itertools,json,math
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--no-write',action='store_true');opt=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
C=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))
T=list(zip(*(O[k] for k in 'uvw')))
cells=[set(c['slots'])for c in C['results']]
assert len(set.union(*cells))==75
DIM=((7,7),(7,9),(9,7))
# n0=i is shared by U row and W col, n1=k by V row and U col,
# n2=j by W row and V col. On the first use I+t*E[p,q]; on the
# second use the contragredient I-t*E[q,p]. Coefficients in standard bases.
data=[((0,0),(2,1),1),((1,0),(0,1),2),((2,0),(1,1),0)]
def vec(v,k,coord,p,q,t):
    v=list(v); m,n=DIM[k]
    if coord==0:
        for i in range(n):v[p*n+i]+=t*v[q*n+i]
    else:
        for i in range(m):v[i*n+p]+=t*v[i*n+q]
    return v
def gauge(tup,k,p,q,t):
    a,b,_=data[k];z=list(tup)
    z[a[0]]=vec(tup[a[0]],*a,p,q,t)
    z[b[0]]=vec(tup[b[0]],*b,q,p,-t)
    return z
def norm(V):
    g=math.gcd(*V)
    if next(x for x in V if x)<0:g=-g
    return tuple(x//g for x in V)
def dyadt(tup,ax):
    return tuple(norm(v)for i,v in enumerate(tup)if i!=ax)
def expand(T):
    R=collections.Counter()
    for Z in T:
        S=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
        for (i,u),(j,v),(k,w) in itertools.product(*S):R[i,j,k]+=u*v*w
    return {i:x for i,x in R.items() if x}
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
assert expand(T)==truth
out=[]
for k,n in enumerate([7,7,9]):
    for p,q in itertools.permutations(range(n),2):
        Z=[gauge(u,k,p,q,1) for u in T]
        H=[i for i,(u,v) in enumerate(zip(T,Z))if list(u)!=v]
        L=[len(set(H)&C)for C in cells]
        out.append(dict(parameter=[k,p,q],free=data[k][-1],slots=H,affected=list(L),
                        n=len(H),helpers=len(H)-sum(L)))
out.sort(key=lambda q:(q['n'],-sum(n>0 for n in q['affected']),q['parameter']))
C=[c for c in out if sum(x>0 for x in c['affected'])>=2]
print('all',len(out),'at least two cells',len(C),'minimum')
for c in C[:16]:
    print(c['parameter'],c['free'],c['n'],c['affected'],c['helpers'])
for c in C[:10]:
    a,p,q=c['parameter'];H=c['slots'];L=[T[i]for i in H]
    R=expand(L)
    for t in (1,-2,3): assert expand([gauge(u,a,p,q,t)for u in L])==R
if not opt.no_write:
    with Path('FMM-A886-physical-bridge-gauge-census.json').open('x')as f:
        json.dump(dict(results=out,top_local_checks=10,parameters_checked_per_top=[1,-2,3]),f,separators=(',',':'));f.write('\n')
