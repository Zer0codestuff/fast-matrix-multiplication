"""Independent exact binary verifier and full 7x7x9 physical lift."""
import argparse,collections,itertools,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('log');p.add_argument('--walk-format',action='store_true');a=p.parse_args()
D=Path(a.log).read_text().splitlines();assert D
L=D[0].split()
if L[0]=='NO_CANDIDATE':
 print(D[0]);raise SystemExit(0)
assert L[0]in ('CANDIDATE','DEPENDENT_PAIR'),L
k,ax,n=map(int,L[1:]);ax,n=(0,ax)if a.walk_format else (ax,n);Z=[tuple(map(int,t.split()))for t in D[1:n+1]];assert len(Z)==n
F=json.load(open('FMM-A995-widthsix-binary-export.json'))[k]
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def support(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def XOR(A):
    a=0
    for b in A:a^=b
    return a
def tensor(Z):
    R=set()
    for u,v,w in Z:
        for i,j,z in itertools.product(support(u),support(v),support(w)):
            x=(i,j,z)
            if x in R:R.remove(x)
            else:R.add(x)
    return R
if L[0]=='DEPENDENT_PAIR':
    i,j=[x for x in range(3)if x!=ax];b=F['dims'][j];d=F['dims'][ax]
    def vec(t):return sum(t[j]<<(b*k)for k in support(t[i]))
    A={};V=[]
    for t in Z:
        x=vec(t);q=0
        while x:
            m=x.bit_length()-1
            if m not in A:A[m]=(x,q^(1<<len(V)));V.append(t);break
            y,z=A[m];x^=y;q^=z
    U=[0]*len(V)
    for k in range(d):
        x=XOR(vec(t)for t in Z if t[ax]>>k&1);q=0
        while x:
            j=x.bit_length()-1;y,z=A[j];x^=y;q^=z
        for j in support(q):U[j]^=1<<k
    Y=[]
    for t,s in zip(V,U):
        if s:z=list(t);z[ax]=s;Y.append(tuple(z))
    Z=Y
assert len(Z)<=19 and tensor(Z)==tensor(F['atoms'])
def bits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
K=set(F['physical_slots']);T=[tuple(bits(O[s][j])for s in 'uvw')for j in range(313)if j not in K]
for z in Z:T.append(tuple(XOR(F['inverse'][i][j]for j in support(x))for i,x in enumerate(z)))
expected={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
assert tensor(T)==expected and len(T)<=312
f=Path(f'FMM-A996-verified-full-F2-rank{len(T)}-packet{k}.json')
with f.open('x')as file:
    json.dump(dict(n=O['n'],m=len(T),**{s:[[v>>j&1 for j in range((49,63,63)[k])]for v in A]for k,(s,A)in enumerate(zip('uvw',zip(*T)))}),file,separators=(',',':'));file.write('\n')
print('VERIFIED',str(f),'packet',F['slots'])
