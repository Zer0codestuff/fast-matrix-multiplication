"""One-axis freely solved exact completion with two axes carrying one Laurent core."""
import collections,itertools,json,random,math,sys
from flint import fmpz_mat,fmpz_poly
B=int(sys.argv[1]);axis=int(sys.argv[2])
D=(49,63,63);K=[i for i in range(3)if i!=axis];N=D[K[0]]*D[K[1]]
a,b=K
Q=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
R=[tuple(O[k][i]for k in 'uvw')for i in range(313)if i not in set(Q['cores'][B]['slots'])]
def pair(X,Y):
 return {i*D[b]+j:v*w for i,v in enumerate(X)if v for j,w in enumerate(Y)if w}
P=[pair(X[a],X[b])for X in R]
M=fmpz_mat([[V.get(i,0)for i in range(N)]for V in P])
H,den,rank=M.rref()
L=[];PIV=set()
for k in range(rank):
 i=next(i for i in range(N)if H[k,i]);assert H[k,i]==den;PIV.add(i)
 L.append((i,{j:int(H[k,j])for j in range(i+1,N)if H[k,j]}))
def quot(V):
 S=collections.Counter({j:int(den)*v for j,v in V.items() if j not in PIV})
 for i,Z in L:
  if a0:=V.get(i,0):
   for j,v in Z.items():S[j]-=a0*v
 assert not any(S[i]for i in PIV)
 return {j:v for j,v in S.items()if v}
def normalize(C):
 g=math.gcd(*(v for V in C for v in V.values()))
 return [{j:v//g for j,v in V.items()}for V in C]if g else C
Y=[{}for _ in range(D[axis])]
for i,k,j in itertools.product(range(7),range(7),range(9)):
 z=(7*i+k,9*k+j,7*j+i);Y[z[axis]][z[a]*D[b]+z[b]]=1
Y=[normalize([quot(x)])[0]for x in Y]
G=[]
with open(f'FMM-A687-multilayer-block{B}.txt')as f:
 for _ in range(14):
  T=[]
  for k in range(3):
   n,*Z=map(int,next(f).split());assert len(Z)==3*n
   T.append(list(zip(Z[::3],Z[1::3],Z[2::3])))
  V=collections.defaultdict(collections.Counter)
  for (e,i,p),(f0,j,q)in itertools.product(T[a],T[b]):V[e+f0][i*D[b]+j]+=p*q
  C=normalize([quot(V[e])for e in range(min(V),max(V)+1)])
  # Removing an overall integer or monomial scaling preserves column lines at every t != 0.
  while len(C)>1 and not C[-1]:C.pop()
  while len(C)>1 and not C[0]:C.pop(0)
  G.append(C)
print(B,axis,'reg span',rank,'polynomial degrees',[len(Q)-1 for Q in G], 'target nonzero',sum(map(bool,Y)),flush=True)
rows=sorted(set().union(*(set(V)for C in G for V in C),*(set(x)for x in Y)))
pol=[[fmpz_poly([V.get(i,0)for V in C])for C in G]for i in rows]; YY=[[y.get(i,0)for y in Y]for i in rows]
def rowpiv(M):
 H,c,r=M.rref()
 return [next(i for i in range(M.ncols())if H[k,i])for k in range(r)]
def interp(v):
 P=fmpz_poly([0]);p=fmpz_poly([1]);n=0;fac=1
 while v:
  a,r=divmod(v[0],fac);assert r==0
  P+=a*p
  p*=fmpz_poly([-n,1]);n+=1;fac*=n
  v=[y-x for x,y in zip(v,v[1:])]
 return P
degree=sum(len(C)-1 for C in G)
rng=random.Random(8011+B*100+axis)
hist=[]; gd=fmpz_poly([0]); targetidx=[j for j,y in enumerate(Y)if y]
seen=set();K0=0
for rep in range(75):
 j=targetidx[rep] if rep<len(targetidx)else rng.choice(targetidx);z=(1 if rep%2 else -1)*(1+rep%4)
 perm=list(range(len(rows)));rng.shuffle(perm)
 # Find an augmented full 15-minor by choosing specialized pivots, independent of the degree bound.
 mat=fmpz_mat([[pol[i][k](z)if k<14 else YY[i][j]for i in perm]for k in range(15)])
 p=[perm[t]for t in rowpiv(mat)]
 K0=max(K0,len(p))
 if len(p)<15:continue
 p=sorted(p); key=(j,tuple(p))
 if key in seen:continue
 seen.add(key)
 PP=[pol[i]+[fmpz_poly([YY[i][j]])]for i in p]
 def det(z):return fmpz_mat([[u(z)for u in V]for V in PP]).det()
 W=interp([det(z)for z in range(degree+1)])
 assert W(z)==det(z) and W(degree+2)==det(degree+2) and W
 g=math.gcd(*(int(x)for x in W.coeffs()));Wp=fmpz_poly([int(x)//g for x in W.coeffs()])
 gd=gd.gcd(Wp); nz=[i for i,v in enumerate(gd.coeffs())if v]
 hist.append(dict(target_slice=j,coordinates=[rows[i]for i in p],primitive_minor=[int(x)for x in Wp.coeffs()],gcd=[int(x)for x in gd.coeffs()]))
 print('minor',rep,'slice',j,'max',degree,'poly',W.degree(),'gcd',gd,flush=True)
 if len(nz)==1:break
with open(f'FMM-A689-exact-specialized-pair-span-block{B}-axis{axis}.json','x')as f:
 json.dump(dict(block=B,axis=axis,anchor_pair_rank=rank,normalized_degrees=[len(C)-1 for C in G],quotient_coordinates=len(rows),minors=hist,
  obstruction_every_nonzero_specialization=bool(hist)and sum(x!=0 for x in hist[-1]['gcd'])==1,
  max_augmented_rank_sampled=K0,scope='298 regular paired factors frozen; one Laurent core varying with one nonzero common t; arbitrary all 312 third factors. No statement about changing paired factors or positive characteristic.'),f,separators=(',',':'));f.write('\n')
