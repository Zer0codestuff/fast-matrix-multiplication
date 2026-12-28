import itertools as I,random,json,math
P=10007
def tr(a):return list(map(list,zip(*a)))
def mv(a,v):return [sum(x*y for x,y in zip(row,v))%P for row in a]
def mm(a,b):return [mv(tr(b),row) for row in a]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def rr(a,n=None):
 if n is None:n=len(a[0])
 a=[r[:] for r in a]; piv=[]; t=0
 for j in range(n):
  k=next((k for k in range(t,len(a)) if a[k][j]%P),None)
  if k is None:continue
  a[k],a[t]=a[t],a[k]; z=pow(a[t][j],-1,P);a[t]=[v*z%P for v in a[t]]
  for k in range(len(a)):
   if k!=t and a[k][j]%P:
    c=a[k][j];a[k]=[(v-c*w)%P for v,w in zip(a[k],a[t])]
  piv.append(j);t+=1
  if t==len(a):break
 return a,piv
def rank(a,n=None):return len(rr(a,n)[1])
def null(a,n):
 a,piv=rr(a,n);d={v:i for i,v in enumerate(piv)}
 return [[int(i==j) if i not in d else -a[d[i]][j]%P for i in range(n)] for j in range(n) if j not in d]
def solve(a,b):
 n=len(a[0]);z,piv=rr([x+y for x,y in zip(a,b)],n)
 assert len(piv)==n and all(not any(row[n:]) for row in z[n:])
 return [row[n:] for row in z[:n]]
def inv(a):return solve(a,eye(len(a)))
def sub(a,b):return [[(x-y)%P for x,y in zip(u,v)] for u,v in zip(a,b)]
def scale(a,c):return [[c*x%P for x in row] for row in a]
def kron(a,b):return [x*y%P for x in a for y in b]
def base(q,n,r,seed=1):
 h=(q-1)//2; S=list(I.combinations(range(q),h)); T=list(I.combinations(range(q),h+1)); d=len(T); lookup={t:i for i,t in enumerate(T)}
 rng=random.Random(seed); a=[[rng.randrange(P) for _ in range(q)] for _ in range(r)];b=[[rng.randrange(P) for _ in range(n)] for _ in range(r)];c=[[rng.randrange(P) for _ in range(n)] for _ in range(r)]
 ops=[[(i,lookup[tuple(sorted(s+(i,)))],(-1)**sum(j<i for j in s)) for i in range(q) if i not in s] for s in S]
 def W(bank):
  rows=[]
  for l in range(r):
   for op in ops:
    row=[0]*(d*n)
    for i,j,z in op:row[j*n:(j+1)*n]=[(a[l][i]*bank[l][t]*z)%P for t in range(n)]
    rows.append(row)
  return rows
 target=r*math.comb(q-1,h)
 WB,WC=W(b),W(c)
 assert rank(WB)==target and rank(WC)==target
 tensor=[[[sum(a[l][i]*b[l][j]*c[l][k] for l in range(r))%P for k in range(n)] for j in range(n)] for i in range(q)]
 M=[[0]*(d*n) for _ in range(d*n)]
 for s,op in enumerate(ops):
  for i,t,sgn in op:
   for j in range(n):M[t*n+j][s*n:(s+1)*n]=[sgn*x%P for x in tensor[i][j]]
 K=null(tr(M),d*n);assert len(K)==d*n-target
 assert all(all(x==0 for x in mv(K,w)) for w in WB)
 Q=[]
 for z in K:
  for op in ops:
   row=[0]*(q*n)
   for i,j,sgn in op:row[i*n:(i+1)*n]=[sgn*v%P for v in z[j*n:(j+1)*n]]
   Q.append(row)
 L=null(Q,q*n);assert len(L)==r and all(not any(mv(Q,kron(x,y))) for x,y in zip(a,b))
 # Symmetric one-step prolongation, coefficient space A⊗L.
 G=[]
 for i,j in I.combinations(range(q),2):
  for k in range(n):
   z=[0]*(q*r)
   for l,row in enumerate(L):z[i*r+l]=row[j*n+k];z[j*r+l]=-row[i*n+k]%P
   G.append(z)
 SL=null(G,q*r);assert len(SL)==r
 A=tr([z[:r] for z in SL]);B=tr([z[r:2*r] for z in SL]);E=mm(B,inv(A));LM=tr(L)
 vals=[x[1]*pow(x[0],-1,P)%P for x in a];assert len(set(vals))==r
 V=[]
 for val in vals:
  z=null(sub(E,scale(eye(r),val)),r);assert len(z)==1;V.append(z[0])
 V=tr(V);Z=mm(LM,V)
 flat=[row for mat in tensor for row in mat]
 R=solve(LM,flat);C=mm(inv(V),R)
 assert mm(Z,C)==flat
 for v in tr(Z):
  assert rank([v[i*n:(i+1)*n] for i in range(q)])==1
 # Third symmetric lift in A⊗S2 with coordinates A⊗A⊗L.
 G3=[]
 for i,j in I.combinations(range(q),2):
  for k in range(r):
   g=[0]*(q*r)
   for l,row in enumerate(SL):
    g[i*r+l]=row[j*r+k];g[j*r+l]=-row[i*r+k]%P
   G3.append(g)
 S3=null(G3,q*r);assert len(S3)==r
 PT=[];P1=[]
 for z in S3:
  PT.append([sum(z[i*r+l]*SL[l][i*r+k] for i in range(q) for l in range(r))%P for k in range(r)])
  P1.append([sum(z[l]*SL[l][k] for l in range(r))%P for k in range(r)])
 E3=mm(tr(P1),inv(tr(PT)))
 lam=[x[0]**2*pow(sum(v*v for v in x)%P,-1,P)%P for x in a]
 assert len(set(lam))==r
 V3=[]
 for val in lam:
  e=null(sub(E3,scale(eye(r),val)),r);assert len(e)==1;V3.append(e[0])
 V3=tr(V3);Z3=mm(LM,V3);C3=mm(inv(V3),R)
 assert mm(Z3,C3)==flat
 assert all(rank([v[i*n:(i+1)*n] for i in range(q)])==1 for v in tr(Z3))
 # Each flattened rank-one line must be its actual planted direction.
 for l,v in enumerate(tr(Z3)):
  targetline=kron(a[l],b[l]);assert rank([v,targetline])==1
 # Additional slice coefficient chart before eigenvalues: construct row-power stacks.
 X=LM[:n];rowblocks=[]
 for u in X[:2]:
  stack=[];row=u
  for _ in range(r):stack.append(row);row=mv(tr(E),row)
  rowblocks.extend(tr(mm(stack,R)))
 assert rank(rowblocks)==r
 coeff=[rng.randrange(P) for _ in range(r)]
 # arbitrary planted extra a coefficient and first two rows.
 extra=[[sum(coeff[l]*b[l][j]*c[l][k] for l in range(r))%P for k in range(n)] for j in range(n)]
 gp=solve(rowblocks,[[v] for row in extra[:2] for v in row])
 for l,val in enumerate(vals):
  assert sum(gp[j][0]*pow(val,j,P) for j in range(r))%P == coeff[l]*pow(a[l][0],-1,P)%P
 return {'q':q,'n':n,'r':r,'koszul_rank':target,'inverse_wedge_dim':len(L),'symmetric_dim':len(SL),'third_symmetric_dim':len(S3),'trace_eigenlines':len(lam),'quotient_direct_rank':r*(d*math.comb(q-1,h)-1),'reconstructed_cells':q*n*n,'extra_polynomial_coefficients':len(gp)}
def mulpoly(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%P
 return z
def fpower(z,t):
 a=[1]
 for _ in range(t):a=mulpoly(a,[-z%P,1])
 return a
def prod(xs,t):
 a=[1]
 for x in xs:a=mulpoly(a,fpower(x,t))
 return a
def crtcheck(h):
 t=h; q=2*h+1; cnt=0
 for i in range(1,q+1):
  others=[j for j in range(1,q+1) if j!=i];J=others[:h];outside=others[h:]
  cols=[prod(J,t)]
  for j in J:
   fixed=[k for k in J if k!=j]
   for o in outside:cols.append(prod(fixed+[o],t))
  assert len(cols)==h*h+1 and rank(cols)==h*t+1
  cnt+=1
 return cnt
def cyclecheck(n):
 X=[[i+1 if i==j else 0 for j in range(n)] for i in range(n)]
 L=[[int(i==(j+1)%n) for j in range(n)] for i in range(n)]
 assert rank(sub(mm(X,L),mm(L,X)))==n
 return n
bases=[base(5,10,16),base(7,10,17)]
print(json.dumps({'prime':P,'bases':bases,'polynomial_CRT_profiles':sum(crtcheck(h) for h in range(2,8)),'cycle_dimensions':[cyclecheck(n) for n in range(2,21)]},sort_keys=True))

