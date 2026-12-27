from fractions import Fraction as F
import random,json
rng=random.Random(826417)
c=dict(graph_cells=0,threshold_cells=0,dilation_cells=0,retained_edges=0,layer_reconstructions=0)
for m,n in ((2,5),(3,7),(7,19),(11,23)):
 N=m+n
 for pi in (F(1,8),F(1,4),F(1,2),F(3,4)):
  d=N*pi
  for k in range(12):
   O=[[int(rng.randrange(pi.denominator)<pi.numerator) for j in range(n)] for i in range(m)]
   dr=[sum(row) for row in O];dc=[sum(O[i][j] for i in range(m)) for j in range(n)]
   T=[x>2*d for x in dr];U=[y>2*d for y in dc]
   P=[[O[i][j]*int(not T[i] and not U[j]) for j in range(n)] for i in range(m)]
   assert all(sum(row)<=2*d for row in P)
   assert all(sum(P[i][j] for i in range(m))<=2*d for j in range(n))
   c['retained_edges']+=sum(map(sum,P));c['graph_cells']+=m*n
   for comp in range(2):
    A=[[F(rng.randrange(-8,9),8) for j in range(n)] for i in range(m)]
    B=[[F(0) for j in range(n)] for i in range(m)]
    for sign in (-1,1):
     vals=sorted({F(0)}|{max(F(0),sign*x) for row in A for x in row})
     for lo,hi in zip(vals,vals[1:]):
      H=[[int(sign*A[i][j]>=hi) for j in range(n)] for i in range(m)]
      W=[[P[i][j]*H[i][j] for j in range(n)] for i in range(m)]
      assert all(W[i][j]<=P[i][j] and W[i][j]<=O[i][j]*H[i][j] for i in range(m) for j in range(n))
      for i in range(m):
       for j in range(n):
        B[i][j]+=sign*(hi-lo)*(W[i][j]-pi*H[i][j]);c['threshold_cells']+=1
    assert all(B[i][j]==(P[i][j]-pi)*A[i][j] for i in range(m) for j in range(n))
    c['layer_reconstructions']+=m*n
    # actual off-diagonal dilation, square block identity over rationals.
    D=[[F(0) for _ in range(N)] for _ in range(N)]
    for i in range(m):
     for j in range(n):D[i][m+j]=D[m+j][i]=B[i][j]
    inds=[0,m-1,m,N-1]
    for i in inds:
     for j in inds:
      q=sum(D[i][k]*D[k][j] for k in range(N))
      if i<m and j<m:v=sum(B[i][k]*B[j][k] for k in range(n))
      elif i>=m and j>=m:v=sum(B[k][i-m]*B[k][j-m] for k in range(m))
      else:v=0
      assert q==v;c['dilation_cells']+=1
print(json.dumps(c,sort_keys=True))
