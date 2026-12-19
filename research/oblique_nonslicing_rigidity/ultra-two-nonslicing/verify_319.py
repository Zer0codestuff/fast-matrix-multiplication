"""Independent two-quotient proof: impossible rank >=438 with budget 319."""
import itertools,math
from pathlib import Path
T={tuple(n[:3]):n[3] for s in (Path(__file__).parent/'small_prices.tsv').read_text().splitlines() if (n:=list(map(int,s.split())))}
x=(7,7,9);B=319;R=438
P=[(u,T[tuple(sorted(u))],math.prod(u)) for u in itertools.product(*(range(1,i+1) for i in x)) if u!=x]
def gain(u,s):return math.prod(u)-math.prod(max(0,i+j-k) for i,j,k in zip(u,s,x))
audit=[]
for q,r,v in P:
 if r*R>B*v:continue
 n=B-r;full=q[:2]+(x[2],);c0=R-v;c1=R-math.prod(full)
 # Each candidate quotient gain is an independent optimistic upper bound.
 cs={(k,gain(u,q),gain(u,full)) for u,k,w in P if k<=n and k*v>=r*w};
 d=[0]*(n+1)
 for i in range(1,n+1):
  d[i]=max([d[i-1]]+[d[i-k]+g for k,g,_ in cs if k<=i])
 if d[-1]<c0:continue
 # d2[b,j] maximizes total second quotient gain for at most b price, with
 # first quotient gain j (truncated to c0). Both gains must be met jointly.
 d2=[[-1]*(c0+1) for i in range(n+1)];d2[0][0]=0
 for b in range(1,n+1):
  d2[b][:]=d2[b-1][:]
  for k,g,h in cs:
   if k>b:continue
   for j,z in enumerate(d2[b-k]):
    if z>=0:
     j2=min(c0,j+g);d2[b][j2]=max(d2[b][j2],z+h)
 val=d2[n][c0];audit.append((q,c0,val,c1));assert val<c1
assert audit==[((6,6,6),222,102,114),((6,7,5),228,53,60),((7,6,5),228,53,60)]
print('Anchor; required quotient rank; maximum simultaneous gain outside enlarged third factor; required gain:')
for rec in audit:print(*rec)
print('No budget-319 proper oblique sum can have rank 438; 437 is attained.')
