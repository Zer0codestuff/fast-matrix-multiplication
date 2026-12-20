"""Recheck the rational splitting arcs and explicit tangent-cone two-side witness."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction
import json,time,sys,hashlib
from flint import fmpq,fmpz_poly
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(path):
  tt=time.perf_counter();J=json.loads(Path(path).read_text());q,S=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,S)
  A,B,C=[q[i]*q[(i+1)%3]for i in range(3)];n=len(T);off=B+C;dd=A*n
  D=[];allint=True
  for Z in J['records']:
    if not Z.get('exact'):continue
    D0=[Fraction(x)for x in Z['denominator']];M=[]
    for p0 in Z['numerators']:
       g=[Fraction(0)]*(max([i for i,w in p0]+[-1])+1)
       for i,w in p0:g[i]=Fraction(w)
       M.append(g)
    # Independent integerize each chart with one positive scalar so a separate
    # fmpz polynomial replay sees no rational arithmetic from reconstruction.
    from math import lcm
    e=lcm(*(x.denominator for x in D0),*(x.denominator for L in M for x in L));D1=fmpz_poly([int(e*w)for w in D0]);P=[fmpz_poly([int(e*w)for w in m])for m in M]
    F=defaultdict(fmpz_poly)
    for i in range(n):
       X=[(a,w)for a in range(A)if(w:=P[i*A+a])]
       Y=[(b,w)for b in range(B)if(w:=P[dd+i*off+b])]
       Z0=[(c,w)for c in range(C)if(w:=P[dd+i*off+B+c])]
       for (a,x),(b,y),(c,z) in product(X,Y,Z0):F[a,b,c]+=x*y*z
    goal={(i*q[1]+j,j*q[2]+k,k*q[0]+i):D1**3 for i,j,k in product(*map(range,q))}
    assert {a:w for a,w in F.items()if w}==goal
    def A0(i,k,j):
       X=P[i*A+k]
       if j==0:return Fraction(int(X[0]),int(D1[0]))
       return Fraction(int(X[1]*D1[0]-X[0]*D1[1]),int(D1[0]**2))
    changes=[]
    for i,j in combinations(range(n),2):
       x,y=[T[t][0].entries()for t in (i,j)];u=next(a for a,w in enumerate(x)if w)
       if not y[u]or any(y[a]*x[u]!=x[a]*y[u]for a in range(A)):continue
       core=[]
       for a,b in combinations(range(A),2):
          h=A0(i,a,1)*A0(j,b,0)+A0(i,a,0)*A0(j,b,1)-A0(i,b,1)*A0(j,a,0)-A0(i,b,0)*A0(j,a,1)
          if h:core.append((a,b,str(h)))
       if core:changes.append(dict(pair=[i,j],wedge_derivative=core))
    assert changes
    # Sample arc coordinate replay with exact rationals, and new proportionality fingerprint.
    candidates=[];B0=64
    for v in (fmpq(1,2),fmpq(-1,2),fmpq(2),fmpq(1)):
       def ev(P,v):
          a=fmpq(0)
          for w in reversed(P.coeffs()):a=a*v+w
          return a
       z=ev(D1,v)
       if not z:continue
       L=[]
       for i in range(n):
          U=[P[i*A:i*A+A],P[dd+i*off:dd+i*off+B],P[dd+i*off+B:dd+(i+1)*off]]
          L.append((Fraction(1),tuple({j:Fraction(str(w/z))for j,A in enumerate(X)if(w:=ev(A,v))}for X in U)))
       L=[(w,Q)for w,Q in L if all(Q)];d,R=pack(q,L);Q=unpack(d,R);assert check_q(d,Q)
       H=[]
       for axis in range(3):
          G=Counter()
          for Q0 in Q:
             W=Q0[axis].entries();s=next(w for w in W if w);G[tuple(w/s for w in W)]+=1
          H.append(dict(Counter(G.values())))
       candidates.append(dict(parameter=str(v),rank=len(R),proportionality_histograms=H))
    a=dict(probe=Z['probe'],denominator_degree=D1.degree(),exact_tensor_positions=len(F),first_order_splitting_pairs=changes,sampled_regular=candidates);D.append(a)
    print({k:v if k!='first_order_splitting_pairs'else len(v)for k,v in a.items()},flush=True)
  W=dict(source=J['source'],records=D,curve_SHA=hashlib.sha256(Path(path).read_bytes()).hexdigest(),seconds=time.perf_counter()-tt,
         scope='All reconstructed polynomial tensor identities replayed independently in Z[t], and actual projective A-pair splitting verified by nonzero first-derivative wedge coefficients at origin. Together with F239 and the 283-dimensional actual gauge-plus-fixed-A chart, this witnesses reducible tangent cone of the reduced full scheme at c411, not exact component or rank classification.')
  (p/'F255-C411-EXACT-SPLIT-CURVE-AND-REDUCED-SINGULARITY.json').write_text(json.dumps(W,indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1])
