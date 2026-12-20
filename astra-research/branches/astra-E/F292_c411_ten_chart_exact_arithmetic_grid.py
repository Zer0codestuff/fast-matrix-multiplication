"""Finite exact arithmetic search in all three moving-A parameters and fixed partners."""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from fractions import Fraction
from pathlib import Path
import json,time,sys
from flint import fmpq
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F258_stock_arithmetic_exact_beam import get
from F217_global_isotropy_arithmetic_descent import shear
from F208_local_GL2_arithmetic_deformations import scores,witness
from F206_rational_pencil_arithmetic_optimizer import arith,cse
from F211_verify_stochastic_signed_cse import trans
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(cert,count,depth):
 tt=time.perf_counter();J=json.load(open(cert));assert J['exact'];q,V=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,V)
 A,B,C=[q[j]*q[(j+1)%3]for j in range(3)];n=len(T);D=A+B+C;off=B+C;dd=10
 norm=lambda x:tuple((tuple(map(int,e)),fmpq(w))for e,w in x)
 P0=list(map(norm,J['numerators']));R0=list(map(norm,J['denominators']));k0=list(dict.fromkeys([*P0,*R0]));ds={a:i for i,a in enumerate(k0)};RR=[(ds[a],ds[b])for a,b in zip(P0,R0,strict=True)];den={b for a,b in RR}
 G={};Sc=[];ig=[]
 for i,U in enumerate(T):
    L=U[0].entries();s=next(w for w in L if w);Y=tuple(w/s for w in L);Sc.append(s);ig.append(G.setdefault(Y,len(G)))
 size=A*len(G);assert len(RR)==size+n*off
 def normalize(U):
    T=[]
    for A,B,C in U:
       L=Counter(abs(x)for x in A if x);v=max(L,key=lambda s:(L[s],s==1,-s))
       T.append(([x/v for x in A],B,[x*v for x in C]))
    return T
 def sh(U):return shear(shear(U,q,2,0,6,-1),q,2,1,4,-1)
 def score(U):
    best=[]
    for normed,V in enumerate([U,normalize(U)]):
      A,B,C=zip(*V,strict=True);ad,s,O=arith(A,B,C)
      S=[len(A[0]),len(B[0]),len(A)];c=[cse(R)for R in O]
      cc=[cse(trans(R,n))for R,n in zip(O,S,strict=True)]
      ll=[min(x,(z[0]+n-len(R),z[1]),key=lambda u:(sum(u),u))for x,z,n,R in zip(c,cc,S,O,strict=True)]
      best.append((sum(x+y for x,y in ll),sum(x for x,y in ll),sum(y for x,y in ll),normed,V,ad,s))
    return min(best,key=lambda r:r[:4])
 orig=score(sh([[Y.entries()for Y in U]for U in T]));print('original actual estimated',orig[:4],flush=True)
 x0='3x3x9_m63_Q_F217-global-arith-216-0.txt.gz';q,W=get(x0);bestc=score(W);bound=bestc[:3];print('existing r63',bound,flush=True)
 def val(v):
    powers=[tuple(fmpq(x)**i for i in range(6))for x in v];H={}
    spec=[]
    for L in k0:
       h=fmpq(0)
       for e,w in L:
          z=H.get(e)
          if z is None:
             z=fmpq(1)
             for i,k in enumerate(e):
                if k:z*=powers[i][k]
                if not z:break
             H[e]=z
          h+=z*w
       spec.append(h)
    if any(not spec[b]for b in den):return None
    K=[spec[a]/spec[b]for a,b in RR]
    U=[[ [w*Sc[g]for w in K[ig[g]*A:(ig[g]+1)*A]],
          K[size+g*off:size+g*off+B],
          K[size+g*off+B:size+(g+1)*off]]for g in range(n)]
    return U
 pool=tuple(map(fmpq,('-2','-1','-1/2','1/2','1','2')))
 C0=set();rng=Random(292);Z=[fmpq(0)]*dd
 for ar in range(1,depth+1):
    for I in combinations(range(dd),ar):
       if max(I)<7:continue
       for W in product(pool,repeat=ar):
          X=Z[:]
          for i,w in zip(I,W,strict=True):X[i]=w
          C0.add(tuple(X))
 for k in range(count):
    X=Z[:]
    for i in rng.sample(range(dd),rng.randrange(2,7)):X[i]=rng.choice(pool)
    if any(X[7:]):C0.add(tuple(X))
 stats=Counter();out=[];closest=[]
 for i,X in enumerate(sorted(C0,key=lambda t:(sum(bool(w)for w in t),t))):
    U=val(X)
    if U is None:stats['pole']+=1;continue
    V=sh(U);S=score(V);v=S[:3];stats['regular']+=1;stats['best total '+str(v[0])]+=1
    if len(closest)<5 or v<closest[-1][0]:
       closest.append((v,list(map(str,X))));closest.sort();del closest[5:]
    if v>=bound:continue
    bound=v;name=f'3x3x9_m63_Q_F292-joint-ARITH-{v[1]}-{v[2]}.txt.gz';h=witness(S[4],q,name)
    a=dict(parameters=list(map(str,X)),cost=v,archive=name,sha=h,output_renormalized=S[3],naive=S[5],raw_scales=S[6]);out.append(a);print('improved',a,flush=True)
    (p/'F292-C411-TEN-CHART-EXACT-ARITHMETIC-GRID.json').write_text(json.dumps(dict(records=out,baseline=orig[:3],winner=bound,stats=stats,nearest=closest,scope='Same two global shears and direct/adjoint estimated signed-CSE scoring; physical exact proof for any exported winner, independent stochastic tape needed before cost claim.'),indent=2)+'\n')
 print('complete',len(C0),bound,closest,time.perf_counter()-tt,flush=True)
 (p/'F292-C411-TEN-CHART-EXACT-ARITHMETIC-GRID.json').write_text(json.dumps(dict(records=out,baseline=orig[:3],winner=bound,stats=stats,nearest=closest,scope='Same two global shears and direct/adjoint estimated signed-CSE scoring; physical exact proof for any exported winner, independent stochastic tape needed before cost claim.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
