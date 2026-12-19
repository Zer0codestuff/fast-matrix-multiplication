"""Exact affine dyad-hull screen for rectangular MM conditional on an output-factor multiset."""
from pathlib import Path
import itertools,json,time,collections
from binary425_D129_binary_fixed_axis_confinements import X,DIM,bits,lookup,common,bases,xor,solve_lin
from binary425_D114_pair_span_exact_hyperplanes import cols_with_reps,rep,powers,pair
from binary425_D110_mixed_slot_screen import insert,rem

def contractions():
 for q in range(1,1<<10):
  M=[0]*8
  for i,j,k in X:
   if q>>k&1:M[i]^=1<<j
  B=bases(M)
  C=[sum(((r>>j)&1)<<i for i,r in enumerate(M))for j in range(20)]
  CB=bases(C)
  assert len(B)==len(CB)
  yield q, B, CB,cols_with_reps(C),M

def rank_hull(A,B,F):
 if not F:
    U=[(a,b)for a in A for b in B];assert len(U)
    a0,b0=U[0];v=pair(a0,b0,20)
    # No-tight case spans all dyads affinely when both dim>=2, or one dim≥2:
    # relation between a1⊗b, a2⊗b, (a1+a2)⊗b is odd and sums zero.
    C=[pair(a,b,20)for a,b in U]
    if len(A)==len(B)==1:return v,[],1
    return 0,C,((1<<len(A))-1)*((1<<len(B))-1)
 U=None;D={};cnt=0
 for a in powers(A)[1:]:
    C=[rep(inv,a)for inv in F]
    assert all(c is not None for c in C)
    L=[sum(((y&x).bit_count()%2)<<j for j,x in enumerate(C))for y in B]
    y,N,_=solve_lin(L,(1<<len(C))-1)
    if y is None:continue
    def by(v):return xor(B[j]for j in bits(v))
    z=pair(a,by(y),20)
    cnt+=1<<len(N)
    if U is None:U=z
    else:insert(D,U^z)
    for v in N:insert(D,pair(a,by(v),20))
 return U,list(D.values()),cnt

def test(W,G):
 tight=[]
 for q,B,C,L,M in G:
   A=[i for i,x in enumerate(W)if (x&q).bit_count()%2]
   if len(A)<len(C):return {'status':'low contraction','cut':q,'active':len(A),'lower':len(C)}
   if len(A)==len(C):tight.append((A,B,C,L,M,q))
 H=[[[1<<i for i in range(8)],[1<<i for i in range(20)],[]]for w in W]
 for ids,B,C,L,M,q in tight:
    for j in ids:
      a,b,F=H[j]
      H[j]=[common(a,C),common(b,B),F+[L]]
 F={};Y=sum(1<<((i*20+j)*10+k)for i,j,k in X);L=[]
 def combine(x,w):
    return sum(w<<(i*10)for i in bits(x))
 for i,(w,(A,B,L0)) in enumerate(zip(W,H)):
    if not A or not B:return {'status':'zero confinement','slot':i,'tight':[r[-1]for r in tight]}
    y,B0,n=rank_hull(A,B,L0)
    if y is None:return {'status':'no rank-one dyad at slot','slot':i,'tight':[r[-1]for r in tight]}
    Y^=combine(y,w)
    for z in B0:insert(F,combine(z,w))
    L.append((len(A),len(B),n,len(B0)))
 R=rem(F,Y)
 return {'status':'outside entire slot-affine hull'if R else 'affine hull survives','hull_rank':len(F),'tight':[r[-1]for r in tight],'local_profile':sorted(collections.Counter(L).items()),'linear_defect_weight':R.bit_count()}

def main():
 P=Path('binary425-D129-fixed-axis-curated-results.json')
 K=json.loads(P.read_bytes())['results'];G=list(contractions());out=[];t=time.time()
 for r in K:
    if r['fixed_axis']!=2 or not r['source'].startswith('binary'):continue
    z=test(r['direction'],G);z['source']=r['source'];out.append(z)
    print(z,flush=True)
 Path('binary425-D131-fixedW-affine-tight-results.json').write_text(json.dumps({'shape':[2,4,5],'results':out,'elapsed':time.time()-t},indent=2)+'\n')
 print(collections.Counter(x['status']for x in out),time.time()-t)
if __name__=='__main__':main()
