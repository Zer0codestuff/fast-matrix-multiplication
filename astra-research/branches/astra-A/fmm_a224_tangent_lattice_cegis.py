"""Find ternary or lower-even exact schemes inside a verified local tangent lattice."""
from fmm_a213_fixed_trade_bound2_cegar import *
import random

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('left',type=Path);p.add_argument('hensel',type=Path);p.add_argument('tangents',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=48);p.add_argument('--target',type=int,default=8);p.add_argument('--lambda',dest='lam',type=int,default=4);p.add_argument('--direction-cap',type=int,default=75);a=p.parse_args();start=time.monotonic()
 sh,T=data(a.native);Z=json.loads(a.hensel.read_bytes());K=Z['unchanged_native_slots'];J=Z['anchors'];A=json.loads(a.left.read_bytes());D=[np.array(A[k],dtype=np.int64) for k in ('u','v','w')];F=[v[len(K):] for v in D];Y=ev(matrices([T[i] for i in J]));Q=json.loads(a.tangents.read_bytes())['raw_tangents'];assert not np.any(Y-ev(F))
 dims=[w.shape[1] for w in F];off=[0,38*dims[0],38*(dims[0]+dims[1])];base=np.concatenate([w.ravel() for w in F]);
 # Favor true affine directions and directions directly touching the even-coefficient objective.
 Q.sort(key=lambda t:(not t['affine'],-sum(abs(base[i])==2 for i,x in t['direction']),len(t['direction'])))
 Q=Q[:a.direction_cap];H=defaultdict(list)
 for i,d in enumerate(Q):
    for k,j in d['direction']:H[k].append((i,j))
 # Two times the actual coefficient. Width 15 dominates absolute sums from allowed direction coefficients,
 # and 8*Brent contributions since all actual coefficients are bounded by two.
 width=15;z=z3.Solver();z.set(timeout=1800);V=[z3.BitVec(f'd_{i}',width) for i in range(len(Q))]
 def b(v):return z3.BitVecVal(int(v),width)
 for v in V:z.add(v>=b(-a.lam),v<=b(a.lam))
 E={};cost=[];const=sum(abs(v)==2 for j,v in enumerate(base) if j not in H)
 for i,R in H.items():
    w=b(2*base[i]);
    for k,t in R:w=w+V[k]*b(t)
    E[i]=w;z.add(w&b(1)==b(0),w>=b(-4),w<=b(4));cost.append((z3.Or(w==b(-4),w==b(4)),1))
 z.add(z3.PbLe(cost,a.target-const) if const<=a.target else z3.BoolVal(False));
 print(dict(directions=len(Q),affected_coefficients=len(E),constant_even_coefficients=int(const),target=a.target),flush=True)
 hist=[];seen=set();win=None;outstat='incomplete';best=10000;r=0
 def pick(e):
   i,l=divmod(int(e),dims[1]*dims[2]);j,k=divmod(l,dims[2]);term=[];ct=0;poly=0
   for t in range(38):
      q=[off[v]+t*dims[v]+c for v,c in enumerate((i,j,k))]
      if any(o not in E and base[o]==0 for o in q):continue
      terms=[E[o] if o in E else b(2*base[o]) for o in q];term.append(terms);poly+=sum(o in E for o in q)>=2
   return len(term),poly,term
 while time.monotonic()-start<a.seconds and r<75:
    r+=1;s=z.check()
    if s!=z3.sat:
        outstat=str(s);break
    m=z.model();vals=[]
    for x in V:
        t=m.eval(x,model_completion=True).as_long();vals.append(t-(1<<width) if t>>(width-1) else t)
    X=2*base.copy()
    for i,R in H.items():X[i]+=sum(vals[j]*v for j,v in R)
    assert np.all((X&1)==0) and np.abs(X).max()<=4
    X//=2;C=[X[o:o+38*d].reshape((38,d)) for o,d in zip(off,dims)]
    score=int(np.count_nonzero(np.abs(X)>1));assert score<=a.target
    R=Y-ev(C);bad=np.flatnonzero(R.ravel());n=len(bad);best=min(best,n)
    print(dict(iteration=r,even=score,residual=n),flush=True)
    if not n:
        win=C;outstat='EXACT';break
    # Learn several full equations, biasing toward short nonlinear constraints.
    O=[];F0=R.ravel()
    for e in bad.tolist():
        if e in seen:continue
        cnt,poly,terms=pick(e);O.append((poly,cnt,-abs(int(F0[e])),e,terms))
    O.sort(key=lambda x:x[:4]);assert O
    W=[]
    for _,_,_,e,terms in O[:5]:
        s0=b(0)
        for x,y,w in terms:s0=s0+x*y*w
        z.add(s0==b(8*int(Y.ravel()[e])));seen.add(e);W.append(e)
    hist.append(dict(even=score,residual_nonzero=n,learned_Brent_rows=W))
 if win is not None:
    f=a.out.with_name(a.out.stem+'-EXACT.json');U=[np.concatenate((D[j][:len(K)],win[j]),axis=0).tolist() for j in range(3)]
    with f.open('x') as q:json.dump(dict(n=sh,m=313,**dict(zip(('u','v','w'),U))),q,separators=(',',':'));q.write('\n')
    win=dict(path=str(f),nonternary_count=sum(int(np.count_nonzero(np.abs(x)>1)) for x in win))
 with a.out.open('x') as q:json.dump(dict(source=str(a.left),tangent_data=str(a.tangents),target=a.target,directions=len(Q),lambda_grid_twice_max=a.lam,
     exact_win=win,status=outstat,iterations=r,closest_exact_residual=best,history=hist,
     scope='Only the explicitly bounded half-integer grid on a finite set of verified rational tangent vectors. Learned Brent equalities are exact at bounded coefficients. Unknown or UNSAT here is not a global impossibility.'),q,indent=2);q.write('\n')
 print(dict(status=outstat,best=best,exact=win),flush=True)
if __name__=='__main__':main()
