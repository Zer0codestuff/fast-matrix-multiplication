"""Stack exact rational cocircuit contractions; infer both factor subspaces without tangent assumptions."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
import random,numpy as np,argparse,json,time
from flint import nmod_mat,fmpq_mat
from fmm_a281_fixed_axis_exact_subspace_tomography import nmod,pivots,modv,intersect


def main():
 p=argparse.ArgumentParser();p.add_argument('single',type=Path);p.add_argument('out',type=Path);p.add_argument('--samples',type=int,default=800);p.add_argument('--trials',type=int,default=120000);p.add_argument('--conds',type=int,default=3);p.add_argument('--seconds',type=int,default=35);a=p.parse_args();Z=json.loads(a.single.read_bytes());T=json.loads(Path(Z['source']).read_bytes());ax='uvw'.index(Z['fixed_axis']);sides=[(ax+1)%3,(ax+2)%3];A=[np.array(T[k][275:],dtype=np.int64) for k in 'uvw'];R=len(A[0]);P=65521;K=pivots(A[ax],P);W=A[ax][:,K];k=len(K);rng=random.Random(310313);G={};start=time.monotonic();
 B=[{} for _ in range(2)];B0=[{} for _ in range(2)]
 for b,v in zip(B,Z['factor_subspace_bounds']):
    for r in v['slots']:
       if r['basis'] is not None:b[r['slot']-275]=[[F(t) for t in s] for s in r['basis']]
 for C,b0 in zip(B,B0):
    for r,v in C.items():
       try:b0[r]=[[modv(x,P) for x in w] for w in v]
       except ValueError:b0[r]=[[0]*len(v[0]) for _ in v]
 Q0=[1<<r for r in range(R)];dim=[len(pivots(A[q],P)) for q in sides];K0=[pivots(A[q],P) for q in sides];A0=[A[q][:,K0[i]] for i,q in enumerate(sides)];
 for ii in range(a.samples):
    pi=list(range(R));rng.shuffle(pi);C=nmod(W[pi,:].T,P);C,r=C.rref();assert r==k;piv=[next(j for j in range(R) if C[i,j]) for i in range(k)];idx=[pi[t] for t in piv];
    for s in range(k):
       v=[0]*R
       for l,q in enumerate(pi):v[q]=int(C[s,l])
       supp=sum(Q0[r] for r,w in enumerate(v) if w)
       if supp.bit_count()>max(dim):continue
       x=pow(next(t for t in v if t),-1,P);u=tuple(t*x%P for t in v)
       if u not in G:G[u]=(supp,idx,s,x)
 F0=sorted([(j,v) for v,j in G.items()],key=lambda q:q[0][0].bit_count());S0=[q[0][0] for q in F0];U0=np.array([v for j,v in F0],dtype=np.int64);J0={};
 print(dict(axis=Z['fixed_axis'],covectors=len(F0),elapsed=time.monotonic()-start),flush=True)
 def lift(u):
    if u in J0:return J0[u]
    (support,J,s,x),v=F0[u];P0=fmpq_mat(W[J,:].tolist()).inv();lam=[F(str(P0[j,s]))*x for j in range(k)];Y=[sum(z*t for z,t in zip(w,lam)) for w in W.tolist()];
    if sum(Q0[r] for r,w in enumerate(Y) if w)!=support:J0[u]=None;return None
    assert all(modv(y,P)==t for y,t in zip(Y,v));
    J0[u]=dict(basis_slots=J,covector_row=s,ambient_coordinates=K,covector=list(map(str,lam)));return J0[u]
 old=[[v for v in range(R) if len(B[C].get(v,[]))>1 or v not in B[C]] for C in range(2)];stats=Counter();H=[];targets=[]
 for v in range(R):targets.append([u for u,b in enumerate(S0) if b>>v&1])
 for trial in range(a.trials):
    if time.monotonic()-start>a.seconds:break
    missing=[(C,v) for C in range(2) for v in range(R) if v not in B[C]];opts=missing if missing else [(C,v) for C in range(2) for v in range(R) if len(B[C][v])>1]
    if not opts:break
    C,v=opts[trial%len(opts)];
    if not targets[v]:continue
    z=rng.choice(targets[v]);J=[z]+([rng.randrange(len(S0))] if trial%3 or a.conds<3 else [rng.randrange(len(S0)),rng.randrange(len(S0))]);u=0
    for s in J:u|=S0[s]
    h=u.bit_count()
    if h>dim[C]:continue
    if not missing and h<=0:continue
    X=[s for s in range(R) if u>>s&1];
    if len(set(J))!=len(J):continue
    stats['sampled_short_union']+=1
    if nmod(A0[C][X],P).rank()!=h:continue
    canon=A0[1-C][X];Aq=np.hstack([U0[q,X,None]*canon for q in J])%P
    if nmod(Aq,P).rank()!=h:continue
    stats['modular_stack_tight']+=1
    W0=[lift(s) for s in J];
    if any(w is None for w in W0):continue
    G0=A[sides[C]][X].tolist();Y=[]
    for r in X:
       if r in B[C] and len(B[C][r])<=1:continue
       if (r in B[C] and nmod(B0[C][r]+G0,P).rank()==h):continue
       E=intersect(B[C].get(r),G0,r);
       if r in B[C] and len(B[C][r])==len(E):continue
       Y.append([r,len(B[C][r]) if r in B[C] else len(G0[0]),len(E)]);B[C][r]=E
       try:B0[C][r]=[[modv(x,P) for x in w] for w in E]
       except ValueError:B0[C][r]=[[0]*len(E[0]) for _ in E]
    if Y:
       H.append(dict(covectors=W0,support=X,updated=dict(mode='uvw'[sides[C]],reductions=Y)));new=sum(v not in k for k in B for v in range(R));stats['applied']+=1
       if new<=3 or len(H)%5==0:print(dict(axis=Z['fixed_axis'],t=trial,new_bounds=len(H),uncovered=new,elapsed=time.monotonic()-start),flush=True)
    if trial>=5000 and not missing and len(H)>=25:break
 Z['stacked_witnesses']=H;Z['stacked_stats']=stats;Z['stacked_source']=str(a.single);Z['stacked_scope']='Tight rational stacks imply the indicated one-sided factor spans. Their enumeration is a source of necessary linear subspace constraints; no assertion of completeness beyond those bounds.'
 # Flatten coverage regardless of sides only when both sides have a tight contraction for every slot.
 for C,v in enumerate(Z['factor_subspace_bounds']):
    for t in v['slots']:
       r=t['slot']-275
       if r in B[C]:t.update(dimension=len(B[C][r]),basis=[[str(x) for x in w] for w in B[C][r]])
    v['histogram']=dict(Counter(t['dimension'] for t in v['slots']))
 Z['all_slots_both_sides_covered']=all(len(k)==R for k in B)
 print(dict(axis=Z['fixed_axis'],recorded=len(H),covered=list(map(len,B)),stats=stats,elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(Z,q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
