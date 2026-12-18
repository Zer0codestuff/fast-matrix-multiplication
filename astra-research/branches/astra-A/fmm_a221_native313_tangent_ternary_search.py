"""Find genuine new integral affine families while fixing the output factor of every product."""
from fmm_a213_fixed_trade_bound2_cegar import *
from flint import fmpz_mat,nmod_mat
from math import gcd
import signal

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('scheme',type=Path);p.add_argument('hensel',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=48);p.add_argument('--candidates',type=int,default=160);p.add_argument('--all-modes',action='store_true');a=p.parse_args();start=time.monotonic()
 sh,T=data(a.native);Z=json.loads(a.hensel.read_bytes());K=Z['unchanged_native_slots'];J=Z['anchors'];A=json.loads(a.scheme.read_bytes());D=[np.array(A[k],dtype=np.int64) for k in ('u','v','w')];F=[v[len(K):] for v in D];Y=ev(matrices([T[i] for i in J]));N=Jacob(F);assert not np.any(Y-ev(F))
 cap=N.n*sum(N.D) if a.all_modes else N.off[2];UV=(1<<cap)-1;G={};
 for w in N.R.values():
    z=w&UV
    while z:
        k=(z&-z).bit_length()-1
        if k not in G:G[k]=z;break
        z^=G[k]
 free=sorted(set(range(cap))-set(G));sent=[];S=set();L=flatmask([np.abs(v)>1 for v in F])&UV
 for h in free:
    x=1<<h
    for p,w in sorted(G.items(),reverse=True):x|=((x&w).bit_count()%2)<<p
    sent.append(x)
 for x in sent:
    if x&L:S.add(x)
 for i,u in enumerate(sent):
    for v in sent[:i]:
        x=u^v
        if x&L and x.bit_count()<=115 and (u&v or (u&L and v&L)):S.add(x)
 # Favor supports that actually move many large coordinates rather than pure gauge directions.
 S=sorted(S,key=lambda x:(x.bit_count()-3*(x&L).bit_count(),x.bit_count(),x))[:a.candidates]
 print(dict(fixed_output_tangent_rank=len(G),binary_nullity=len(free),candidate_homogeneous_supports=len(S)),flush=True)
 C={};H=Counter();lines=[];raw_tangents=[];registered=set();
 def col(h):
    if h in C:return C[h]
    k=2 if h>=N.off[2] else 1 if h>=N.off[1] else 0;r,j=divmod(h-N.off[k],N.D[k]);ds=N.D;A0=[[],[],[]]
    for t in (0,1,2):A0[t]=[(j,1)] if t==k else [(i,int(w)) for i,w in enumerate(F[t][r]) if w]
    Z={(i*ds[1]+j)*ds[2]+l:x*y*z for (i,x),(j,y),(l,z) in product(*A0)};C[h]=Z;return Z
 def score(T):return (max(int(np.abs(v).max()) for v in T),sum(int(np.count_nonzero(np.abs(v)>1)) for v in T),sum(int(np.count_nonzero(v)) for v in T))
 best=score(F);best0=best;win=None;comp=True
 for sNo,x in enumerate(S):
    if time.monotonic()-start>a.seconds:comp=False;break
    H['tested_support']+=1;V=list(indices(x));r=len(V)
    W=defaultdict(list)
    for i,k in enumerate(V):
        for h,w in col(k).items():W[h].append((i,w))
    P=sorted(set(tuple(z) if z[0][1]>0 else tuple((i,-v) for i,v in z) for z in W.values()))
    B=[]
    for z in P:
        v=[0]*r
        for i,k in z:v[i]=k
        B.append(v)
    if nmod_mat(B,65521).rank()==r:continue
    H['rational_tangent_supports']+=1
    M,n=fmpz_mat(B).nullspace();assert n and n<20
    E=[]
    for k in range(n):E.append([int(M[i,k]) for i in range(r)])
    for i,a0 in enumerate(list(E)):
        for b in E[:i]:
            if len(E)>35:break
            E += [[x+y for x,y in zip(a0,b)],[x-y for x,y in zip(a0,b)]]
    for v in E:
       g=gcd(*v)
       if not g:continue
       if next(w for w in v if w)<0:g=-g
       v=[w//g for w in v];key=tuple((h,z) for h,z in zip(V,v) if z)
       if key in registered:continue
       registered.add(key);H['exact_tangent_directions']+=1
       if max(map(abs,v))>8:continue
       assert all(sum(v[i]*k for i,k in Z)==0 for Z in P)
       U=[np.zeros_like(w) for w in F]
       for h,z in key:
           k=2 if h>=N.off[2] else 1 if h>=N.off[1] else 0;r,i=divmod(h-N.off[k],N.D[k]); U[k][r,i]=z
       changed=np.where(np.any(U[0],axis=1)|np.any(U[1],axis=1)|np.any(U[2],axis=1))[0]
       V0=[w[changed] for w in F];V1=[w[changed] for w in U]
       P2=sum(ev([V0[k] if k==j else V1[k] for k in range(3)]) for j in range(3));P3=ev(V1)
       affine=not np.any(P2) and not np.any(P3);raw_tangents.append(dict(direction=key,affine=affine,P2_nonzero=int(np.count_nonzero(P2)),P3_nonzero=int(np.count_nonzero(P3))))
       if affine:H['affine_lines']+=1
       else:H['nonlinear_tangent']+=1
       for t in (-2,-1,1,2):
           if not affine and np.any(P2+t*P3):continue
           T0=[w+t*z for w,z in zip(F,U)];s=score(T0)
           if s<best:
               best=s;win=T0;print('best',s,'step',t,'changed terms',len(changed),flush=True)
           if t in (-1,1) and s[0]<=3 and len(lines)<25:
               lines.append(dict(score=s,multiplier=t,local_direction=key))
 if win is not None:
    assert np.array_equal(ev(win),Y) and best==score(win)
    f=a.out.with_name(a.out.stem+'-EXACT.json');T0=[np.concatenate((D[j][:len(K)],win[j]),axis=0).tolist() for j in range(3)]
    with f.open('x') as q:json.dump(dict(n=sh,m=313,**dict(zip(('u','v','w'),T0))),q,separators=(',',':'));q.write('\n')
    win=dict(path=str(f),score=best)
 with a.out.open('x') as q:json.dump(dict(native_unchanged=len(K),fixed_output_tangent_rank=len(G),fixed_output_mod2_nullity=len(free),counts=H,initial_score=best0,
    best_score=best,bounded_limit_complete=comp,exact_win=win,sample_exact_lines=lines,raw_tangents=raw_tangents,all_modes=a.all_modes,
    scope='Exact rational support-bounded tangent directions promoted only when the full quadratic term vanishes. The sampled subfamily is not a classification of all deformations.'),q,indent=2);q.write('\n')
 print(dict(counts=H,best=best,complete=comp,scheme=win),flush=True)
if __name__=='__main__':main()
