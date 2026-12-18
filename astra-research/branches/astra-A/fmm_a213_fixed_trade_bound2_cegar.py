"""Optimize the 313 integral scheme to [-2,2] via exact mod8 obstruction learning."""
from fmm_a211_native313_small_coefficient_tests import *
import z3
import time

def xor(vals):
 if not vals:return z3.BoolVal(False)
 if len(vals)==1:return vals[0]
 k=len(vals)//2;return z3.Xor(xor(vals[:k]),xor(vals[k:]))

def expr_masks(J):
 M=[0]*(J.n*sum(J.D))
 for i,h in enumerate(J.free):M[h]=1<<i
 for h in J.order:
    w,t=J.G[h];s=0
    for k in indices(w^(1<<h)):s^=M[k]
    M[h]=s
 return M

def shapes(X,N):
 return [np.array([(X>>j)&1 for j in range(o,o+N.n*d)],dtype=np.int64).reshape(N.n,d) for o,d in zip(N.off,N.D)]

def rhs_and_particular(N,E,Y):
 R=Y-ev(E);assert np.all((R&3)==0);rhs=((R>>2)&1).ravel();allow=flatmask([w==2 for w in E]);
 # Include zero rows only when the target bit is one; keep raw equation indexing for certificates.
 G={};I=[];last=set(int(e) for e in np.flatnonzero(rhs));
 for e,w in N.R.items():
    z=w&allow;d=int(rhs[e]);last.discard(e)
    if not z and not d:continue
    v,q=N._reduce_in(z,G)
    if v:
        h=(v&-v).bit_length()-1;G[h]=(v,q|(1<<len(I)));I.append(e)
    else:
        t=[I[j] for j in indices(q)];
        if (sum(int(rhs[i]) for i in t)^d)&1:
            t.append(e);w=0
            for i in t:w^=N.R.get(i,0)&allow
            assert not w
            return None,sorted(t)
 if last:return None,[min(last)]
 x=0;p=int.from_bytes(np.packbits(rhs[np.array(I,dtype=np.intp)].astype(np.uint8),bitorder='little').tobytes(),'little')
 for k,(v,t) in sorted(G.items(),reverse=True):x|=(((v&x).bit_count()^(t&p).bit_count())&1)<<k
 C=E.copy()
 for k in range(3):
    X=C[k].copy().ravel();m=(x>>N.off[k])&((1<<X.size)-1)
    for i in indices(m):assert X[i]==2;X[i]=-2
    C[k]=X.reshape(E[k].shape)
 assert all(np.abs(w).max()<=2 for w in C) and not np.any((Y-ev(C))&7)
 return C,None

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('scheme',type=Path);p.add_argument('hensel',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=55);p.add_argument('--rounds',type=int,default=140);a=p.parse_args();start=time.monotonic()
 sh,T=data(a.native);Z=json.loads(a.hensel.read_bytes());K=Z['unchanged_native_slots'];J=Z['anchors'];A=json.loads(a.scheme.read_bytes());D=[np.array(A[k],dtype=np.int64) for k in ('u','v','w')];F=[v[len(K):] for v in D];Y=ev(matrices([T[i] for i in J]));N=Jacob(F);assert not np.any(Y-ev(F))
 P=[v&1 for v in F];Yf=Y.ravel();M=expr_masks(N);base=flatmask([((v-p)//2)&1 for v,p in zip(F,P)]);even=flatmask([p^1 for p in P]);xs=[z3.Bool(f'j{i}') for i in range(len(N.free))];
 z=z3.Solver();z.set(timeout=1500);ce=[];ex={};masks={};out=None;best=None;rounds=0
 def e(i):
    if i not in ex:
        v=xor([xs[j] for j in indices(M[i])]);ex[i]=z3.Not(v) if base>>i&1 else v
    return ex[i]
 def bv(i):return z3.BitVecVal(i%8,3)
 def cut(E):
    mask=0;k0=0;L=Counter();N0=Counter()
    for t in E:
       mask^=N.R.get(t,0)&even;k0+=int(Yf[t]);u,b0=divmod(t,N.D[1]*N.D[2]);v,w=divmod(b0,N.D[2]);C=(u,v,w)
       for i in range(N.n):
           J=[N.off[k]+N.D[k]*i+C[k] for k in range(3)];A=[int(P[k][i,C[k]]) for k in range(3)]
           k0-=A[0]*A[1]*A[2]
           for j in range(3):
              k,l=(j+1)%3,(j+2)%3
              if A[k]*A[l]:L[J[j]]+=2 if A[j] else -2
              if A[j]:N0[tuple(sorted((J[k],J[l])))]+=4
    U=bv(k0)
    for i,v in L.items():
        if v%8:U=U+z3.If(e(i),bv(v),bv(0))
    for (i,j),v in N0.items():
        if v%8:U=U+z3.If(z3.And(e(i),e(j)),bv(v),bv(0))
    return z3.Or([e(i) for i in indices(mask)]+[U==bv(0)]),mask
 cap=0;done=False;st='unspecified'
 while not done and rounds<a.rounds and time.monotonic()-start<a.seconds:
    z.push();z.add(z3.PbLe([(v,1) for v in xs],cap));s=z.check()
    if s!=z3.sat:
        z.pop()
        if s==z3.unknown:st='solver timeout';break
        if cap>=len(xs):st='unsat';break
        cap=min(len(xs),cap+1);continue
    m=z.model();w=sum(1<<j for j,x in enumerate(xs) if z3.is_true(m.eval(x,model_completion=True)));z.pop();
    X=base^sum(((c&w).bit_count()%2)<<j for j,c in enumerate(M));
    E=[p+(2*(1-2*p))*y for p,y in zip(P,shapes(X,N))];V,cert=rhs_and_particular(N,E,Y);rounds+=1
    if V is not None:
        R=Y-ev(V);q0=int(np.count_nonzero(R));print('mod8 bounded candidate',rounds,'kernel changes',w.bit_count(),'nonzero exact',q0,flush=True)
        if best is None or q0<best[0]:best=(q0,V,w)
        if q0==0:st='exact';done=True;break
        # First candidate as seed still useful; vary mod4 class to seek an exact bounded representative.
        z.add(z3.Or([z3.Not(v) if w>>i&1 else v for i,v in enumerate(xs)]));continue
    expr,mask=cut(cert);z.add(expr);ce.append(dict(brent_rows=cert,potential_even_lifts=list(indices(mask)),free_changes=w.bit_count()))
    if rounds%10==0:print('learned',rounds,'radius',cap,'last cut rows',len(cert),'even positions',mask.bit_count(),flush=True)
 if best is not None:
    q,V,w=best;name=a.out.with_name(a.out.stem+('-EXACT.json' if not q else '-MOD8.json'))
    with name.open('x') as x:json.dump(dict(n=sh,m=313,modulus=None if not q else 8,**{k:np.concatenate((D[j][:len(K)],V[j]),axis=0).tolist() for j,k in enumerate(('u','v','w'))}),x,separators=(',',':'));x.write('\n')
    out=dict(path=str(name),nonzero_exact_residual=q,free_changes=w.bit_count(),exact=not q)
 with a.out.open('x') as q:json.dump(dict(source=str(a.scheme),native_unchanged=len(K),affine_free_dimension=len(N.free),rounds=rounds,free_change_bound=cap,status=st,
     mod8_cuts=ce,result=out,scope='Only fixed binary supports on 38 active products; 275 products exactly frozen. Successful exact candidate is verified directly; incomplete search is not an impossibility.'),q,indent=2);q.write('\n')
 print(dict(rounds=rounds,radius=cap,status=st,result=out),flush=True)
if __name__=='__main__':main()
