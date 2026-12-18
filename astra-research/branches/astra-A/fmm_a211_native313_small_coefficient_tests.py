"""Ternary sign-fragment and |coefficient|<=2 tests for the exact new rank313 scheme."""
from fmm_a209_local_hensel_2adic import *

def flatmask(T):
 return int.from_bytes(np.packbits(np.concatenate([t.ravel() for t in T]).astype(np.uint8),bitorder='little').tobytes(),'little')
def constrained(J,rhs,allowed):
 G={};I=[]
 for e,d in enumerate(rhs):
    z=J.R.get(e,0)&allowed
    v,q=J._reduce_in(z,G)
    if v:
        h=(v&-v).bit_length()-1;G[h]=(v,q|(1<<len(I)));I.append(e)
    else:
        t=[I[j] for j in indices(q)];
        if (sum(int(rhs[i]) for i in t)^int(d))&1:
            t.append(e);w=0
            for i in t:w^=J.R.get(i,0)&allowed
            assert not w
            return None,dict(rank=len(G),obstructive_Brent_equations=sorted(t),rhs_parity=1)
 x=0;p=int.from_bytes(np.packbits(rhs[np.array(I,dtype=np.intp)].astype(np.uint8),bitorder='little').tobytes(),'little')
 for k,(v,t) in sorted(G.items(),reverse=True):x|=(((v&x).bit_count()^(t&p).bit_count())&1)<<k
 assert all((J.R.get(e,0)&x).bit_count()%2==int(u) for e,u in enumerate(rhs))
 return x,dict(rank=len(G),free_dimension=allowed.bit_count()-len(G))

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('scheme',type=Path);p.add_argument('hensel',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 sh,T=data(a.native);Z=json.loads(a.hensel.read_bytes());K=Z['unchanged_native_slots'];J=Z['anchors'];A=json.loads(a.scheme.read_bytes());D=[np.array(A[k],dtype=np.int64) for k in ('u','v','w')];F=[v[len(K):] for v in D];Y=ev(matrices([T[i] for i in J]));N=Jacob(F);assert not np.any(Y-ev(F))
 O=[]
 def save(label,V,mod):
    R=Y-ev(V);assert np.all((R&(mod-1))==0)
    f=a.out.with_name(a.out.stem+'-'+label+('-EXACT.json' if not np.any(R) else f'-MOD{mod}.json'))
    W=[np.concatenate((D[j][:len(K)],V[j]),axis=0).tolist() for j in range(3)]
    with f.open('x') as q:json.dump(dict(n=sh,m=313,modulus=None if not np.any(R) else mod,**dict(zip(('u','v','w'),W))),q,separators=(',',':'));q.write('\n')
    return dict(result=str(f),exact=not np.any(R),residual_nonzero=int(np.count_nonzero(R)),max_abs=max(int(np.abs(v).max()) for v in V))
 # Case 1: fix the successful mod4 class, but ask to replace all six odd |3| by the unique |1| choices mod8.
 must=flatmask([np.abs(w)==3 for w in F]);allow=flatmask([np.abs(w)==2 for w in F]);assert must.bit_count()==6
 rhs=np.zeros(Y.size,dtype=np.int8)
 for e,v in N.R.items():rhs[e]=(must&v).bit_count()%2
 x,B=constrained(N,rhs,allow);W=dict(goal='max-absolute-two, exact previous mod4 residue class',optional=allow.bit_count(),required=must.bit_count(),feasible=x is not None,**B)
 if x is not None:W.update(save('BOUND2',N.adjust(F,2,x^must),8))
 O.append(W);print(W,flush=True)
 # Case 2: every coefficient odd mod2 may flip sign; all even coefficients must vanish. Exact modulo four.
 T0=[np.where(v&1,np.sign(v),0) for v in F];allow=flatmask([v&1 for v in F]);R=Y-ev(T0);assert np.all((R&1)==0)
 rhs=((R>>1)&1).ravel();x,B=constrained(N,rhs,allow);W=dict(goal='ternary, exact previous mod2 support',sign_bits=allow.bit_count(),feasible=x is not None,**B)
 if x is not None:W.update(save('TERNARY',N.adjust(T0,1,x),4))
 O.append(W);print(W,flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.scheme),native_unchanged=len(K),results=O),q,indent=2);q.write('\n')
if __name__=='__main__':main()
