"""Exact local mod4 minimum number of even nonzero coefficients at the new 313 support."""
from fmm_a213_fixed_trade_bound2_cegar import *

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('scheme',type=Path);p.add_argument('hensel',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=30);a=p.parse_args()
 sh,T=data(a.native);Z=json.loads(a.hensel.read_bytes());K=Z['unchanged_native_slots'];J=Z['anchors'];A=json.loads(a.scheme.read_bytes());D=[np.array(A[k],dtype=np.int64) for k in ('u','v','w')];F=[v[len(K):] for v in D];Y=ev(matrices([T[i] for i in J]));N=Jacob(F);assert not np.any(Y-ev(F))
 P=[v&1 for v in F];M=expr_masks(N);base=flatmask([((v-p)//2)&1 for v,p in zip(F,P)]);even=flatmask([p^1 for p in P]);
 X=Counter();E=list(indices(even));E0={j:i for i,j in enumerate(E)};V=0;W=[0]*len(N.free)
 for i in E:
     X[M[i],bool(base>>i&1)]+=1
     if base>>i&1:V|=1<<E0[i]
     for j in indices(M[i]):W[j]|=1<<E0[i]
 basis_masks=[];R={};
 for i,q in enumerate(W):
     x=q;m=1<<i
     while x:
        h=x.bit_length()-1
        if h not in R:R[h]=(x,m);basis_masks.append([hex(q),hex(m)]);break
        a0,c=R[h];x^=a0;m^=c
 n=len(R)
 # Exact independent basis of the even-image with its originating free choices.
 rankbasis=[(int(u,16),int(v,16)) for u,v in basis_masks]
 C=Counter();LB=0;cost=[];z=z3.Solver();z.set(timeout=a.seconds*1000);F0=[z3.Bool('x'+str(i)) for i in range(len(N.free))]
 for q,t in X:
     if q==0:
        LB+=X[q,t]*t
        continue
     if q in C:continue
     a0,b0=X[q,False],X[q,True];LB+=min(a0,b0);C[q]=a0-b0
     if a0!=b0:
        g=xor([F0[j] for j in indices(q)]);cost.append((g if a0>b0 else z3.Not(g),abs(a0-b0)))
 print(dict(full_nullity=len(N.free),even_image_dim=n,fixed_objective=LB,distinct_nonconstant_masks=len(cost),current=V.bit_count()),flush=True)
 states=[];exact_min=None;w=0;R0=V.bit_count();out=None
 if n<=23:
    x=V;best=R0;w=0;m=0
    for a0 in range(1,1<<n):
        u=(a0&-a0).bit_length()-1;s,t=rankbasis[u];x^=s;m^=t;k=x.bit_count()
        if k<best:best=k;w=m
    exact_min=best;states.append(dict(method='complete Gray enumeration',all_patterns=1<<n,min=best))
 else:
    for t in range(LB,R0+1):
        z.push();z.add(z3.PbLe(cost,t-LB) if cost else z3.BoolVal(t>=LB));s=z.check()
        states.append(dict(bound=t,status=str(s)));z.pop() if s!=z3.sat else None
        if s==z3.unknown:break
        if s==z3.sat:
            mm=z.model();w=sum(1<<j for j,x in enumerate(F0) if z3.is_true(mm.eval(x,model_completion=True)));z.pop();exact_min=t;break
 if exact_min is not None:
    X0=base^sum(((x&w).bit_count()%2)<<j for j,x in enumerate(M));
    E=[p+(2*(1-2*p))*y for p,y in zip(P,shapes(X0,N))];assert sum(int(np.sum(w==2)) for w in E)==exact_min
    C0,certificate=rhs_and_particular(N,E,Y)
    if C0 is None:out=dict(mod8_possible_for_particular=False,certificate=certificate)
    else:
        R1=Y-ev(C0);e=int(np.count_nonzero(R1));f=a.out.with_name(a.out.stem+('-EXACT.json' if not e else '-MOD8.json'));V=[np.concatenate((D[j][:len(K)],C0[j]),axis=0).tolist() for j in range(3)]
        with f.open('x') as q:json.dump(dict(n=sh,m=313,modulus=None if not e else 8,**dict(zip(('u','v','w'),V))),q,separators=(',',':'));q.write('\n')
        out=dict(mod8_possible_for_particular=True,residual_nonzero=e,path=str(f))
 with a.out.open('x') as q:json.dump(dict(source=str(a.scheme),unchanged_native=len(K),even_image_dimension=n,current_even=R0,minimum_even_mod4=exact_min,
    objective_independent_constant=LB,objective_distinct_masks=len(cost),states=states,particular=out,
    scope='Exact minimization over all mod4 lifts of the fixed binary support for the 38 active products. Odd signs unrestricted. The 275 native products remain fixed in Z.'),q,indent=2);q.write('\n')
 print(dict(minimum=exact_min,states=states,particular=out),flush=True)
if __name__=='__main__':main()
