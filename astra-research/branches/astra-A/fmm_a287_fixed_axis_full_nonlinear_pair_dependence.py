"""Search full nonlinear ternary assigned-factor fiber for any UW pair rank-drop, using finite-field necessary certificates."""
from pathlib import Path
from itertools import product
import argparse,json,math,time,z3
from fractions import Fraction as F
from fmm_a286_fixed_axis_nonlinear_ternary_merger_CEGIS import named,get_value
from fmm_a285_fixed_axis_nonlinear_pair_merger_screen import raw_dyad,diff
from fmm_a06_quotient_flip import Elim


def xor(xs):
 return z3.BoolVal(False) if not xs else xs[0] if len(xs)==1 else z3.Xor(xs[0],xor(xs[1:]))

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('learned',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=65);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());M=raw_dyad(Z,T);R=T['m'];D=Z['affine_linear_nullity'];ax=Z['variable_axes'];dims=[len(T[k][0]) for k in ax];V=T[Z['fixed_axis']];S=z3.Solver();X=z3.Reals(' '.join(f'p{i}' for i in range(D)));P={};t0=time.monotonic()
 def get(w):
    if not w:return z3.IntVal(0)
    if len(w)==1 and 0 in w:
       assert abs(w[0])<=1 and w[0].denominator==1
       return z3.IntVal(int(w[0]))
    v,s=named(w)
    if v not in P:
       g=z3.Int('e'+str(len(P)));P[v]=g;S.add(g>=-1,g<=1)
       S.add(g==sum(z3.RealVal(str(q))*(X[i-1] if i else 1) for i,q in v))
    return s*P[v]
 def mul(a,b):
    return z3.If(z3.Or(a==0,b==0),0,z3.If(a==b,1,-1))
 W0=json.loads(Path(Z['tomography']).read_bytes());assert {i for w in W0['witnesses'] for i in w['support']}==set(range(R-275))
 for G in M[275:]:S.add(z3.Or([get(e)!=0 for e in G.values()]))
 def add_prime(p):
    A0=[{k:int(v[0])%p for k,v in m.items() if int(v[0])%p} for m in M[:275]];E=Elim(A0,p);F0={}
    for i in sorted(set().union(*(set(G) for G in M[275:]))):
       v,_=E.reduce({i:1});F0[i]=v
    C0={};dim=R-275
    if p==2:
       q=[z3.Bool('c2_'+str(u)) for u in range(dim)];S.add(z3.Or(q))
       for i,G in enumerate(M[275:]):
          for j,w in G.items():
             z=(get(w)!=0)
             for h,c in F0[j].items():
                assert c==1;C0.setdefault(h,{}).setdefault(i,[]).append(z)
       for h,v in C0.items():S.add(z3.Not(xor([z3.And(q[i],xor(t)) for i,t in sorted(v.items())])))
    else:
       q=[z3.Int('c'+str(p)+'_'+str(u)) for u in range(dim)];S.add([z3.And(v>=0,v<p) for v in q]);S.add(z3.Or([v!=0 for v in q]));
       for i,G in enumerate(M[275:]):
          for j,w in G.items():
             z=get(w)
             for h,c in F0[j].items():C0.setdefault(h,{}).setdefault(i,[]).append(z*c)
       for h,v in C0.items():S.add(sum(sum(z3.If(q[i]==c,c*sum(w),0) for c in range(1,p)) for i,w in sorted(v.items()))%p==0)
    print(dict(prime=p,necessary_quotient_rows=len(C0),elapsed=time.monotonic()-t0),flush=True)
 add_prime(2)
 H=[];status=None;rank312=None;chosen=set();B0=json.loads(a.learned.read_bytes());assert B0['fixed_axis']==Z['fixed_axis']
 def emit(q):
    q=tuple(q);r,a0,b,c,d=q;chosen.add(q);E=M[r];S.add(mul(get(E.get(a0,{})),get(E.get(b,{})))==mul(get(E.get(c,{})),get(E.get(d,{}))))
 for u in B0['learned_rank_minors']:
    for q in u:emit(q)
 S0=Elim([{k:v[0] for k,v in m.items()} for m in M[:275]]);parity_witnesses=[];strong_prime=False
 for it in range(a.limit):
    ttl=a.seconds-(time.monotonic()-t0)
    if ttl<=0:break
    S.set(timeout=max(5,int(min(18,ttl)*1000)));r0=S.check();status=str(r0)
    if status!='sat':break
    W=S.model();Dy=[{k:get_value(v,W,P) for k,v in m.items() if get_value(v,W,P)} for m in M];bad=[]
    for r,A in enumerate(Dy[275:],275):
       assert A;z=min(A);i,j=divmod(z,dims[1]);
       for u,v in product(range(dims[0]),range(dims[1])):
          a0=A.get(u*dims[1]+v,0);b=A.get(i*dims[1]+v,0);c=A.get(u*dims[1]+j,0)
          if a0*A[z]==b*c:continue
          q=(r,z,u*dims[1]+v,i*dims[1]+v,u*dims[1]+j)
          if q not in chosen:bad.append(q)
    if not bad:
       U={k:[list(v) for v in T[k]] for k in 'uvw'}
       for j,B in enumerate(Dy[275:],275):
          z=min(B);u,v=divmod(z,dims[1]);U[ax[0]][j]=[B.get(i*dims[1]+v,0) for i in range(dims[0])];U[ax[1]][j]=[B.get(u*dims[1]+i,0)*B[z] for i in range(dims[1])]
          assert all(B.get(i*dims[1]+j0,0)==x*y for i,x in enumerate(U[ax[0]][j]) for j0,y in enumerate(U[ax[1]][j]))
       K=Elim([]);K.hist=dict(S0.hist);eq=None
       for r,B in enumerate(Dy[275:],275):
          z,c=K.reduce({i:F(v) for i,v in B.items()},{r:F(1)},trace=True)
          if not z:eq=c;break
          h=min(z);g=F(1,z[h]);K.hist[h]=({k:w*g for k,w in z.items()},{k:w*g for k,w in c.items()})
       if eq is not None:
          k=Z['fixed_axis'];r=next(s for s in eq if eq[s]);
          for s,v in eq.items():
             if s!=r:U[k][s]=[F(x)-v/eq[r]*F(y) for x,y in zip(U[k][s],U[k][r])]
          for k in 'uvw':U[k].pop(r)
          U={k:[[int(x) if F(x).denominator==1 else str(x) for x in q] for q in v] for k,v in U.items()};p=a.out.with_name(a.out.stem+'-RANK312-candidate.json');
          with p.open('x') as q:json.dump(dict(n=T['n'],m=R-1,**U),q,separators=(',',':'));q.write('\n')
          rank312=dict(scheme=str(p),pivot=r,relation=[[i,str(v)] for i,v in sorted(eq.items())]);break
       if not parity_witnesses:
          p=a.out.with_name(a.out.stem+'-first-parity-singular-ternary313.json');
          with p.open('x') as q:json.dump(dict(n=T['n'],m=R,**U),q,separators=(',',':'));q.write('\n')
       parity_witnesses.append(dict(iteration=it,changed_slots=sum(A!=B for A,B in zip(Dy,[{k:0 for k in q} for q in M])),pair_rank_Q=R));S.add(z3.Or([x!=W[x] for x in P.values()]));
       if not strong_prime:add_prime(3);strong_prime=True
       continue
    bad=bad[:12];H.append([list(q) for q in bad]);
    for q in bad:emit(q)
    print(dict(iteration=it,learned=len(chosen),elapsed=time.monotonic()-t0),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],fiber=str(a.source),fixed_axis=Z['fixed_axis'],ternary_aliases=len(P),status=status,learned_rank_minors=H,rank312=rank312,parity_only_witnesses=parity_witnesses,primes=[2,3] if strong_prime else [2],scope='Rank-drop in the pair projection opposite the assigned fixed axis, with 275 fixed anchors and a ternary decomposition. F_p conditions are necessary for exact Q pair dependence. Discarded ternary points have exactly checked Q full pair rank. No bound for other fibers.'),q,indent=2);q.write('\n')
 print(dict(status=status,learned=len(chosen),rank312=rank312,elapsed=time.monotonic()-t0),flush=True)
if __name__=='__main__':main()
