"""Exact bounded-ternary rank-one CEGIS on whole nonlinear fixed-factor dyad fiber, not a tangent slice."""
from pathlib import Path
from itertools import product
import argparse,json,math,time,z3
from fractions import Fraction as F
from fmm_a285_fixed_axis_nonlinear_pair_merger_screen import raw_dyad,diff


def named(w):
 c=tuple(sorted(w.items()));
 if not c:return (),1
 if c[0][1]<0:return tuple((i,-x) for i,x in c),-1
 return c,1

def get_value(w,model,M):
 if not w:return 0
 if len(w)==1 and 0 in w:return int(w[0])
 n,s=named(w);return s*model[M[n]].as_long()

def main():
 p=argparse.ArgumentParser();p.add_argument('screen',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=65);a=p.parse_args();Z0=json.loads(a.screen.read_bytes());T=json.loads(Path(Z0['source']).read_bytes());Z=json.loads(Path(Z0['dyad_fiber']).read_bytes());M=raw_dyad(Z,T);R=T['m'];D=Z['affine_linear_nullity'];ax=Z['variable_axes'];dims=[len(T[k][0]) for k in ax];V=T[Z['fixed_axis']];S=z3.Solver();X=z3.Reals(' '.join(f'p{i}' for i in range(D)));P={};Q=[];t0=time.monotonic()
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
 for G in M[275:]:
    S.add(z3.Or([get(e)!=0 for e in G.values()]))
 ranks=[]
 for m in Z0['mergers']:
    r,s=m['slots'];sign=m['sign'];A,B=M[r],M[s];e=z3.And([get(A.get(k,{}))+sign*get(B.get(k,{}))==0 for k in sorted(A.keys()|B.keys())]);
    ranks.append(e);Q.append(m)
 S.add(z3.Or(ranks));H=[];status=None;rank312=None;chosen=set()
 for it in range(a.limit):
    ttl=a.seconds-(time.monotonic()-t0)
    if ttl<=0:break
    S.set(timeout=max(5,int(min(15,ttl)*1000)));r0=S.check();status=str(r0)
    if status!='sat':break
    W=S.model();Dy=[{k:get_value(v,W,P) for k,v in m.items() if get_value(v,W,P)} for m in M];bad=[]
    for r,A in enumerate(Dy[275:],275):
       if not A:raise ValueError('zero slot contradicts rank-tight confinement, but may be a non-rank-one relaxation candidate')
       z=min(A);i,j=divmod(z,dims[1]);
       for u,v in product(range(dims[0]),range(dims[1])):
          a0=A.get(u*dims[1]+v,0);b=A.get(i*dims[1]+v,0);c=A.get(u*dims[1]+j,0)
          if a0*A[z]==b*c:continue
          q=(r,z,u*dims[1]+v,i*dims[1]+v,u*dims[1]+j)
          if q not in chosen:bad.append(q)
    if not bad:
       cs=next(i for i,e in enumerate(ranks) if z3.is_true(W.eval(e)));m=Q[cs];r,s=m['slots'];sign=m['sign'];U={k:[list(v) for v in T[k]] for k in 'uvw'}
       for j,B in enumerate(Dy[275:],275):
          z=min(B);u,v=divmod(z,dims[1]);U[ax[0]][j]=[B.get(i*dims[1]+v,0) for i in range(dims[0])];U[ax[1]][j]=[B.get(u*dims[1]+i,0)*B[z] for i in range(dims[1])]
          assert all(B.get(i*dims[1]+j0,0)==x*y for i,x in enumerate(U[ax[0]][j]) for j0,y in enumerate(U[ax[1]][j]))
       assert all(Dy[r].get(k,0)==-sign*Dy[s].get(k,0) for k in Dy[r].keys()|Dy[s].keys());k=Z['fixed_axis'];U[k][r]=[x-sign*y for x,y in zip(U[k][r],U[k][s])]
       for k in 'uvw':U[k].pop(s)
       p=a.out.with_name(a.out.stem+'-RANK312-candidate.json');
       with p.open('x') as q:json.dump(dict(n=T['n'],m=R-1,**U),q,separators=(',',':'));q.write('\n')
       rank312=dict(scheme=str(p),merged=m,all_ternary=all(abs(t)<=1 for v in U.values() for w in v for t in w));break
    bad=bad[:12];H.append([list(q) for q in bad]);
    for q in bad:
       r,a0,b,c,d=q;chosen.add(q);E=M[r];S.add(mul(get(E.get(a0,{})),get(E.get(b,{})))==mul(get(E.get(c,{})),get(E.get(d,{}))))
    print(dict(iteration=it,learned=len(chosen),elapsed=time.monotonic()-t0),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],screen=str(a.screen),fixed_axis=Z['fixed_axis'],ternary_aliases=len(P),mergers=len(Q),status=status,learned_rank_minors=H,rank312=rank312,scope='Exhaustive search for all ternary dyad pair mergers of this orientation only in the full nonlinear assigned-factor local fiber. UNSAT after adding a subset of necessary rank-one minors is sufficient. No architectural assertion about rank312 beyond this specific route.'),q,indent=2);q.write('\n')
 print(dict(status=status,learned=len(chosen),rank312=rank312,elapsed=time.monotonic()-t0),flush=True)
if __name__=='__main__':main()
