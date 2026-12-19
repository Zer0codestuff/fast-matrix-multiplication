"""Construct genuinely nonlinear ternary 313 seeds with a new common factor in >=5 products."""
from pathlib import Path
from itertools import product
import argparse,json,time,z3
from fractions import Fraction as F
from fmm_a285_fixed_axis_nonlinear_pair_merger_screen import raw_dyad
from fmm_a286_fixed_axis_nonlinear_ternary_merger_CEGIS import named,get_value
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,basis_int
from collections import defaultdict, Counter

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('learned',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--count',type=int,default=10);p.add_argument('--minimum',type=int,default=4);p.add_argument('--outside-gauge',action='store_true');a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];D=Z['affine_linear_nullity'];T0=json.loads(Path(Z['tomography']).read_bytes());M=raw_dyad(Z,T);ax=Z['variable_axes'];dims=[len(T[k][0]) for k in ax];P={};S=z3.Solver();X=z3.Reals(' '.join(f'p{i}' for i in range(D)));start=time.monotonic()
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
 def mul(a,b):return z3.If(z3.Or(a==0,b==0),0,z3.If(a==b,1,-1))
 for G in M[275:]:S.add(z3.Or([get(e)!=0 for e in G.values()]))
 D0=[];big=[];linear=[];C0=[]
 for n,H in enumerate(T0['factor_subspace_bounds']):
    assert H['mode']==ax[n];Q=defaultdict(list);G=T[ax[n]];
    for i,w in enumerate(G[:275]):Q[bits(w)].append(i)
    for row in H['slots']:
       V=[0]
       for w in basis_int(row['basis']):
          q=bits(w);V.extend([r^q for r in V])
       for w in V[1:]:Q[w].append(row['slot'])
    for mask,slots in sorted(Q.items(),key=lambda z:-len(z[1])):
       if len(slots)<a.minimum:break
       i0=[i for i in range(dims[n]) if mask>>i&1];
       for signs in product((-1,1),repeat=len(i0)-1):
          pat={i0[0]:1}|dict(zip(i0[1:],signs));eq=[]
          for r in slots:
             if r<275:
                w=next(u for u in G[r] if u);eq.append(z3.BoolVal(all(pat.get(i,0)==w*u for i,u in enumerate(G[r]))));continue
             B=M[r];J=[]
             for z,w in B.items():
                k=list(divmod(z,dims[1]));i=k[n];f=pat.get(i,0);k[n]=i0[0];b0=k[0]*dims[1]+k[1];
                if i!=i0[0]:J.append(get(w)==f*get(B.get(b0,{})))
             # Absent rows where a nonzero proportional value is required also impose zero on its pivot.
             for j in range(dims[1-n]):
                t=[None,None];t[1-n]=j;t[n]=i0[0];piv=t[0]*dims[1]+t[1]
                if piv not in B:continue
                for i in i0[1:]:
                   t[n]=i;q=t[0]*dims[1]+t[1]
                   if q not in B:J.append(get(B[piv])==0)
             eq.append(z3.And(J))
          q=z3.Sum([z3.If(v,1,0) for v in eq]);D0.append(dict(axis=ax[n],value=[[i,s] for i,s in pat.items()],slots=slots,eq=eq,q=q));big.append(z3.And(q>=a.minimum,z3.Or([e for r,e in zip(slots,eq) if bits(G[r])!=mask])))
 S.add(z3.Or(big));chosen=set();cuts=[]
 if a.outside_gauge:
    assert ax[0]=='w';P0=[]
    for r in range(275,R):
       i=next(k for k,x in enumerate(T['w'][r]) if x)
       P0.append(z3.And([get(M[r].get(i*dims[1]+j,{}))==0 for j in range(dims[1])]))
    S.add(z3.Or(P0))
 def emit(q):
    q=tuple(q);r,a0,b,c,d=q;chosen.add(q);E=M[r];S.add(mul(get(E.get(a0,{})),get(E.get(b,{})))==mul(get(E.get(c,{})),get(E.get(d,{}))))
 Y0=json.loads(a.learned.read_bytes());
 for u in Y0['learned_rank_minors']:
    for q in u:emit(q)
 counts=Counter();answers=[];status=None
 for it in range(120):
    ttl=a.seconds-(time.monotonic()-start)
    if len(answers)>=a.count or ttl<=0:break
    S.set(timeout=int(min(15,ttl)*1000));t=S.check();status=str(t)
    if status!='sat':break
    W=S.model();Dy=[{k:get_value(v,W,P) for k,v in m.items() if get_value(v,W,P)} for m in M];bad=[]
    for r,A in enumerate(Dy[275:],275):
       assert A;z=min(A);i,j=divmod(z,dims[1]);
       for u,v in product(range(dims[0]),range(dims[1])):
          a0=A.get(u*dims[1]+v,0);b=A.get(i*dims[1]+v,0);c=A.get(u*dims[1]+j,0)
          if a0*A[z]==b*c:continue
          q=(r,z,u*dims[1]+v,i*dims[1]+v,u*dims[1]+j)
          if q not in chosen:bad.append(q)
    if bad:
       counts['cegis_iteration']+=1;bad=bad[:16];cuts.append(bad)
       for q in bad:emit(q)
       continue
    U={k:[list(v) for v in T[k]] for k in 'uvw'};z0=[]
    for j,B in enumerate(Dy[275:],275):
       z=min(B);u,v=divmod(z,dims[1]);U[ax[0]][j]=[B.get(i*dims[1]+v,0) for i in range(dims[0])];U[ax[1]][j]=[B.get(u*dims[1]+i,0)*B[z] for i in range(dims[1])]
       assert all(B.get(i*dims[1]+j0,0)==x*y for i,x in enumerate(U[ax[0]][j]) for j0,y in enumerate(U[ax[1]][j]))
       if not U['w'][j][next(k for k,x in enumerate(T['w'][j]) if x)]:z0.append(j)
    F0=a.out.with_name(a.out.stem+'-seed-'+str(len(answers)).zfill(2)+'.json');
    with F0.open('x') as q:json.dump(dict(n=T['n'],m=R,**U),q,separators=(',',':'));q.write('\n')
    G=[]
    for E in D0:
       if W.eval(E['q']).as_long()<a.minimum:continue
       g=dict(axis=E['axis'],value=E['value'],common_slots=[r for r,z in zip(E['slots'],E['eq']) if z3.is_true(W.eval(z))]);G.append(g)
    ans=dict(file=str(F0),groups=G,gauge_chart_excluded_slots=z0);answers.append(ans);print(dict(iter=it,**ans,elapsed=time.monotonic()-start),flush=True)
    S.add(z3.Or([x!=W[x] for x in P.values()]));
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],fiber=str(a.source),fixed_axis=Z['fixed_axis'],tested_patterns=len(big),counts=counts,answers=answers,status=status,learned_cuts=cuts,scope='Genuine ternary solutions in the whole nonlinear fixed-V fiber, selected for a new common projective factor class meeting the requested occupancy (all potential support masks from certified confinement). A zero in a selected source W pivot certifies a seed outside the earlier gauge-fixed affine chart, even allowing product-preserving slot rescaling.'),q,indent=2);q.write('\n')
 print(dict(status=status,patterns=len(big),answers=len(answers),nlearned=len(chosen),elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
