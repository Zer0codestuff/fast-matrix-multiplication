"""Exact polynomial factors and finite decomposition of the fixed-U affine tangent chart."""
from pathlib import Path
from itertools import product,combinations
import json, argparse, time, collections, sympy as s, numpy as np
from flint import fmpq_mat


def nz(A):return [z for z in A if z]
def normal(t,V):
 return s.Poly(s.expand(t),*V,domain=s.QQ).monic().as_expr() if V else s.expand(t)

def decom(E,V,start,cut):
 todo=[(tuple(V),tuple(E),{},[])];R=[];N=0;seen=set();count=collections.Counter();
 while todo:
    V,E,D,H=todo.pop();N+=1
    E=tuple(sorted({normal(f,V) for f in nz([s.expand(u) for u in E])},key=str))
    z=(tuple(str(w) for w in V),tuple(str(w) for w in E),tuple(sorted((str(x),str(y)) for x,y in D.items())))
    if z in seen:continue
    seen.add(z)
    if any((e.is_Rational and e) for e in E):count['contradictions']+=1;continue
    if not E:
       R.append(dict(free=V,substitutions=D,branch_trace=H,residual=[]));count['linear']+=1;continue
    if time.monotonic()-start>cut:
       R.append(dict(free=V,substitutions=D,branch_trace=H,residual=E,reason='time'));count['timeout']+=1;continue
    def linear_options(B):
       J=[]
       for u in B:
          F=tuple(t for t,x in s.factor_list(u)[1]);
          if F and all(s.Poly(f,*V).total_degree()==1 for f in F):J.append((u,F))
       return J
    H0=linear_options(E)
    if not H0 and len(V)<=12:
       Gro=s.groebner(E,*V,order='grevlex',domain=s.QQ);J=tuple(Gro.exprs);count['groebner']+=1
       if J==(s.Integer(1),):count['contradictions']+=1;continue
       H0=linear_options(J)
    if not H0:
       R.append(dict(free=V,substitutions=D,branch_trace=H,residual=E,reason='nonlinear'));count['nonlinear']+=1;continue
    p,F=min(H0,key=lambda q:(len(q[1]),min(len(v.free_symbols) for v in q[1]),s.count_ops(q[0])))
    for f in F:
       x=max(f.free_symbols,key=lambda v:sum(v in q.free_symbols for q in E));y=s.solve(f,x)[0];q={x:y};U=tuple(v for v in V if v!=x);D0={i:s.expand(v.subs(q)) for i,v in D.items()};D0[x]=y
       todo.append((U,tuple(s.expand(v.subs(q)) for v in E),D0,H+[[str(p),str(f),str(x),str(y)]]))
 return R,count,N

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());K=next(c for c in Z['cases'] if c['axis_order']=='vwu');d=K['projective_tangent_dim'];assert d==22;R=T['m'];L=R-275
 A=[np.array(T[k][275:],dtype=np.int64) for k in K['axis_order']];D=np.zeros((d,L*(A[0].shape[1]+A[1].shape[1])),dtype=np.int64)
 for i,h in enumerate(K['gauge_fixed_integer_basis']):
    for j,x in h:D[i,j]=x
 d0=[q.shape[1] for q in A];B0=D[:,:L*d0[0]].reshape(d,L,d0[0]);B1=D[:,L*d0[0]:].reshape(d,L,d0[1]);
 assert int(np.max(abs(B0)))*int(np.max(abs(B1)))*L*2 < 2**63
 J=K['quadratic_terms'];M=[]
 for i,j in J:
    q=np.einsum('ri,rj,rk->ijk',B0[i],B1[j],A[2],optimize=True)
    if i!=j:q+=np.einsum('ri,rj,rk->ijk',B0[j],B1[i],A[2],optimize=True)
    M.append(q.ravel())
 Q=np.array(M,dtype=np.int64).T;Q=Q[np.any(Q!=0,axis=1)];P0,r=fmpq_mat(Q.tolist()).rref();V=s.symbols('p0:22');V0=[V[i]*V[j] for i,j in J];E=[sum(s.Rational(str(P0[i,j]))*v for j,v in enumerate(V0) if P0[i,j]) for i in range(r)]
 G=[{v} for v in V]
 for u in E:
    L=u.free_symbols;G=[g for g in G if not (g&L)]+[set().union(*(g for g in G if g&L))]
 result=[];start=time.monotonic()
 for C in sorted(G,key=lambda v:(len(v),min(map(str,v)))):
    F=[v for v in E if v.free_symbols<=C];D,c,n=decom(F,sorted(C,key=str),start,a.seconds)
    # Remove subspaces contained in other linear subspaces, preserving cover.
    B=[]
    for x in D:
       if x['residual']:B.append(x);continue
       I={k:v for k,v in x['substitutions'].items()};other=[y for y in D if not y['residual'] and len(x['free'])<len(y['free'])];
       if any(all(not s.expand((a-b).subs(I,simultaneous=True)) for a,b in y['substitutions'].items()) for y in other):continue
       B.append(x)
    Y=[dict(free=list(map(str,x['free'])),substitutions={str(i):str(v) for i,v in x['substitutions'].items()},branch_trace=x['branch_trace'],residual=list(map(str,x['residual'])),reason=x.get('reason')) for x in B]
    result.append(dict(vars=sorted(map(str,C)),equations=list(map(str,F)),counts=c,nodes=n,branches=Y));print(dict(component=len(C),counts=c,nodes=n,kept=len(Y),dim_count=dict(collections.Counter(len(x['free']) for x in Y)),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],quadratic_source=str(a.source),quadratic_rank_exact=r,quadratic_support_rows=len(Q),components=result,completely_linear=all(not x['residual'] for y in result for x in y['branches']),scope='Exact product decomposition over Q of the gauge-fixed, fixed-U affine tangent slice. All linear-factor branches cover the indicated locus, and any unresolved residual is retained explicitly.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
