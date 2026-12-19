"""Exact classification of the fixed-V affine tangent slice on 38 slots and pair-rank flatness."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
import numpy as np
import json, argparse, math, time, sympy as sp
from fmm_a06_quotient_flip import Elim
from fmm_a270_same_factor_simultaneous_semisimple import F,tensor
from fmm_a03_targeted_flips import render
from flint import fmpq_mat


def rank1(t):
 return {(i,j,k):a*b*c for i,a in enumerate(t[0]) if a for j,b in enumerate(t[1]) if b for k,c in enumerate(t[2]) if c}

def flux(rows,n):
 D={}
 for row in rows:
    for i,x in row.items():D[i]=D.get(i,0)+x
 return {i:x for i,x in D.items() if x}

def P(a,b):return tensor([F(int(q)) for q in a],[F(int(q)) for q in b])

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());K=next(c for c in Z['cases'] if c['axis_order']=='wuv');d=K['projective_tangent_dim'];assert d==7;R=T['m'];L=R-275
 A=[np.array(T[k],dtype=np.int64) for k in 'uvw'];d0=[len(z[0]) for z in A];D=np.zeros((d,L*(d0[2]+d0[0])),dtype=np.int64)
 for i,h in enumerate(K['gauge_fixed_integer_basis']):
    for j,x in h:D[i,j]=x
 M=[];J=K['quadratic_terms'];B=[]
 for i,j in J:
    def EV(u,w):
       X=D[u,:L*d0[2]].reshape(L,d0[2]);Y=D[w,L*d0[2]:].reshape(L,d0[0]);return flux((rank1((b,c,a)) for a,b,c in zip(X.tolist(),Y.tolist(),A[1][275:].tolist())),L)
    Q=EV(i,j) if i==j else flux([EV(i,j),EV(j,i)],L);M.append(Q)
 for q in sorted(set().union(*(set(X) for X in M))):B.append([V.get(q,0) for V in M]);
 P0,r=fmpq_mat(B).rref();assert r==7
 H=[[([int(v) for v in J[j]],str(P0[i,j])) for j in range(len(J)) if P0[i,j]] for i in range(r)]
 want=[[[[1,3],'1']],[[[1,4],'1']],[[[2,5],'1']],[[[2,6],'1']],[[[4,4],'1'],[[6,6],'-1']],[[[4,6],'1'],[[6,6],'1']],[[[5,6],'1']]]
 assert json.loads(json.dumps(H))==want
 # Q ideal's zero set: a4 + a6=0, remaining restriction is the independent-set complex of these edges.
 edges={(1,3),(1,6),(2,5),(2,6),(5,6)};axes={0,1,2,3,5,6};sets=[frozenset(v) for c in range(len(axes)+1) for v in combinations(sorted(axes),c) if not any(set(w)<=set(v) for w in edges)];maximal=[sorted(v) for v in sets if not any(v<w for w in sets)];assert len(maximal)==5
 C=[];polys=[];start=time.monotonic()
 Eo={}
 for k in range(3):
    i,j=(k+1)%3,(k+2)%3;Eo[k]=Elim([P(u,v) for u,v in zip(A[i],A[j])])
 for S in maximal:
    X=np.stack([D[i] if i!=6 else D[6]-D[4] for i in S]);U=np.zeros((len(S),R,d0[0]),dtype=np.int64);V=np.zeros((len(S),R,d0[1]),dtype=np.int64);W=np.zeros((len(S),R,d0[2]),dtype=np.int64);V0=[U,V,W];U[:,275:]=X[:,L*d0[2]:].reshape(len(S),L,d0[0]);W[:,275:]=X[:,:L*d0[2]].reshape(len(S),L,d0[2]);d=len(S);z=sp.symbols('x y z');q0=[]
    for k in range(3):
       i,j=(k+1)%3,(k+2)%3;E=Eo[k];slots=np.flatnonzero(np.any(V0[i]!=0,axis=(0,2))|np.any(V0[j]!=0,axis=(0,2))).tolist();Aq=sp.eye(len(slots));res={};Q={}
       for J0,b in enumerate(slots):
          R0=[];pows=[(z[l],flux([P(V0[i][l,b],A[j][b]),P(A[i][b],V0[j][l,b])],0)) for l in range(d)];pows += [(z[l]*z[m],flux([P(V0[i][l,b],V0[j][m,b])]+([] if l==m else [P(V0[i][m,b],V0[j][l,b])]),0)) for l,m in combinations_with_replacement(range(d),2)]
          for v,w in pows:
             if not w:continue
             u,c=E.reduce(w,trace=True)
             for h,r0 in enumerate(slots):
                b0=c.get(r0,0)
                if b0:Aq[h,J0]-=v*b0
             for h,r0 in u.items():
                if h not in res:res[h]=[sp.Integer(0)]*len(slots)
                res[h][J0]+=v*r0
       vv=sp.factor(Aq.det(method='domain-ge'));assert vv.subs(dict.fromkeys(z,0))==1
       row=dict(projection='uvw'[i]+'uvw'[j],changed_pair_slots=slots,determinant=str(vv),rank_unconditional=bool(vv==1),quotient_rows=len(res));q0.append(row)
       if vv!=1:
          f=a.out.with_name(a.out.stem+f'-minor-{"".join(map(str,S))}-{k}.json');
          with f.open('x') as q:json.dump(dict(source=Z['source'],fixed_variables=S,projection=row['projection'],slots=slots,matrix=[[str(v) for v in u] for u in Aq.tolist()],quotient=[[h,list(map(str,z))] for h,z in res.items()],determinant=str(vv)),q,separators=(',',':'));q.write('\n')
          row['symbolic_matrix']=str(f)
       print(dict(branch=S,projection=row['projection'],slots=len(slots),det=row['determinant'],q=len(res),elapsed=time.monotonic()-start),flush=True)
    C.append(dict(free_indices=S,parameters='alpha4=-alpha6; all other omitted coordinates zero',projections=q0))
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],quadratic_source=str(a.source),quadratic_rank_exact=r,quadratic_rref=H,maximal_exact_affine_branches=C,scope='Complete root locus of the exact 7-dimensional gauge-fixed affine tangent to the 38-slot fixed-V fiber, not all nonlinear solutions outside that affine tangent space. Each pair minor is independently computable as a relative change of the original full-rank column projection.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
