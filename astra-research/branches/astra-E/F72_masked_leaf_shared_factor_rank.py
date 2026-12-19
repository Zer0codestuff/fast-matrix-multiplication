"""Exact local shared-factor channel compression after specializing B bands, with unmasked controls."""
from pathlib import Path
from collections import defaultdict, Counter
from fractions import Fraction as F
import json,sys,time
from flint import fmpq_mat
from F04_materialize_grouped_outer import from_file,put
from F40_cross_group_rank_substitution import rankfactor,sha
from merge_weighted_pairs_exact import norm,normalize
p=Path(__file__).parent

def run(path,shape):
 t0=time.time();Q,V=from_file(path,shape);n=len(V);assert Q==shape;J=[]
 for iteration in range(10):
    start=len(V)
    for leg in range(3):
       a,b=(leg+1)%3,(leg+2)%3;G=defaultdict(list)
       for i,(w,U) in enumerate(V):
          T,h=norm(U[leg]);G[T].append((i,w*h,U[a],U[b]));
       out=[];steps=[]
       for H,K in G.items():
         if len(K)==1:out.extend(V[j]for j,w,W,S in K);continue
         active_A=sorted(set(k for i,w,X,Y in K for k,v in X));active_B=sorted(set(k for i,w,X,Y in K for k,v in Y));X=[dict(A)for i,w,A,B in K];Y=[dict(B)for i,w,A,B in K];W=[w for i,w,A,B in K];
         P=fmpq_mat([[str(W[j]*X[j].get(k,0))for j in range(len(K))]for k in active_A]);R=fmpq_mat([[Y[j].get(k,0)for k in active_B]for j in range(len(K))]);
         l=P.rank();r=R.rank();
         if l==r==len(K):out.extend(V[j]for j,w,W,S in K);continue
         A0,B0=rankfactor(P);S0,T0=rankfactor(R);U0,V0=rankfactor(B0*S0);B0=A0*U0;S0=V0*T0;c=B0.ncols();
         assert B0*S0==P*R and c==S0.nrows() and c<len(K)
         for j in range(c):
            mut=[None]*3;mut[leg]=H;w=F(1)
            for k,values,dim in ((a,[B0[i,j]for i in range(len(active_A))],active_A),(b,[S0[j,i]for i in range(len(active_B))],active_B)):
               v,z=normalize({i:F(str(x))for i,x in zip(dim,values,strict=True)if x});w*=v;mut[k]=tuple(z)
            assert w and all(mut);out.append((w,tuple(mut)))
         steps.append(dict(ids=[j for j,w,W,S in K],rank=c,pair_shape=(len(active_A),len(active_B)),input_factor_ranks=(l,r)))
       if steps:J.append(dict(iteration=iteration,common_factor=leg,old=len(V),rank=len(out),steps=steps))
       V=out
    if len(V)==start:break
 rank=len(V);J0=dict(shape=shape,source=str(path),old=n,rank=rank,steps=J,sec=time.time()-t0);print({k:v for k,v in J0.items()if k!='steps'},flush=True)
 if rank<n:
    name='x'.join(map(str,shape))+f'_m{rank}_Q_F72-local-shared-rank-'+path.name.split('width')[-1].split('.')[0]
    f=p/(name+'.txt.gz');h=put(f,Q,rank,iter(V));J0.update(artifact=f.name,sha256=h);(p/(name+'-certificate.json')).write_text(json.dumps(J0,indent=2)+'\n')
 return J0
if __name__=='__main__':
 P0=[(p.parents[2]/'.local/odd2/22x22x23_m5413_Q.txt.gz',(23,22,22)),(p/'24x24x25_m6809_Q_odd_LITA_successive_defect_fill.txt.gz',(25,24,24))]
 for u in list(p.glob('23x22x22_m*_Q_F52-B-mask-row21-width*.txt.gz'))+list(p.glob('23x22x22_m*_Q_F59-B-mask-rows20-21-width*.txt.gz'))+list(p.glob('25x24x24_m*_Q_F70-B-mask-rows22-23-width*.txt.gz')):P0.append((u,tuple(map(int,u.name.split('_')[0].split('x')))))
 R=[run(q,h)for q,h in P0];(p/'F72-MASKED-LEAF-SHARED-FACTOR-RANK.json').write_text(json.dumps(R,indent=2)+'\n')
