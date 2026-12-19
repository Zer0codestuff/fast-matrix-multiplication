"""Hierarchical addition/scaling budgets for the exact grouped r45 archives."""
from pathlib import Path
from itertools import accumulate,product,permutations
from collections import Counter
import json,time,os
from F160_r45_shared_linear_counts import run as leaf_count
p=Path(__file__).parent
def run(Tape,archive):
 t=time.perf_counter();J=(p/Tape).read_text().split();it=iter(J);lo,hi,ng=map(int,[next(it)for _ in range(3)]);W=[[int(next(it))for t in range(int(next(it)))]for _ in range(3)]
 D=list(map(sum,W));P0=[list(accumulate((0,*x)))for x in W];E=list(map(len,W));U=[set()for _ in range(3)];Q=[0]*3
 leaf_cache={};total=Counter();groups=[]
 for gi in range(ng):
    f=Path(next(it));K=tuple(int(next(it))for _ in range(3));n,m,r=map(int,[next(it)for _ in range(3)])
    assert K[2]==m*lo+r*hi;G=[]
    for a in range(1+2*(m+r)):
      j=0 if a==0 else 1+(a-1)%2;k=(j+1)%3;S=tuple(int(next(it))for _ in range(E[j]*E[k]));G.append(S)
    for j in range(3):
      k=(j+1)%3
      for x,y in product(range(K[j]),range(K[k])):
         a=0
         if j==1 or j==2:
            z=y if j==1 else x
            if z<m*lo:a=1+2*(z//lo)+(j==2);w=z%lo
            else:a=1+2*m+2*((z-m*lo)%r)+(j==2);w=lo+(z-m*lo)//r
            if j==1:y=w
            else:x=w
         V=tuple(((P0[j][i]+x)*D[k]+P0[k][l]+y,v)for (i,l),v in zip(product(range(E[j]),range(E[k])),G[a],strict=True)if v and x<W[j][i] and y<W[k][l])
         if V:U[j].add(V);Q[j]+=1
    if f.name not in leaf_cache:leaf_cache[f.name]=leaf_count(f.name)
    R0=leaf_cache[f.name];assert R0['rank']==n
    shape=R0['matrix_shape'];pp=next(x for x in permutations(range(3))if tuple(shape[i]for i in x)==K);F0=R0['factor_stats'];F1=[F0[j if (j+1)%3==k else k]for j,k in zip(pp,pp[1:]+pp[:1],strict=True)];A=F1[0]['adds']+F1[1]['adds']+n-F1[2]['unique']+F1[2]['nonzeros']-K[0]*K[2]
    total['leaf_signed_adds']+=A;total['leaf_nonunit_scalings']+=R0['total_nonunit_scalings'];total['products']+=n;groups.append(dict(leaf=f.name,shape=K,rank=n,adds=A,nonunit_scaling=R0['total_nonunit_scalings']))
 assert next(it,None) is None
 prep=[dict(unique=len(V),uses=k,nonzeros=sum(len(L)for L in V),adds=sum(len(L)-1for L in V),scalings=sum(abs(q)!=1for L in V for _,q in L))for k,V in zip(Q,U,strict=True)]
 assert len({i for V in U[2]for i,c in V})==D[2]*D[0]
 outer_add=prep[0]['adds']+prep[1]['adds']+Q[2]-len(U[2])+prep[2]['nonzeros']-D[0]*D[2];outer_scale=sum(x['scalings']for x in prep)
 total['outer_signed_adds']=outer_add;total['outer_nonunit_scalings']=outer_scale;total['total_signed_adds']=total['leaf_signed_adds']+outer_add;total['total_nonunit_scalings']=total['leaf_nonunit_scalings']+outer_scale
 return dict(shape=D,archive=archive,input_tape=Tape,input_primitive_cache=prep,counts=total,leaves=groups,seconds=time.perf_counter()-t)

if __name__=='__main__':
 R=[]
 for TA,AR in [('F145-12x96x82-inputs.txt','12x96x82_m44753_Q_F145-multiple-nongauge-transfers.txt.gz'),('F156-12x96x82-twolevel-inputs.txt','12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer.txt.gz'),('F139-12x96x82-control-inputs.txt','12x96x82_m45069_Q_F139-exact-no-transfer.txt.gz')]:
    O=run(TA,AR);R.append(O);print({k:v if k!='leaves'else len(v)for k,v in O.items()},flush=True)
 O=dict(scope='Exact hierarchical arithmetic upper ledgers using the physical tape, exact repeated outer factor cache, independently cached normalized factors inside each leaf, and transposed exact scatter. Zero inputs need not reduce local budget. Not an optimized CSE ledger or runtime claim.',results=R)
 (p/'F162-R45-HIERARCHICAL-ARITHMETIC-LEDGER.json').write_text(json.dumps(O,indent=2)+chr(10))
