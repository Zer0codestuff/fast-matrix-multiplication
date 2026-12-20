"""Small exact isotropy/mixing arithmetic search; later matched exhaustive basis tape replay."""
from itertools import product,combinations
from collections import defaultdict
from pathlib import Path
import gzip,sys,time,json
from F208_local_GL2_arithmetic_deformations import scores,norm,mix,gls,witness
from F217_global_isotropy_arithmetic_descent import shear
from F176_full_tensor_nine_columns_cross_group import unpack
from merge_weighted_pairs_exact import load,read
from F175_r45_independent_receiver_atlas import p

def get(f):
   with gzip.open(f,'rt')as h:
     q,n=load(h);Z=list(map(read,h));assert len(Z)==int(n);q=tuple(map(int,q))
   return q,[[V.entries()for V in U]for U in unpack(q,Z)]

def run(source,depth,width):
   q,T=get(source);state=[(scores(T)[0],T,())];tt=time.perf_counter();seen=set();R=[]
   tag=Path(source).name.split('.txt.gz')[0];d=p/f'F258-{tag}-BEAM.json';cap=state[0][0][1];print('baseline',state[0][0],flush=True)
   mats=list(gls());geo=[(ax,i,j,w)for ax,n in enumerate(q)for i,j in product(range(n),repeat=2)if i!=j for w in (-1,1)]
   for step in range(depth):
      S=[];count=0;added=0
      def offer(U,history,move):
         nonlocal count,added
         sig=tuple(tuple(tuple(q)for q in W)for W in U)
         if sig in seen:return
         seen.add(sig);count+=1
         score,na,scale=scores(U)
         if score[1]>cap or S and len(S)>=width and score>=S[-1][0]:return
         S.append((score,U,history+(move,)));S.sort(key=lambda t:(t[0],t[2]));del S[width:];added+=1
      for (_,U,h)in state:
        for ax,i,j,v in geo:offer(shear(U,q,ax,i,j,v),h,('global',ax,i,j,v))
        for ax in range(3):
          G=defaultdict(list)
          for i,X in enumerate(U):
             k,w=norm(X[ax]);G[k].append((i,w))
          for L in G.values():
            for (i,w),(j,v) in combinations(L,2):
              for M in mats:offer(mix(U,ax,i,j,M,w,v),h,('local',ax,i,j,*M))
      if not S:break
      state=S;r=dict(step=step,count=count,added=added,best=[])
      for j,(score,V,h)in enumerate(S):
        name=f'{tag}_F258-s{step}-j{j}-{score[0]}-{score[1]}.txt.gz';h0=witness(V,q,name)
        r['best'].append(dict(cost=score,history=h,archive=name,sha=h0))
      R.append(r);d.write_text(json.dumps(dict(source=source,records=R,scope='Finite exact search with signed shared pairs, requires separate matched stochastic replay for claimed tape gain.',seconds=time.perf_counter()-tt),indent=2)+'\n')
      print(tag,step,count,[x[0]for x in state],time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
