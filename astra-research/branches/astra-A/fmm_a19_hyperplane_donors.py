"""Simultaneous donor exchanges via a hyperplane containing the tensor's contraction space."""
from fmm_a18_donor_exchange import *
from fmm_a15_weighted_crop import matinv

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('neighbors',type=Path);p.add_argument('meta',type=Path)
  p.add_argument('--depth',type=int,default=7);p.add_argument('--seconds',type=int,default=65);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  rr=json.loads(a.meta.read_bytes());by=defaultdict(dict)
  for z in rr['neighbors']:
     k=z['mode'];d=tuple((j,F(v)) for j,v in z['coordinates']);i,j=(k+1)%3,(k+2)%3
     _,U=data(a.neighbors/z['file']);x=U[z['pivot']]
     by[k][d]=(x[i],x[j])
  total=Counter()
  for k,B in by.items():
     X=[(dict(u),v) for u,v in B.items()]
     G=defaultdict(set)
     for x,_ in X:
       for i,j in combinations(x,2):G[i].add(j);G[j].add(i)
     seen=set((i,) for i in G)
     Q=set(seen)
     M=[tuple(map(calc_mod,t[k])) for t in T]
     for u in range(2,a.depth+1):
       R=set()
       for w in Q:
         for h in set().union(*(G[i] for i in w))-set(w):
           C=tuple(sorted(w+(h,)))
           if C not in seen:seen.add(C);R.add(C)
       Q=R
       for C in sorted(Q):
         total['connected_subsets']+=1
         assert time.monotonic()-start<a.seconds
         if not model([M[i] for i in C],True,False):continue
         L=model([T[i][k] for i in C])
         if not L:continue
         total['exact_a_dependencies']+=1
         # Complete for one-dimensional relation spaces, testing both
         # sampled nullspace basis and a few small mixes for higher ones.
         Y=list(L)
         if len(L)>1:
           for u,v in combinations(L,2):
             Y.extend(add(u,v,b=x) for x in (1,-1,2))
         for x in Y:
           if not all(x):continue
           total['nonzero_coordinates']+=1
           relations=[]; U=[]
           for g,z in X:
              row=tuple(g.get(i,0) for i in C)
              if not any(row) or ip(row,x):continue
              if not model(U+[row],False,False):
                 U.append(row);relations.append((g,z))
                 if len(U)==len(C)-1:break
           if len(U)<len(C)-1:continue
           L=None
           for t in combinations(range(len(C)),len(C)-1):
              J=[tuple(a[s] for a in U) for s in t]
              if model(J,False,False):continue
              L=matinv(J)
              A1=[mix([T[C[s]][k] for s in t],u) for u in L]
              break
           assert L is not None
           assert all(mix(A1,uu)==T[i][k] for i,uu in zip(C,zip(*U)))
           Z=[];i,j=(k+1)%3,(k+2)%3
           for z,t in enumerate(T):
              if z in C:continue
              w=list(t)
              w[k]=add(t[k],mix(A1,[d.get(z,0) for d,_ in relations]),b=-1)
              if any(w[k]):Z.append(tuple(w))
           for x,(d,(b,c)) in zip(A1,relations):
              w=[None]*3;w[k],w[i],w[j]=x,b,c
              if any(x):Z.append(tuple(w))
           return save(shape,Z,T,a.out,dict(mode=k,support=C,relation=list(map(str,x)),
              donor_coordinates=[[(i,str(z)) for i,z in sorted(w.items())] for w,_ in relations]),dict(total))
  report=dict(format=shape,old_rank=len(T),new_rank=None,stats=total,level=a.depth,
     scope='Connected support of size at most depth; complete for unique a-factor relation and the saved donor pool.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
