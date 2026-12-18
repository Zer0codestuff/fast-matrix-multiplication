"""One-rank reduction via a connected A-circuit in the projected product-sharing graph."""
from fmm_a19_hyperplane_donors import *
from fmm_a10_four_segre import fact
from fmm_a06_quotient_flip import tensor

def do_contract(shape,T,k,C,rel,relations,out,stats):
    n=len(C)-1
    R=[tuple(w.get(i,0) for i in C) for w,_ in relations]
    E=None
    for J in combinations(range(len(C)),n):
       D=[tuple(w[i] for w in R) for i in J]
       if model(D,False,False):continue
       E=matinv(D);break
    assert E is not None
    A1=[mix([T[C[i]][k] for i in J],w) for w in E]
    assert all(mix(A1,w)==T[j][k] for j,w in zip(C,zip(*R)))
    Z=[];i,j=(k+1)%3,(k+2)%3
    for x,t in enumerate(T):
       if x in C:continue
       w=list(t)
       w[k]=add(t[k],mix(A1,[d.get(x,0) for d,_ in relations]),b=-1)
       if any(w[k]):Z.append(tuple(w))
    for x,(d,(b,c)) in zip(A1,relations):
       w=[None]*3;w[k],w[i],w[j]=x,b,c
       if any(x):Z.append(tuple(w))
    return save(shape,Z,T,out,dict(mode=k,support=C,relation=list(map(str,rel)),
       donor_coordinates=[[(i,str(z)) for i,z in sorted(w.items())] for w,_ in relations]),dict(stats))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--depth',type=int,default=10);p.add_argument('--seconds',type=int,default=65);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  O=targets(T);summary={};complete=True
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     G=defaultdict(set)
     for mode in (i,j):
       for _,_,g,_ in O[mode]:
         for a0,b0 in combinations(g,2):G[a0].add(b0);G[b0].add(a0)
     M=[tuple(map(calc_mod,t[k])) for t in T]
     seen=set();stats=Counter();component=[]
     for s in sorted(G):
       if s in seen:continue
       H={s};Q={s}
       while Q:
          Q=set().union(*(G[i] for i in Q))-H
          H|=Q
       seen|=H
       D=sorted(H)
       if not model([M[t] for t in D],True,False):component.append((len(D),0));continue
       L=model([T[t][k] for t in D]);component.append((len(D),len(L)))
       if not L:continue
       stats['dependent_components']+=1
       S=set((x,) for x in D);Q=set(S)
       for u in range(2,min(len(D),a.depth)+1):
          R=set()
          for C in Q:
             for z in set().union(*(G[i] for i in C))-set(C):
                q=tuple(sorted(C+(z,)))
                if q not in S:S.add(q);R.add(q)
          Q=R
          for C in sorted(Q):
             if time.monotonic()-start>a.seconds:complete=False;break
             stats['connected_subsets']+=1
             if not model([M[t] for t in C],True,False):continue
             Y=model([T[t][k] for t in C])
             if not Y:continue
             # A full-support vector exists over Q iff no coordinate is
             # identically zero in the relation space. Choose a polynomial
             # vector combination avoiding finitely many integer roots.
             if any(all(not u[i] for u in Y) for i in range(len(C))):continue
             v=next(mix(Y,[F(x**i) for i in range(len(Y))]) for x in range(len(C)*len(Y)+1)
                    if all(mix(Y,[F(x**i) for i in range(len(Y))])))
             vals=dict(zip(C,v));Q0={C[0]};relations=[]
             while len(Q0)<len(C):
               edge=next((x,y) for x in Q0 for y in G[x] if y in vals and y not in Q0)
               x,y=edge;Q0.add(y)
               u,v=vals[y],-vals[x]
               M0=tensor(T[x][i],T[x][j])
               M1=tensor(T[y][i],T[y][j])
               H0={t:u*M0.get(t,0)+v*M1.get(t,0) for t in M0.keys()|M1.keys()}
               z=fact({t:w for t,w in H0.items() if w},len(T[x][i]),len(T[x][j]))
               assert z is not None
               relations.append(({x:u,y:v},z))
             return do_contract(shape,T,k,C,vals.values(),relations,a.out,stats)
          if not complete:break
       if not complete:break
     summary[str(k)]={'components':component,'stats':stats}
     if not complete:break
  report=dict(format=shape,old_rank=len(T),new_rank=None,stats=summary,complete=complete,
     scope='All connected relations of bounded support in components of the projected sharing graph; independent components excluded wholesale.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
