"""Combine known Segre points along their common-factor graph in a chosen target hyperplane."""
from fmm_a20_graph_circuit import *
from random import Random

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('pools',nargs='+',help='meta.json:neighbor_dir')
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input);D=defaultdict(dict);rng=Random(235023)
  for match in a.pools:
    mm,folder=map(Path,match.split(':',1));J=json.loads(mm.read_bytes())
    for z in J['neighbors']:
      k=z['mode'];i,j=(k+1)%3,(k+2)%3
      _,X=data(folder/z['file'])
      if 'ids' in z:
        coords=tuple((u,F(x)) for u,x in zip(z['ids'],z['coordinates']))
        pivot=z['ids'][z['pivot']]
      else:
        coords=tuple((u,F(x)) for u,x in z['coordinates']);pivot=z['pivot']
      r=X[pivot];D[k][coords]=(r[i],r[j])
  counts=Counter(); inventory={}
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     Y=dict(D[k]);Y.update({((n,F(1)),):(t[i],t[j]) for n,t in enumerate(T)})
     G=defaultdict(set)
     F0=list(Y.items());edges=[];M0=defaultdict(list);M1=defaultdict(list)
     for n,(s,(b,c)) in enumerate(F0):
        m=[x for x,v in s if v];head=m[0]
        for j0 in m[1:]:G[head].add(j0);G[j0].add(head)
        M0[compact(b)].append(n);M1[compact(c)].append(n)
     for M in (M0,M1):
        for L in M.values():
          for x,y in combinations(L,2):
             edges.append((x,y))
             u,v=F0[x][0][0][0],F0[y][0][0][0]
             if u!=v:G[u].add(v);G[v].add(u)
     counts['donor_edges']+=len(edges);seen=set();info=[]
     for s in sorted(G):
       if s in seen:continue
       H={s};Q={s}
       while Q:
          Q=set().union(*(G[i] for i in Q))-H
          H|=Q
       seen|=H;K=sorted(H);Y0=model([T[u][k] for u in K])
       info.append([len(K),len(Y0)])
       if not Y0:continue
       counts['dependent_components']+=1
       tests=list(Y0)
       for u,v in combinations(Y0,2):
          tests.extend(add(u,v,b=x) for x in (1,-1,2))
          if len(tests)>600:break
       tests.extend(mix(Y0,[F(rng.randrange(-5,6)) for j in Y0]) for _ in range(16))
       for v in tests:
          if not any(v):continue
          Q=[n for n,(_,_) in enumerate(zip(K,v)) if v[n]]
          H1={u:w for u,w in zip(K,v) if w}
          C=tuple(sorted(H1));eta=tuple(H1[u] for u in C)
          ip0=[sum(H1.get(j,0)*x for j,x in coords) for coords,_ in F0]
          pts=[];D0=[]
          def append(g,z):
             w=tuple(g.get(j,0) for j in C)
             if not any(w):return
             if not model(D0+[w],False,False):
                D0.append(w);pts.append((g,z))
          for n,(s,z) in enumerate(F0):
             if not ip0[n]:append(dict(s),z)
          for x,y in edges:
             if len(D0)==len(C)-1:break
             if not ip0[x] or not ip0[y]:continue
             s,(b,c)=F0[x];t,(d,e)=F0[y]
             g=defaultdict(F)
             for q,w in s:g[q]+=ip0[y]*w
             for q,w in t:g[q]-=ip0[x]*w
             if not any(g.get(q,0) for q in C):continue
             v0=tensor(b,c);v1=tensor(d,e)
             z={q:ip0[y]*v0.get(q,0)-ip0[x]*v1.get(q,0) for q in v0.keys()|v1.keys()}
             X=fact({q:w for q,w in z.items() if w},len(b),len(c))
             if X is not None:append(g,X)
          if len(D0)==len(C)-1:
             return do_contract(shape,T,k,C,eta,pts,a.out,counts)
          counts['hyperplanes_tested']+=1
          assert time.monotonic()-start<a.seconds
     inventory[k]=info
  rep=dict(format=shape,old_rank=len(T),new_rank=None,stats=counts,component_size_nullity=inventory,
      note='Dependent component hyperplanes test a finite list; components with independent omitted factors are excluded by support splitting.')
  with a.out.open('x') as q:json.dump(rep,q,indent=2);q.write('\n')
  print(rep)
if __name__=='__main__':main()
