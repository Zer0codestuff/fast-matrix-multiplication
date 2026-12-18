"""Find new rank-one points from 3 physical projected products."""
from fmm_a03_targeted_flips import *
from random import Random
from itertools import product

def lin_key(x,y):
    # Projective Pluecker coordinates of the 2-space in F_p^4.
    z=[x[i]*y[j]-x[j]*y[i] for i,j in combinations(range(len(x)),2)]
    g=pow(next(v for v in z if v%P)%P,-1,P)
    return tuple(v*g%P for v in z)

def fast_coords(s):
    R=Random(170649);d=len(s[0][0])
    for _ in range(10):
      u=[[R.randrange(1,P) for _ in range(d)] for j in range(4)]
      B=[tuple(sum(a*b for a,b in zip(row,t[1]))%P for row in u) for t in s]
      if all(any(v) for v in B):
        def norm(y):
          q=pow(next(v for v in y if v),-1,P);return tuple(v*q%P for v in y)
        if len(set(map(norm,B)))==len(B):return B
    raise RuntimeError('No projection preserves distinct direction indices')

def triples(T,k):
    D=targets(T);i,j=(k+1)%3,(k+2)%3
    S=D[i];H=fast_coords(S);b={}
    for x,y in combinations(range(len(S)),2):
      h=lin_key(H[x],H[y])
      if h in b:b[h].update((x,y))
      else:b[h]={x,y}
    ret=set();ct=Counter()
    for g in b.values():
      if len(g)<3:continue
      ct['projected_lines_with_at_least_three_directions']+=1
      for a,c,d in combinations(sorted(g),3):
        w=[S[e] for e in (a,c,d)]
        if not model([e[1] for e in w],True,False):continue
        ct['full_modular_collinear_triples']+=1
        if not model([e[0] for e in w],False,False):continue
        for x,y,z in product(*(v[2] for v in w)):
           ret.add(tuple(sorted((x,y,z))))
    for _,_,g,_ in S:
      if len(g)<2:continue
      other=set(range(len(T)))-set(g)
      for x,y in combinations(g,2):
        for z in other:
          ret.add(tuple(sorted((x,y,z))))
    ct['triples_valid_in_first_factor']=len(ret)
    C=[tuple(map(calc_mod,t[j])) for t in T]
    good=[]
    for q in sorted(ret):
      if not model([C[v] for v in q],True,False):continue
      # Exact ranks: both should be 2, the B directions are already known.
      d=model([T[v][j] for v in q])
      if len(d)==1:good.append(q)
    ct['exact_both_projective_ranks_two']=len(good)
    return good,ct

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  a=p.parse_args();shape,T=data(a.input)
  rr={}
  for k in range(3):
    q,c=triples(T,k);rr[str(k)]=dict(triples=q,stats=c)
    print(k,c,'examples',q[:12],flush=True)
  d=dict(format=shape,rank=len(T),prime=P,stats=rr,
    scope='All triples with exact rank 2 for both factor lists; modular projective compression injective on the original first-factor directions.')
  with a.output.open('x') as q:json.dump(d,q,indent=2);q.write('\n')
if __name__=='__main__':main()
