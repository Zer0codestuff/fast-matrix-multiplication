"""Exact complement hash for two arbitrary new rank-one terms in the A128 section."""
from fmm_a128_adaptive_single_extra import *
def catalogue(E,d):
    L=[list(projvec(k,3)) for k in d];R={};S=sorted(E.R.items())
    def normal(t):
      a,b=t
      for j,(x,y) in S:
         z=1<<j
         if a&z:a,b=E.add((a,b),(y,x))
         elif b&z:a,b=E.add((a,b),(x,y))
      return a,b
    for a,b,c in product(*L):
        v=(tuple(a),tuple(b),tuple(c));u=normal(enc(v,d))
        if not any(u):continue
        for s,w in ((1,u),(2,u[::-1])):
           R.setdefault(w,[]).append((v,s))
    return R
def main():
  import sys
  src,pr,in0,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());X=json.loads(in0.read_bytes());ids=X['ids']
  U,A=mk_compact(T,ids);V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  I=X['steps'][-1]['indices'];E,t,L,d,S=project(A,V,I);Z=residual(E,t);assert any(Z)
  R=catalogue(E,d);assert Z not in R
  Q=[];pairs=0;number=0
  for u,v in R.items():
      w=Trit.add(Z,u[::-1])
      if w not in R or u>w:continue
      pairs+=1
      number+=len(v)*len(R[w]) if u!=w else len(v)*(len(v)+1)//2
      if len(Q)<24:
         for x in v:
             for y in R[w]:
                 if len(Q)>=24:break
                 a,b=x;c,e=y
                 q=Trit.add(Trit.add(t,enc(a,d) if b==2 else enc(a,d)[::-1]),enc(c,d) if e==2 else enc(c,d)[::-1])
                 assert not any(E.reduce(q))
                 Q.append([x,y])
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,indices=I,shape=d,base_tangent_rank=len(E.R),
      distinct_nonzero_rankone_residues=len(R),matching_residue_pairs=pairs,matching_factor_pairs=number,
      no_two_arbitrary_new_rankones=not bool(pairs),samples=Q),q,indent=2);q.write('\n')
  print(dict(shape=d,base_tangent_rank=len(E.R),distinct_nonzero=len(R),matching_residue_pairs=pairs,matching_factor_pairs=number),flush=True)
if __name__=='__main__':main()
