"""Common rank-one extraction from two integral slices and optimal pairing of slices."""
from fmm_a72_principal_block_slice import *
from functools import lru_cache

def candidates(V,limit=35):
   if not V:return []
   H={primitive(z)[0] for z in V}
   for x,y in combinations(V,2):
     for t in (1,-1,2,-2):
        u=add(x,y,b=t)
        if any(u):H.add(primitive(u)[0])
   return sorted(H,key=lambda z:(sum(bool(x) for x in z),sum(abs(x) for x in z),z))[:limit]

def inter(B,C):
   L=model([tuple(map(F,b)) for b in B]+[tuple(-F(x) for x in c) for c in C])
   return [mix([tuple(map(F,b)) for b in B],u[:len(B)]) for u in L]

def lambda_weight(b,c,g):return sum(F(x*y,w) for x,y,w in zip(b,c,g))

def greedy_pair(A,B):
  shared=[]
  while True:
    g,X,Y=smith(A);h,U,V=smith(B)
    if not g or not h:break
    FF=candidates(inter(X,U));GG=candidates(inter(Y,V))
    if not FF or not GG:break
    BC=[(b,coord(X,b),coord(U,b)) for b in FF]
    CC=[(c,coord(Y,c),coord(V,c)) for c in GG]
    valid=[]
    for b,x,u in BC:
      for c,y,v in CC:
        q=lambda_weight(x,y,g);r=lambda_weight(u,v,h)
        if not q or not r:continue
        qq,rr=1/q,1/r
        if qq.denominator==rr.denominator==1:
           valid.append((max(abs(qq),abs(rr))*max(map(abs,b))*max(map(abs,c)),b,c,int(qq),int(rr)))
    if not valid:break
    _,b,c,q,r=min(valid)
    shared.append((b,c,q,r))
    for k,u in enumerate(b):
      if not u:continue
      for l,v in enumerate(c):
        if not v:continue
        A[k][l]-=q*u*v;B[k][l]-=r*u*v
  return shared,A,B

def create(U,rows,chart):
    k=chart['mode'];M=chart['integer_basis'];U=U[k:]+U[:k]
    E=matinv([list(map(F,row)) for row in M])
    D=[mix(U[0],[r[i] for r in E]) for i in range(len(M))]
    B=[[[sum(c*z for c,z in zip(r,t)) for t in zip(*A)] for A in zip(*rows)] for r in M]
    # Eigen slice chart: arguments rows already rotated, and basis row r selects slices.
    return U,D,B

def solve(U,rows,chart):
    k=chart['mode'];A=rot(rows,k);U,D,B=create(U,A,chart);R=len(B)
    W={};scores={}
    for i,j in combinations(range(R),2):
       S,X,Y=greedy_pair([r[:] for r in B[i]],[r[:] for r in B[j]])
       if S:W[i,j]=(S,X,Y);scores[i,j]=len(S)
    choices={}
    @lru_cache(None)
    def opt(g):
       if not g:return 0
       i=(g&-g).bit_length()-1;w=g^(1<<i);best=opt(w);save=None
       for j in range(i+1,R):
         if not (w>>j)&1 or (i,j) not in W:continue
         z=scores[i,j]+opt(w^(1<<j))
         if z>best:best=z;save=j
       choices[g]=i,save;return best
    start=(1<<R)-1;gain=opt(start)
    out=[];groups=[]
    def term(a,b,c):
       t=(a,mix(U[1],b),mix(U[2],c))
       out.append(t[-k:]+t[:-k] if k else t)
    def terms(a,B):
       r,U0,V0=smith(B)
       for w,b,c in zip(r,U0,V0):term(a,b,sc(c,w))
    g=start
    while g:
       i,j=choices[g];g^=1<<i
       if j is None:terms(D[i],B[i]);continue
       g^=1<<j;S,X,Y=W[i,j];groups.append([i,j,len(S)])
       for b,c,u,v in S:term(add(D[i],D[j],u,v),b,c)
       terms(D[i],X);terms(D[j],Y)
    assert len(out)==chart['integer_slice_sum']-gain
    return out,dict(mode=k,gain=gain,num_nonzero_pairings=len(W),chosen_pairs=groups,
             old_slice_sum=chart['integer_slice_sum'],new_slice_sum=len(out))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('slices',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  R=json.loads(a.slices.read_bytes());out=[]
  for B in R['atoms']:
     ids=B['ids'];Y,X=mk_compact(T,ids)
     rows=[]
     for chart in B['results']:
        V,Q=solve(Y,X,chart);rows.append(Q)
        print(ids[0],Q,flush=True)
        if len(V)<=len(ids):
           W=[u for i,u in enumerate(T) if i not in ids]+V
           f=a.out.with_name(a.out.stem+'-scheme.json');render(sh,W,f)
           Q['explicit_scheme']=str(f);Q['overall_rank']=len(W);break
        assert time.monotonic()-start<a.seconds
     out.append(dict(ids=ids,old_count=len(ids),results=rows))
  with a.out.open('x') as q:json.dump(dict(format=sh,rank=len(T),atoms=out,
      scope='Exact integral pairings in chosen slice bases. Search of extractable rank-one pairs is finite and heuristic, not exhaustive.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
