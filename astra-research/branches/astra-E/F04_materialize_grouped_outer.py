"""Exact flat compiler for all-paired common-A 2x4x7 grouped outer."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,permutations
from time import perf_counter
import gzip,sys,json,hashlib
from math import gcd
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import construct,ROOT
from compose_E20_exact_rectangular import pack,permute
from merge_weighted_pairs_exact import load,read,normalize,norm
p=Path(__file__).parent
def even(n):
   U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;L=U._Lift(n)
   return pack((n,n,n),[(F(1),tuple({int(i):F(w,V.denominator)for i,w in V.numerators.items()}for V in W))
              for Z in (U._triangles,U._ordinary_edges,U._boundary_edges,U._center)for W in Z(L)])
def from_file(f,K):
   with gzip.open(f,'rt')as z:h,n=load(z);T=list(map(read,z))
   h=tuple(map(int,h));assert n==len(T)
   return permute((h,T),next(q for q in permutations(range(3))if tuple(h[i]for i in q)==K))
def put(dest,Q,N,S):
   h=hashlib.sha256()
   with gzip.GzipFile(filename=str(dest),mode='wb',mtime=0,compresslevel=3)as z:
      def out(b):h.update(b);z.write(b)
      out(('FMMQ1 '+' '.join(map(str,(*Q,N)))+'\n').encode())
      for w,V in S:
          a=[w.numerator,w.denominator]
          for X in V:a.extend([len(X),*(i for q in X for i in q)])
          out((' '.join(map(str,a))+'\n').encode())
   return h.hexdigest()
def run(a,b,c):
   t0=perf_counter();D=(2*a,4*b,7*c);K=(a,b,2*c);rfile='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json';q=(2,4,7)
   S=next(v for v in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if v.get('file')==rfile);M=outer_read(q,S)
   T=[tuple({i:F(str(v))for i,v in enumerate(list(V))if v}for V in W)for W in M];assert len(T)==46
   H=defaultdict(F)
   for A,B,C in T:
      for ((i,a0),(j,b0),(k,c0))in product(A.items(),B.items(),C.items()):H[i,j,k]+=a0*b0*c0
   goal={(i*q[1]+j,j*q[2]+k,k*q[0]+i):1 for i,j,k in product(*map(range,q))}
   assert {u:w for u,w in H.items()if w}==goal
   strong=defaultdict(list)
   for i,(A,_,__)in enumerate(T):
      h=next(v for _,v in sorted(A.items()))
      u=tuple((j,v/h)for j,v in sorted(A.items()))
      strong[u].append((i,h))
   assert len(strong)==23 and all(len(v)==2 for v in strong.values())
   if a==b==2*c:
      h,V=even(a)
      leaf=p/f'{a}x{b}x{2*c}_m{len(V)}_Q_even_F04-inner-LITA.txt.gz'
      leafsha=put(leaf,h,len(V),iter(V))
   else:
      leaf=next(p.glob('24x24x25_m6809_Q_odd_LITA_successive_defect_fill.txt.gz'))
      h,V=from_file(leaf,K);leafsha=hashlib.sha256(gzip.open(leaf,'rb').read()).hexdigest()
   assert h==K
   def direct(X,ax,xx,yy,s=F(1)):
      k=(ax+1)%3;bs=(a,b,c)
      return tuple((((u//q[k])*bs[ax]+xx)*D[k]+(u%q[k])*bs[k]+yy,s*v)for u,v in X)
   N=len(V)*len(strong);counts=[]
   def run_rows():
      for aa,group in strong.items():
         (i,u),(j,v)=group
         maps=[]
         maps.append([direct(aa,0,x,y)for x,y in product(range(a),range(b))])
         for z in (1,2):
            k=(z+1)%3;Z=[]
            for x,y in product(range(K[z]),range(K[k])):
                w=(y if z==1 else x)//c;n0=w if z==1 else 0;m0=w if z==2 else 0
                t,h=group[w];s=h if z==2 else F(1)
                Z.append(direct(T[t][z].items(),z,x-m0*c,y-n0*c,s))
            maps.append(Z)
         assert all(x.denominator==1 for A in maps for K0 in A for _,x in K0)
         maps=[[tuple((i,int(x))for i,x in K0)for K0 in A]for A in maps]
         active=0
         for w,F0 in V:
            W=[]
            for d,G in enumerate(F0):
               S=defaultdict(int);D0=maps[d]
               for t,s in G:
                  for u,v in D0[t]:S[u]+=s*v
               B0=sorted((u,x)for u,x in S.items()if x)
               if not B0:break
               h=gcd(*(x for u,x in B0));w*=h
               W.append([(u,x//h)for u,x in B0]if h!=1 else B0)
            if len(W)==3:active+=1;yield w,W
         counts.append(dict(group=[i,j],active=active))
         print(i,j,active,perf_counter()-t0,flush=True)
   dest=p/('x'.join(map(str,D))+f'_m{N}_Q_F04-grouped-outer.txt.gz')
   sha=put(dest,D,N,run_rows());assert sum(w['active']for w in counts)==N,counts
   Z=dict(shape=D,rank=N,outer=rfile,outer_nonzero_terms=len(goal),outer_full_coefficients=q[0]*q[1]*q[1]*q[2]*q[2]*q[0],groups=counts,
          allocation=[a,b,c],leaf_shape=h,leaf_rank=len(V),leaf=leaf.name,leaf_sha256=leafsha,artifact=dest.name,sha256=sha,seconds=perf_counter()-t0)
   (p/(dest.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(Z,indent=2)+'\n');print({k:v for k,v in Z.items()if k!='groups'},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
