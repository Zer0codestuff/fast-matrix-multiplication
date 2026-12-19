"""Full heterogeneous common-factor plan materializer; one grouped leaf per slot coalition."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,accumulate
from pathlib import Path
from bisect import bisect_right
from time import perf_counter
from math import gcd
import gzip,json,hashlib,sys
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F04_materialize_grouped_outer import even,from_file,put
p=Path(__file__).parent
def run(target,tail=None,uniform=None,sparse=False):
   tm=perf_counter();D=tuple(target)
   if uniform:
      d,ea,eb,ec=uniform;eps=(ea,eb,ec);D=(4*d+ea,8*d+eb,7*d+ec)
      assert d>=4
      f=p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json';Q0=json.load(open(f))
      source=next(S for S in Q0['sources'] if S['file']=='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json')
      F0=next(S for S in json.load(open(p/'F11-UNIFORM-GROUPED-TAIL-POLYNOMIALS.json'))if tuple(S['eps'])==eps)['best_asymptotic']
      a,b,c=F0['delta_polynomial'];n=2*d
      N=23*((n**3+9*n*n+17*n+12)//3)+a*d*d+b*d+c
      W=dict(rank=N,groups=[(j,U,(),0)for j,U in source['groups'] if j==0])
   else:
      S0=json.load(open(p/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64.json'));Q0=json.load(open(p/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json'))
      W=next(g for g in S0['largest']if tuple(g['dims'])==D)
      source=Q0['sources'][W['outer_id']]
   Q=tuple(source['shape']);file=source['file']
   R=next(q for q in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if q.get('file')==file)
   X=outer_read(Q,R);assert len(X)==source['rank']
   T=[tuple(tuple((i//Q[(a+1)%3],i%Q[(a+1)%3],F(str(v)))for i,v in enumerate(list(V))if v)for a,V in enumerate(O))for O in X]
   base=defaultdict(F)
   for X0 in T:
      for ((i,j,a),(jj,k,b),(kk,ii,c))in product(*X0):base[i,j,jj,k,kk,ii]+=a*b*c
   target0={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,Q))}
   assert {h:v for h,v in base.items()if v}==target0
   widths=[[(D[i]//Q[i])+int(j<D[i]%Q[i])for j in range(Q[i])]for i in range(3)]
   if tail:
      axis,where=tail;assert D[axis]%Q[axis]==1
      widths[axis][0],widths[axis][where]=widths[axis][where],widths[axis][0]
   if uniform:
      for axis,where in enumerate(F0['high']):
          if where is not None:widths[axis][0],widths[axis][where]=widths[axis][where],widths[axis][0]
   pref=[list(accumulate((0,*U)))for U in widths]
   E=[tuple(min(max(widths[j][i]for i,k,w in O[j]),max(widths[j][k]for i,k,w in O[(j+2)%3]))for j in range(3))for O in T]
   plans=W['groups']
   label='F07'
   if tail or uniform:
      label='F12' if uniform else 'F10'
      def rk(K):
         a,b,c=sorted(K)
         if a==b==c and c%2==0:return (c**3+9*c*c+17*c+12)//3
         assert c%2 and a>=c-1
         d=c//2;z=(2*c**3+21*c*c+28*c-33)//6
         if a==b==c-1:return z-4*d*(d+1)-6*d-2
         if a==c-1 and b==c:return z-2*d*(d+1)-4*d-1
         return z
      plans=[(j,U,tuple(sum(E[i][k]for i in U)if k==(j+2)%3 else max(E[i][k]for i in U)for k in range(3)),0)for j,U,_,__ in plans]
      plans=[(j,U,K,rk(K))for j,U,K,r in plans]
   if sparse:label+='S'
   assert len({u for j,U,K,r in plans for u in U})==len(T)==sum(len(U)for j,U,K,r in plans)
   leaves={};sizes=[]
   def inner(K,r):
       K=tuple(K)
       if K in leaves:return leaves[K]
       if len(set(K))==1 and K[0]%2==0:
          if sparse:
             from scout_LITA_zero_diagonal_profiles import rebase,data
             from compose_E20_exact_rectangular import pack
             n=K[0];A=rebase(n,data(n))
             S,V=pack(K,[(F(1),tuple({int(i):F(w,V0.denominator)for i,w in V0.numerators.items()}for V0 in W0))for W0 in A])
          else:S,V=even(K[0])
          assert S==K and len(V)==r
          name=p/('x'.join(map(str,K))+f'_m{r}_Q_even_F07{"S" if sparse else ""}-inner-LITA.txt.gz')
          sha=put(name,K,r,iter(V))
       else:
          name=p/('x'.join(map(str,sorted(K)))+f'_m{r}_Q_odd_LITA_successive_defect_fill.txt.gz')
          Q0,V=from_file(name,K);assert Q0==K and len(V)==r
          sha=hashlib.sha256(gzip.open(name,'rb').read()).hexdigest()
       leaves[K]=(V,name.name,sha);return leaves[K]
   expected=sum(r for j,U,K,r in plans);assert tail or expected==W['rank']
   def rows():
      for j,U,K,r in plans:
         b,c=(j+1)%3,(j+2)%3;rot=(j,b,c)
         K=tuple(K);KK=tuple(K[z]for z in rot)
         assert K==tuple(sum(E[i][k]for i in U)if k==c else max(E[i][k]for i in U)for k in range(3))
         A=tuple((u,v,x/T[U[0]][j][0][2])for u,v,x in T[U[0]][j])
         u0=[]
         for t in U:
           q=T[t][j][0][2];B=tuple((u,v,x/q)for u,v,x in T[t][j])
           assert A==B
           u0.append(q)
         sizes_c=[0,*accumulate(E[t][c]for t in U)]
         assert sizes_c[-1]==K[c]
         def phys(V,leg,x,y,w0):
            k=(leg+1)%3
            return tuple(((pref[leg][u]+x)*D[k]+pref[k][v]+y,w0*w)for u,v,w in V if x<widths[leg][u] and y<widths[k][v])
         M0=[ [phys(A,j,x,y,F(1))for x,y in product(range(K[j]),range(K[b]))] ]
         for leg in (b,c):
            k=(leg+1)%3;M=[]
            for x,y in product(range(K[leg]),range(K[k])):
                if leg==b:
                    slot=bisect_right(sizes_c,y)-1;t=U[slot];e=y-sizes_c[slot]
                    M.append(phys(T[t][leg],leg,x,e,F(1))if x<E[t][b]else())
                else:
                    slot=bisect_right(sizes_c,x)-1;t=U[slot];e=x-sizes_c[slot]
                    M.append(phys(T[t][leg],leg,e,y,u0[slot])if y<E[t][j]else())
            M0.append(M)
         assert all(x.denominator==1 for A in M0 for B in A for _,x in B)
         M0=[[tuple((i,int(x))for i,x in B)for B in A]for A in M0];V,name,sha=inner(KK,r)
         active=0
         for w,G in V:
            W0=[None]*3
            for ax,H in enumerate(G):
               B0=defaultdict(int);S=M0[ax]
               for u,x in H:
                   for i,y in S[u]:B0[i]+=x*y
               R0=sorted((u,x)for u,x in B0.items()if x)
               if not R0:break
               g=gcd(*(x for u,x in R0));w*=g;W0[rot[ax]]=[(u,x//g)for u,x in R0]if g!=1 else R0
            if all(W0):active+=1;yield w,W0
         sizes.append(dict(group=U,axis=j,dims=K,effective=KK,active=active,source=name,sha256=sha))
    # No raw rank claim beyond the physically emitted list.
   fn=p/('x'.join(map(str,D))+f'_m{expected}_Q_{label}-ragged-grouped-outer.txt.gz')
   sha=put(fn,D,expected,rows())
   assert sum(x['active']for x in sizes)==expected
   obj=dict(shape=D,source=file,outer_shape=Q,outer_nonzero=len(target0),outer_full=(Q[0]*Q[1]*Q[2])**2,rank=expected,
            widths=widths,cut_leaf_shapes=E,groups=sizes,sha256_uncompressed=sha,artifact=fn.name,time=perf_counter()-tm)
   (p/(fn.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(obj,indent=2)+'\n')
   print({k:v for k,v in obj.items()if k not in ('groups','cut_leaf_shapes')},flush=True)
if __name__=='__main__':
    args=[x for x in sys.argv[1:]if x!='sparse'];sparse='sparse' in sys.argv[1:]
    if args[0]=='uniform':run((),uniform=tuple(map(int,args[1:])),sparse=sparse)
    else:run(tuple(map(int,args[:3])),tuple(map(int,args[3:]))if len(args)>3 else None,sparse=sparse)
