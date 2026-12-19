"""Find exact rank-one-line deformations and new cross-term proportionalities from a lifted tangent basis."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
from fractions import Fraction
import json,time,sys
from flint import fmpq,fmpq_poly,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def dot(a,b,z):
   s=dict(a)
   for i,x in b.items():s[i]=s.get(i,fmpq(0))+z*x
   return {i:x for i,x in s.items()if x}
def norm(a):
   if not a:return ()
   w=a[min(a)];return tuple(sorted((i,x/w)for i,x in a.items()))
def line(T,D):
   H=defaultdict(fmpq);G=defaultdict(fmpq)
   for g,A in D.items():
      B=T[g]
      for i,j in combinations(range(3),2):
         F=B[:];F[i]=A[i];F[j]=A[j]
         if all(F):
           for (x,a),(y,b),(z,c)in product(*[u.items()for u in F]):H[x,y,z]+=a*b*c
      if all(A):
         for (x,a),(y,b),(z,c)in product(*[u.items()for u in A]):G[x,y,z]+=a*b*c
   return not any(H.values()) and not any(G.values())
def roots(a,b,c,d):
   I=sorted(set(a)|set(b)|set(c)|set(d));K0=None
   for i,j in combinations(I,2):
     x,y,z,t=a.get(i,0),b.get(i,0),c.get(i,0),d.get(i,0)
     X,Y,Z,T=a.get(j,0),b.get(j,0),c.get(j,0),d.get(j,0)
     F=fmpq_poly([x*Z-X*z,x*T+y*Z-X*t-Y*z,y*T-Y*t])
     if not F:continue
     K0=F if K0 is None else K0.gcd(F)
     if K0.degree()<=0:return []
   return [z for z,_ in K0.roots() if z]if K0 is not None else []
def run(path,max_deformations):
   J=json.loads(Path(path).read_text());q=tuple(J['shape']);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(f);R=unpack(q,V)
   T=[[{i:w for i,w in enumerate(A.entries())if w}for A in S]for S in R]
   d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);O=[0,d[0],d[0]+d[1],n0]
   D=[];ct=Counter();tt=time.perf_counter();seen=set()
   for h,A in enumerate(J['tangent']):
      C0={}
      for i,w in A:
         t,j=divmod(i,n0);k=max(k for k in range(3)if O[k]<=j);C0.setdefault(t,[{},{},{}])[k][j-O[k]]=fmpq(w)
      if len(C0)<2:continue
      ct['nontrivial']+=1
      if not line(T,C0):continue
      ct['exact_line']+=1
      for k in range(3):
         up={j for j in C0 if C0[j][k]}
         for i in sorted(up):
          a,b=T[i][k],C0[i][k]
          for j in range(n):
             if i==j or j<i and j in up:continue
             c,e=T[j][k],C0[j][k]if j in C0 else {}
             if norm(a)==norm(c):continue
             for z in roots(a,b,c,e):
                aa,bb=dot(a,b,z),dot(c,e,z);u,v=norm(aa),norm(bb)
                if not u or u!=v:continue
                N=[T0 if j not in C0 else [dot(x,y,z)for x,y in zip(T0,C0[j],strict=True)]for j,T0 in enumerate(T)]
                sig=tuple(tuple(sorted(Counter(Counter(norm(S[i])for S in N).values()).items()))for i in range(3))
                if (sig,k,i,j)in seen:continue
                seen.add((sig,k,i,j));ct['verified_new_proportional']+=1
                H=[(Fraction(1),tuple({u:Fraction(str(w))for u,w in V.items()}for V in S))for S in N if all(S)]
                X,Z=pack(q,H);assert check_q(X,unpack(X,Z))
                z0=dict(tangent_direction=h,parameter=str(z),leg=k,terms=[i,j],base=63,products=len(Z),group_hist=sig)
                if len(D)<max_deformations or len(Z)<63:
                   a=f'3x3x9_m{len(Z)}_Q_F195-tangent-line-{h}-{k}-{i}-{j}.txt.gz';z0['file']=a;z0['raw_sha']=put(p/a,X,len(Z),iter(Z))
                D.append(z0);print(z0,flush=True)
   (p/'F195-3x3x9-EXACT-TANGENT-LINE-PROPORTIONALITY.json').write_text(json.dumps(dict(records=D,source=J['source'],stats=ct,seconds=time.perf_counter()-tt,scope='Individual lifted exact tangent basis columns only; higher-order quadratic and cubic coefficients independently exact zero before proportionality root scan. Verified physical decomposition if emitted.'),indent=2)+chr(10));print('final',ct,len(D),time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 12)
