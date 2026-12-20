"""Balanced physical term scales and exact virtual-channel normalization for the 950 leaf."""
from collections import Counter,defaultdict
from itertools import product,permutations
from fractions import Fraction
from flint import fmpq
import json,time,sys
from F309_factor_map_kronecker_channels_cse import build,simple_cost
from F311_native_factor_channel_cse import compile_native
from F258_stock_arithmetic_exact_beam import get
from F206_rational_pencil_arithmetic_optimizer import arith
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack,permute
from F175_r45_independent_receiver_atlas import p

def frames(T,policy):
   Q=[[],[],[]];S=[]
   for X in T:
      A=[Counter(abs(w)for w in V if w)for V in X]
      if policy==0:
         a=next(iter(A[0]))*0+1
         As=Counter(A[1])
         for w,k in A[2].items():As[1/w]+=k
         b=1/max(As,key=lambda x:(As[x],x==1,-x))
      else:
         Ah=[set(V)|{fmpq(1)}for V in A];menu=set()
         for j,k in ((0,1),(0,2),(1,2)):
            for a0,b0 in product(Ah[j],Ah[k]):
               K=[None]*3;K[j]=1/a0;K[k]=1/b0;K[3-j-k]=a0*b0;menu.add(tuple(K))
         def scalar(c):
            z=0
            for V,v in zip(A,c,strict=True):
               for w,n in V.items():
                  y=w*v
                  if y!=1:z+=(1 if y==2 and policy!=2 else (2 if policy==2 else 1))*n
            soft=sum(abs(int(v.numerator)).bit_length()+int(v.denominator).bit_length()for v in c)
            if policy==2:
               # Prefer distributing powers close to a normalizable sign and no constants on A.
               return z,-A[0].get(1/c[0],0),soft,c
            if policy==3:
               return -A[0].get(1/c[0],0),z,soft,c
            return z,soft,c
         a,b,c=min(menu,key=scalar);assert a*b*c==1
      c=1/(a*b);S.append((a,b,c))
      for j,(V,u)in enumerate(zip(X,(a,b,c),strict=True)):
         Q[j].append(tuple((i,w*u)for i,w in enumerate(V)if w))
   return Q,S

def normalize(V,Z,how):
    n=len(V);L=[Counter()for _ in range(n)]
    for U in Z:
       for j,w in U:L[j][abs(w)]+=1
    C=[]
    for j,U in enumerate(L):
       if not how:
          t=fmpq(1)
       elif how==1:
          t=max(U,key=lambda x:(U[x],x==1,-x))
       elif how==2:
          t=max(U,key=lambda x:(U[x]+U.get(x*2,0),x==1,-x))
       else:
          t=max(U,key=lambda x:(U[x],x==1,-x))
          if U[t]<3 or U[t]<=U.get(1,0)+1:t=fmpq(1)
       C.append(t)
    V1=[tuple((i,w*s)for i,w in L)for L,s in zip(V,C,strict=True)]
    V2=[tuple((j,w/C[j])for j,w in L)for L in Z]
    for A,B in zip(Z,V2,strict=True):
       assert all(i==j and w==z*C[j]for (i,w),(j,z)in zip(A,B,strict=True))
    return V1,V2,C

def run(name,policy):
   tt=time.perf_counter();q,T=get(name);W=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in R))for R in T]
   q,W=pack(q,W);q,W=permute((q,W),(0,2,1));assert q==(6,24,11)
   T=[[V.entries()for V in U]for U in unpack(q,W)];D=[q[i]*q[(i+1)%3]for i in range(3)];n=len(T)
   U,S0=frames(T,policy)
   menu=[[(3,6,1),(3,4,1),(3,3,1)],[(6,3,0),(6,2,0),(6,3,1)],
         [(1,3,0),(3,3,0),(6,3,0)]]
   R=[]
   for j,L in enumerate(U):
      d0=(q[j],q[(j+1)%3]);direct=compile_native(L,D[j],0)
      base=dict(inn=None,style=0,mode=0,adds=direct['adds']+(n-D[j]if j==2 else 0),scales=direct['scales'],tapes=[direct])
      print('policy',policy,'leg',j,'direct',base['adds'],base['scales'],time.perf_counter()-tt,flush=True)
      G=[]
      for a,b,st in menu[j]:
         X,Y=build(L,d0,(a,b),st)
         Q=[]
         for v in range(4):
            Z,H,C=normalize(X,Y,v)
            # Phase-two labels are exact under either internal scaling realization.
            for tag in ([0] if not v else [0,1]):
               A1,B1=(Z,H) if tag==0 else (X,H)
               G.append((a,b,st,v,tag,A1,B1,C))
      G.sort(key=lambda t:sum(simple_cost(t[5],D[j]))+sum(simple_cost(t[6],len(t[5]))))
      opts=[]
      for a,b,st,v,tag,A0,B0,C in G:
         F=compile_native(A0,D[j],0);S1=compile_native(B0,len(A0),0)
         if tag:
            # One explicit virtual-channel scalar after first stage is equivalent
            # to its coefficient-matrix row normalisation.
            plus=sum(x==2 for x in C);scale=sum(x not in (1,2)for x in C)
         else:plus=scale=0
         d=F['adds']+S1['adds']+plus+(n-D[j]if j==2 else 0);s=F['scales']+S1['scales']+scale
         rec=dict(inn=(a,b),style=st,normalization=v,mode=tag,adds=d,scales=s,tapes=[F,S1],virtual_scale=[]if not tag else list(map(str,C)))
         opts.append(rec);print('leg',j,(a,b,st,v,tag),d,s,'base',base['adds'],base['scales'],time.perf_counter()-tt,flush=True)
      best=min(opts+[base],key=lambda t:(t['adds']+t['scales'],t['scales'],t['adds']))
      R.append(dict(leg=j,chosen=best,baseline=base,other_layouts=[{a:b for a,b in u.items()if a not in ('tapes','virtual_scale')}for u in opts]))
      out=dict(archive=name,shape=q,products=n,policy=policy,term_scalings=[list(map(str,V))for V in S0],directions=R,
         adds=sum(U['chosen']['adds']for U in R),scales=sum(U['chosen']['scales']for U in R),
         seconds=time.perf_counter()-tt,scope='Each term-scale triple has product one, preserving exact source tensor. Each composed sparse factor linear row replayed over Q; virtual scaling pushed through exact maps explicitly. Matched native budget by layout. Do not mix per-leg policies without applying inverse term weights.')
      (p/f'F313-R950-BALANCED-BLOCK-ARITHMETIC-{policy}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
   print({a:b for a,b in out.items()if a not in ['directions','term_scalings']},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
