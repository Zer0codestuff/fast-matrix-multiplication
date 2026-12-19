"""Raw-coefficient replay of new exterior, substitution, convex pressure and tight-coupling wins."""
import json,re,math
from fractions import Fraction
from pathlib import Path
from collections import Counter
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a478_coupled_macro_substitution_closure import rank

T=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
def ix(a):
 while a:
  i=(a&-a).bit_length()-1;yield i;a^=1<<i
def coef(B):
 out=set()
 for a,b,c in B:
  out.symmetric_difference_update((i,j,k)for i in ix(a)for j in ix(b)for k in ix(c))
 return out
def localmacro(B):
 return [(a<<(6*i),b<<(9*i)if i<3 else b|(b<<9)|(b<<18),c<<(6*i))for i in range(4)for a,b,c in B]
def flat(B,j):
 C={}
 for t in coef(B):
  a=t[j];u,v=[t[k] for k in range(3)if k!=j]
  C[a]=C.get(a,0)^(1<<(32*u+v))
 return rank(list(C.values()))
def trans(M,j,K):
 d=max((t[j].bit_length()for t in M),default=0)
 F=[q for q in range(1,1<<d)if all((q&k).bit_count()%2==0 for k in K)]
 B=[]
 for q in F:
  z=q
  for w in B:z=min(z,z^w)
  if z:B.append(z);B.sort(reverse=True)
 F=B
 Y=[]
 for t in M:
  u=list(t);u[j]=sum(((u[j]&q).bit_count()%2)<<i for i,q in enumerate(F));Y.append(tuple(u))
 return Y
def comp(v,F):
 return sum(((v&w).bit_count()%2)<<i for i,w in enumerate(F))
def evalrank(B,j,q):
 C={}
 for (u,v,w) in B:
  t=[u,v,w];a,b=[i for i in range(3)if i!=j]
  if not (t[j]&q).bit_count()%2:continue
  for x in ix(t[a]):C[x]=C.get(x,0)^t[b]
 return rank(list(C.values()))
def matched(S,V,p):
 n=len(S)
 for axis in range(3):
  basis={}
  for i,t in enumerate(S):
   x=t[axis];y=V[p[i]][axis]
   while x:
    z=x.bit_length()-1
    if z not in basis:basis[z]=(x,y);break
    e,f=basis[z];x^=e;y^=f
   else:
    if y:return False
  if len(basis)!=rank([t[axis]for t in V]):return False
 return True
def koz(M,j,c,p,d):
 ax=[i for i in range(3)if i!=j];X=[i for i in range(1<<c)if i.bit_count()==p];Y=[i for i in range(1<<c)if i.bit_count()==p+1];Yi={y:i for i,y in enumerate(Y)}
 R={}
 for t in M:
  u,b,w=t[ax[0]],t[j],t[ax[1]]
  for q in X:
   for s in ix(b&~q):
    row=Yi[q|(1<<s)]
    for i in ix(u):
     k=(q,i);R[k]=R.get(k,0)^(w<<(d[ax[1]]*row))
 return rank(list(R.values()))

if __name__=='__main__':
 Q=json.load(open('FMM-A645-native-eight-from-complete-seven.json'))
 R0=json.load(open('FMM-A646-native-eight-heterogeneous-exterior-census.json'))
 S=json.load(open('FMM-A648-native-eight-exact-modal-slice-pressure.json'))
 U=json.load(open('FMM-A649-native-eight-nonnative-support-quotients.json'))
 V=json.load(open('FMM-A652-native-eight-tight-shared-hall-and-audit.json'))
 F={}
 C=set()
 for I,M,E in Q['records']:
  if len(I)==8 and E[0]>=32:C.add(tuple(I))
 F['base']=len(C);print('BASE',len(C),flush=True)
 
 for x in U['closed']:
  I=x['subset'];P=[tuple(T[j])for j in I];R=x['result'];a=R['axis'];K=R['kernel'];L=list(map(tuple,R['projected_terms']));X=trans(P+L,a,K);m=len(P);A=X[:m];B=X[m:]
  assert coef(A)==coef(B)
  F1=localmacro(P)
  dims=[max((t[i].bit_length()for t in A),default=0)for i in range(3)]
  # The quotient coordinates above can be redundant; compact raw modes before macro expansion.
  from fmm_a478_coupled_macro_substitution_closure import compact
  L1=[compact([t[j]for t in A])for j in range(3)]
  Q1=list(zip(*(x for d,x in L1)))
  F2=localmacro(Q1)
  g=max(flat(F1,b)-flat(F2,b)for b in range(3)if b!=a)
  assert g==R['gain'] and len(L)*4+g>=32
  J,Pm=R['known_leaf'];assert len(J)==len(L)and matched(L,[T[j]for j in J],Pm)
  C.add(tuple(I))
 F['nonnative_quotients_unique']=len(C);print('QUOTIENT',len(U['closed']),len(C),flush=True)
 
 for x in R0['classes']:
  if x['bound']<32:continue
  d,Z,M=makemacro(T,x['rep']);dm=[4*d[0],3*d[1],4*d[2]];P=x['certificate'];j=P['axis'];c=P['compressed'];p=P['exterior'];m=math.comb(c-1,p)
  M=[tuple(comp(v,P['projection'])if a==j else v for a,v in enumerate(t))for t in M]
  r=koz(M,j,c,p,dm);assert r==P['matrix_rank'] and r>31*m
  for I,Fm in x['members']:
   assert matched([T[k]for k in I],[T[k]for k in x['rep']],Fm)
   C.add(tuple(I))
 F['through_exterior_unique']=len(C);print('EXTERIOR',R0['closed'],len(C),flush=True)
 
 for J in S:
  E=J['results'][1]
  if E['optimum']!='8':continue
  d,Z,M=makemacro(T,J['rep']);Y=[(int(u),Fraction(w))for u,w in E['dual'].items()];n=d[1]
  assert max(sum(w for q,w in Y if (q&v).bit_count()%2)for v in range(1<<n))<=1
  sc=sum(w*evalrank(M,1,q|(q<<n)|(q<<(2*n)))for q,w in Y);assert sc==32
  for I,X in J['members']:
   assert matched([T[k]for k in I],[T[k]for k in J['rep']],X)
   C.add(tuple(I))
 F['through_shared_pressure_unique']=len(C);print('SHARED',len(C),flush=True)
 
 for l in open('FMM-A650-native-eight-private-slice-gluing.log'):
  if not l.startswith('RESULT '):continue
  i,a,k,pool,trials,score,ceil,*m=map(int,l.split()[1:])
  if score<=ceil:continue
  J=S[i];d,Z,M=makemacro(T,J['rep']); assert ceil==31*(1<<(k-1))
  R=[]
  for q in range(1,1<<k):
   w=0
   for u in range(4):
    z=0
    for v in range(k):
     if q>>v&1:z^=m[u*k+v]
    w|=z<<(d[a]*u)
   R.append(evalrank(M,a,w))
  assert sum(R)==score
  for I,X in J['members']:
   assert matched([T[k]for k in I],[T[k]for k in J['rep']],X)
   C.add(tuple(I))
 F['through_private_gluing_unique']=len(C);print('PRIVATE',len(C),flush=True)
 
 for v in V:
  if not v['closure_span'] and not v['hall_violations']:continue
  J=S[v['case']]
  for I,X in J['members']:
   assert matched([T[k]for k in I],[T[k]for k in J['rep']],X)
   C.add(tuple(I))
 F['through_tight_incidence_unique']=len(C);print('TIGHT',len(C),flush=True)
 I8={tuple(I)for I,M,E in Q['records']if len(I)==8}; assert C<=I8
 open('FMM-A653-native-eight-independent-aggregate.json','x').write(json.dumps(dict(stages=F,certified=len(C),unresolved=[list(r)for r in sorted(I8-C)]),indent=2)+'\n')
