"""Infinite characteristic-zero shift families blocked by the seven-term core split."""
import collections,itertools,json,math
from fractions import Fraction as Q
import sympy as sp
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A787-unrestricted-active-14-rank.json'))['component']
C=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))
D=[49,63,63]
piv=[]
for k in 'uvw':
 _,J=sp.Matrix([O[k][i]for i in I]).rref();piv.append(J)
A=[sp.Matrix([sp.Rational(x)for x in q])for q in C['outer_v_factors']]
B=[sp.Matrix([sp.Rational(x)for x in q])for q in C['outer_w_factors']]
V0=sp.Matrix(C['inner_v_basis']).applyfunc(sp.Rational)
P=sp.Matrix(C['high_rank_compression_coefficients']).applyfunc(sp.Rational)
H=sp.Matrix(C['high_rank_compression_coefficients']+C['rankone_coefficients']).applyfunc(sp.Rational)
assert H.det()==-4
L=[]
for w in P.tolist():
 W=sp.zeros(9,8)
 for i in I:
  t=[sp.Matrix([O[k][i][j]for j in piv[z]])for z,k in enumerate('uvw')]
  W+=(sp.Matrix([w]).dot(t[0]))*t[1]*t[2].T
 L.append(V0.gauss_jordan_solve(W)[0])
assert sp.Matrix.vstack(*L).rank()==8
R0=[]
for J in C['choices']:
 j=J['drop'];V=sp.Matrix.hstack(V0,*[a for i,a in enumerate(A)if i!=j])
 PiV=V.inv()[:3,:]
 # Nullspace of the killed W direction row (7 independent output coordinates).
 PiW=sp.Matrix.hstack(*B[j].T.nullspace()).T
 assert PiW.rank()==7 and PiW*B[j]==sp.zeros(7,1)
 Q0=[Y*PiW.T for Y in L];W0=sp.Matrix.vstack(*Q0);assert W0.rank()==7
 R0.append((j,PiV,PiW,W0))
def srow(X,J):return sp.Matrix([sp.Rational(X[i])for i in J])
def obstruction(k,a,b):
 V={k[0]:srow(a,piv[k[0]]),k[1]:srow(b,piv[k[1]])}
 assert all(any(v)for v in V.values())
 d=next(i for i in range(3)if i not in V)
 b=V.get(1);c=V.get(2)
 # The span of outer V-W dyads has no rank-one lines except its seven axes,
 # since both univariate lists are independent. If one known factor is
 # not along an outer line, every shift that has that factor stays outside.
 x=H*V[0] if 0 in V else None
 a_safe=x is not None and not any(x[4:])
 vi=[i for i,p in enumerate(A)if b is not None and sp.Matrix.hstack(b,p).rank()==1]
 wi=[i for i,p in enumerate(B)if c is not None and sp.Matrix.hstack(c,p).rank()==1]
 v_safe=b is not None and (not vi or (x is not None and not x[4+vi[0]]))
 w_safe=c is not None and (not wi or (x is not None and not x[4+wi[0]]))
 exception=None
 if not(v_safe or w_safe or a_safe):
  if x is None:return None
  if vi:
   j=vi[0];k=next(k for k,y in enumerate(A[j])if y);scale=b[k]/A[j][k]
   exception=dict(shift_axis=d,compact_shift=list(-B[j]/(scale*x[4+j])),outer_index=j)
  elif wi:
   j=wi[0];k=next(k for k,y in enumerate(B[j])if y);scale=c[k]/B[j][k]
   exception=dict(shift_axis=d,compact_shift=list(-A[j]/(scale*x[4+j])),outer_index=j)
  else:return None
 for j,PiV,PiW,W0 in R0:
  if b is not None and not any(PiV*b):return dict(rank7_output=j,reason='contact killed in V',outer_flatten_safe=[v_safe,w_safe,a_safe],exception=exception)
  if c is not None and not any(PiW*c):return dict(rank7_output=j,reason='contact killed in W',outer_flatten_safe=[v_safe,w_safe,a_safe],exception=exception)
  if b is None:continue
  b0=PiV*b;R=sp.zeros(12,4)
  for i in range(4):R[3*i:3*i+3,i]=b0
  if W0.row_join(R).rank()==11:
   return dict(rank7_output=j,reason='paired line disjoint from inner rowspace',
               outer_flatten_safe=[v_safe,w_safe,a_safe],inner_pair_rank=7,paired_line_extension_rank=11,exception=exception)
 return None
def physical(x,k):
 return sp.Matrix([sp.Rational(y)for y in O['uvw'[k]][x]])
B0=[sp.Matrix.hstack(*sp.Matrix([O[k][i]for i in I]).T.columnspace())for k in 'uvw']
N=[sp.Matrix.hstack(*M.T.nullspace()).T for M in B0]
def colrank(L,k):
 return sp.Matrix.hstack(*L).rank() if L else 0
def miss(L,k):
 return not L or colrank([N[k]*v for v in L],k)==colrank(L,k)
def cons(S):
 V=[[physical(i,k)for i in S]for k in range(3)]
 h=len(S);out={}
 for b in range(3):
  B=sp.Matrix.hstack(*V[b]);Z=(N[b]*B).nullspace()
  if len(Z)!=1:continue
  z=Z[0];b0=B*z
  if not any(b0):continue
  J=[i for i in range(h)if z[i]]
  for a in range(3):
   if a==b:continue
   c=3-a-b;C0=sp.Matrix.hstack(*V[c])
   for scales in itertools.product([1,-1,2,-2,Q(1,2),Q(-1,2)],repeat=len(J)-1):
    g={J[0]:sp.Rational(1),**{i:sp.Rational(t)for i,t in zip(J[1:],scales)}}
    t=sp.Matrix([z[i]/g[i]if i in g else 0 for i in range(h)]).T
    X=N[c]*C0
    for E in range(1<<h):
     if any(not(E>>j&1)for j in J):continue
     j0=[j for j in range(h)if E>>j&1];U0=X[:,j0];T0=t[:,j0]
     if U0.col_join(T0).rank()!=U0.rank():continue
     Y=[v for j,v in enumerate(V[c])if E>>j&1]
     if not miss(Y,c):continue
     X0=[v for j,v in enumerate(V[a])if not(E>>j&1)]
     X0.extend(V[a][i]-g[i]*V[a][J[0]]for i in J[1:])
     if not miss(X0,a):continue
     ref=V[a][J[0]]
     N0=N[a]*ref
     if X0:
      R=sp.Matrix.hstack(*X0);G=N[a]*R
     else:R=sp.zeros(D[a],0);G=sp.zeros(N[a].rows,0)
     if G.row_join(N0).rank()>G.rank():AA=B0[a].columnspace()
     elif not X0:AA=[ref]
     else:
      x=G.gauss_jordan_solve(N0)[0];x=x.subs({v:0 for v in x.free_symbols})
      AA=[ref-R*x]
     for a1 in AA:
      if not any(a1):continue
      k=tuple(sorted([a,b]));V0={a:a1,b:b0}
      a2,b2=[V0[u]for u in k];key=(k,tuple(a2),tuple(b2))
      if key in out:continue
      why=obstruction(k,a2,b2)
      out[key]=dict(helper_relation=list(z),C_kill=[S[i]for i in range(h)if E>>i&1],
        constant_axes=k,contact=[list(a2),list(b2)],proof=why)
 return list(out.values())
data=json.load(open('FMM-A851-rational-helper-additivity.json'))['result']['3']['open']
out=[]
for S in data:
 W=cons(S)
 n=sum(v['proof']is not None and v['proof']['exception'] is None for v in W)
 print(S,'fixed contact candidates',len(W),'Q obstruction',n,'modes',collections.Counter(tuple(v['constant_axes'])for v in W),flush=True)
 out.append(dict(helpers=S,candidates=W,closed=bool(n)))
with open('FMM-A854-rational-shift-contact-one-exception.json','x')as file:
 json.dump(dict(results=out),file,indent=2,default=str);file.write('\n')
