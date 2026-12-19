"""Rebuild first/second substitution charts and replay exact unit operations."""
from fractions import Fraction
from itertools import product,combinations
from math import comb,lcm
from pathlib import Path
from sympy import Matrix,Poly,QQ, groebner, symbols, Rational
from sympy.polys.rings import ring
from fmm_ballard_standard_cyclic_two_fixed import seed
import json,argparse
P=argparse.ArgumentParser(); P.add_argument('--first',required=True); P.add_argument('--second',required=True); P.add_argument('--out',required=True); P.add_argument('--first-id',type=int,required=True); a0=P.parse_args()
F,U=seed()
terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
def rebuild(rec):
 ids,m=rec['ids'],rec['mode'];D=[Matrix(b) for b in rec['basis']];W=[]
 for j in range(3):
    E=Matrix([terms[t][(j+m)%3] for t in ids]).T
    pos=list(D[j].T.rref()[1]);Q=D[j][pos,:].inv()*E[pos,:]
    assert D[j]*Q==E
    W.append(Q*lcm(*(v.q for v in Q)))
 shape=tuple(q.rows for q in W)
 T={u:sum(W[0][u[0],j]*W[1][u[1],j]*W[2][u[2],j] for j in range(len(ids))) for u in product(*map(range,shape))}
 concise(T,shape)
 return T,shape

def concise(T,shape):
 for m in range(3):
    coords=list(product(*(range(shape[j]) for j in range(3) if j!=m)))
    M=Matrix([[T[v[:m]+(u,)+v[m:]] for v in coords] for u in range(shape[m])])
    assert M.rank()==shape[m]

def chart(T,shape,K,V,p,ops):
 n,b,c=shape;d=len(V);k=len(K)
 assert set(K).isdisjoint(V) and max(K+V)<n
 G,*x=ring(','.join('a'+str(i) for i in range(max(k*d,1))),QQ)
 C=list(combinations(range(d),p));D=list(combinations(range(d),p+1));A={}
 for ss,J in enumerate(D):
  for tt,I in enumerate(C):
   if not set(I)<=set(J):continue
   l=next(t for t in J if t not in I);sgn=(-1)**sum(t<l for t in I)
   for i,j in product(range(c),range(b)):
    v=G(T[V[l],j,i])
    for h,z in enumerate(K):
       v-=T[z,j,i]*x[l*k+h]
    if v:A[ss*c+i,tt*b+j]=sgn*v
 rr=set(range(len(D)*c));cc=set(range(len(C)*b));z_count=0
 for a,i,j,sv in ops:
    v=G(QQ(str(sv)))
    assert v
    if a=='r':
       assert i in rr and j in rr and i!=j
       for q in cc:
          w=A.get((i,q),G.zero)-v*A.get((j,q),G.zero)
          if w:A[i,q]=w
          else:A.pop((i,q),None)
    elif a=='c':
       assert i in cc and j in cc and i!=j
       for q in rr:
          w=A.get((q,i),G.zero)-v*A.get((q,j),G.zero)
          if w:A[q,i]=w
          else:A.pop((q,i),None)
    else:
       assert a=='p' and i in rr and j in cc and A[i,j]==v,(a,i,j,v,A.get((i,j)))
       left={u:A[u,j] for u in rr-{i} if A.get((u,j))};right={t:A[i,t] for t in cc-{j} if A.get((i,t))}
       for u,t in product(left,right):
          w=A.get((u,t),G.zero)-left[u]*right[t]/v
          if w:A[u,t]=w
          else:A.pop((u,t),None)
       rr.remove(i);cc.remove(j);z_count+=1
       for u in left:A.pop((u,j))
       for t in right:A.pop((i,t))
       A.pop((i,j))
 return z_count,A,G,x

raw278={}
raw285=json.loads(Path(a0.first).read_text())
raw299=json.loads(Path(a0.second).read_text())
O=[]
for a,raw in [(278,raw278),(a0.first_id,raw285)]:
 for ix,q in raw.items():
  for rec in q:
    if 'unit_certificate' not in rec:continue
    T,sh=rebuild(rec)
    K,V=(rec['K'],rec['V']) if a==278 else (rec['chart'],rec['kept'])
    p=rec.get('p',(len(V)-1)//2)
    lim=(len(rec['ids'])-1-len(K))*comb(len(V)-1,p)+1
    n,E,G,g=chart(T,sh,K,V,p,rec['unit_certificate'])
    z=dict(ids=rec['ids'],case=int(ix),source=a,initial_steps=n,threshold=lim)
    if n>=lim:
       z['proved']='unit';O.append(z);print(z,flush=True);continue
    x=symbols('a:'+str(len(K)*len(V)))
    es=[]
    for f,(ind,cs) in rec['minor_equations'].items():
       if len(ind)==2:u=E[ind[0],ind[1]]
       else:
          assert len(ind)==4
          i,j,k,l=ind
          u=E.get((i,l),G.zero)*E.get((j,k),G.zero)-E.get((i,k),G.zero)*E.get((j,l),G.zero)
       assert len(ind)//2==lim-n
       expr=(u/G(QQ(cs))).as_expr()
       assert Poly(f,*x,domain='QQ')==Poly(expr,*x,domain='QQ')
       es.append(expr)
    gg=list(groebner(es,*x,domain='QQ'))
    assert list(map(str,gg))==rec['groebner']
    if gg==[1]:
       z['proved']='unit_ideal';O.append(z);print(z,flush=True);continue
    if 'forced_value' in rec:
       Vd={}
       while len(Vd)<len(x):
          prev=len(Vd)
          for u in x:
             if u in Vd:continue
             un=[]
             for h0 in gg:
                t=h0.subs(Vd).expand()
                if t.free_symbols=={u}:un.append(Poly(t,u,domain='QQ'))
             if not un:continue
             h1=un[0]
             for jj in un[1:]:h1=h1.gcd(jj)
             h1=h1.sqf_part()
             if h1.degree()==1:Vd[u]=-h1.nth(0)/h1.nth(1)
          assert len(Vd)>prev
       val=Matrix([Vd[u] for u in x])
       assert list(map(str,val))==rec['forced_value']
    else:
       A=Matrix([[Poly(f,*x).coeff_monomial(u) for u in x] for f in gg])
       b=Matrix([-Poly(f,*x).coeff_monomial(1) for f in gg])
       val=A.inv()*b
    assert all(f.subs(dict(zip(x,val)))==0 for f in gg)
    ss=next((w for w in raw299.get(ix,[]) if 'pivot_ops' in w),None)
    if ss:
       assert list(map(str,val))==ss['first_projected_value']
       den=lcm(*(q.q for q in val))
       P={(i,j,k):den*(T[V[i],j,k]-sum(val[i*len(K)+l]*T[q,j,k] for l,q in enumerate(K))) for i,j,k in product(range(len(V)),range(sh[1]),range(sh[2]))}
       sb=(len(V),*sh[1:]);m=ss['mode']
       tr=ss['transforms'];nh=tuple(len(w) for w in tr)
       assert tuple(ss['nc'])==nh
       H={}
       for u in product(*map(range,nh)):
          z0=0
          for v in product(*(range(sb[(m+j)%3]) for j in range(3))):
             v0=tuple(v[(j-m)%3] for j in range(3))
             z0+=tr[0][u[0]][v[0]]*tr[1][u[1]][v[1]]*tr[2][u[2]][v[2]]*P[v0]
          H[u]=z0
       concise(H,nh)
       K2,V2,p2=ss['chart'],ss['kept'],ss['p']
       bound=(len(rec['ids'])-1-len(K)-len(K2))*comb(len(V2)-1,p2)+1
       assert bound==ss['target']
       n2,*_=chart(H,nh,K2,V2,p2,ss['pivot_ops']);assert n2>=bound
       z.update(proved='forced_second',second_steps=n2,second_threshold=bound)
    else:z['proved']='forced_only'
    O.append(z);print(z,flush=True)
Path(a0.out).write_text(json.dumps(O,indent=2))
