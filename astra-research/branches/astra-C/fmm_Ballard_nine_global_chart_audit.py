from fractions import Fraction
from itertools import product,combinations
from math import comb,lcm
from pathlib import Path
from sympy import Matrix,Poly,QQ,groebner,symbols,Rational
from sympy.polys.rings import ring
from fmm_ballard_standard_cyclic_two_fixed import seed
import json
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

raw=json.loads(Path('C-FMM-356-Ballard-nine-global-quotient.json').read_text())
S=json.loads(Path('C-FMM-355-Ballard-nine-verified-coverage.json').read_text())
O=[]
for ix,rr in raw.items():
 for rec in rr:
    if 'closed' not in rec:continue
    ids=rec['ids'];assert ids==S['case_ids'][ix]
    T,sh=rebuild(rec);K=rec['K'];k=len(K)
    direct=rec['closed']=='direct_unit'
    V0=[i for i in range(sh[0]) if i not in K]
    x=symbols('a:'+str(len(V0)*k));eq={}
    used=set(rec.get('equations',[]))
    for ch in rec['charts']:
       V=ch['V'];p=ch['p'];cap=(len(ids)-1-k)*comb(len(V)-1,p)+1
       assert ch['limit']==cap
       n,E,G,g=chart(T,sh,K,V,p,ch['ops'])
       assert n==ch['n']
       if direct:
          assert n>=cap;continue
       y=[x[V0.index(v)*k+t] for v in V for t in range(k)]
       sub=dict(zip([z.as_expr() for z in g],y))
       for f,(ind,cs) in ch['equations'].items():
          if f not in used:continue
          if len(ind)==2:u=E[ind[0],ind[1]]
          else:
             i,j,k0,l=ind
             u=E.get((i,l),G.zero)*E.get((j,k0),G.zero)-E.get((i,k0),G.zero)*E.get((j,l),G.zero)
          assert len(ind)//2==cap-n
          expr=(u/G(QQ(cs))).as_expr().xreplace(sub)
          assert Poly(f,*x,domain='QQ')==Poly(expr,*x,domain='QQ')
          eq[f]=expr
    if not direct:
       assert set(eq)==used
       gg=list(groebner([eq[f] for f in rec['equations']],*x,domain='QQ',order='grevlex'))
       assert list(map(str,gg))==rec['groebner']
       if rec['closed']=='unit_global':
          assert gg==[1]
       else:
          assert rec['closed']=='forced_global'
          Vd={}
          while len(Vd)<len(x):
             update=len(Vd)
             for u in x:
                if u in Vd:continue
                un=[]
                for h in gg:
                   z=h.subs(Vd).expand()
                   if z.free_symbols=={u}:un.append(Poly(z,u,domain='QQ'))
                if not un:continue
                h=un[0]
                for z in un[1:]:h=h.gcd(z)
                h=h.sqf_part()
                if h.degree()==1:Vd[u]=-h.nth(0)/h.nth(1)
             assert len(Vd)>update
          val=[Vd[u] for u in x]
          assert list(map(str,val))==rec['values'] and all(h.subs(Vd)==0 for h in gg)
          den=lcm(*(q.q for q in val))
          qq=(len(V0),sh[1],sh[2]);ss=rec['second'];m=ss['mode']
          P={}
          for u in product(*map(range,qq)):
             i,j,l=u;P[u]=den*(T[V0[i],j,l]-sum(val[i*k+t]*T[q,j,l] for t,q in enumerate(K)))
          rot=tuple(qq[(m+t)%3] for t in range(3))
          if ss['kind']=='flattening':
             j=ss['index'];R=Matrix([[P[tuple(v0[(t-m)%3] for t in range(3))] for v in product(*(range(rot[t]) for t in range(3) if t!=j)) for v0 in [v[:j]+(i,)+v[j:]]] for i in range(rot[j])])
             assert R.rank()==ss['rank'] and ss['rank']>len(ids)-1-k
          else:
             Q=ss['concise'];nh=tuple(map(len,Q))
             H={u:P[tuple(Q[(t-m)%3][u[(t-m)%3]] for t in range(3))] for u in product(*map(range,nh))}
             concise(H,nh)
             K2,V2,p2=ss['K'],ss['V'],ss['p'];target=(len(ids)-1-k-len(K2))*comb(len(V2)-1,p2)+1
             n2,*_=chart(H,nh,K2,V2,p2,ss['ops'])
             assert n2==ss['rank'] and target==ss['threshold'] and n2>=target
    res=dict(case=int(ix),ids=ids,proved=rec['closed'])
    print(res,flush=True);O.append(res)
    break
Path('C-FMM-360-Ballard-nine-global-quotient-audit.json').write_text(json.dumps(O,indent=2))
