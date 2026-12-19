"""Constructive exact low-rank slice assembly: sharing one or two rank-one corrections."""
from pathlib import Path
src=Path('fmm_Ballard_nine_locus_cover.py').read_text();src=src[src.index('from pathlib'):src.index('def attempt(')].replace("P.add_argument('--out',required=True);P.add_argument('--only',default='*');a=P.parse_args()","")
exec(src)
from math import gcd,lcm
from itertools import combinations
def normalize(v):
   w=next((x for x in v if x),None)
   return tuple(Rational(x,w) for x in v) if w else None
def points(Z,radius=1):
 return sorted({v for z in Z for a in product(range(-radius,radius+1),repeat=len(z)) for v in [normalize(list(Matrix([a])*Matrix(z)))] if v},key=lambda p:(sum(x!=0 for x in p),sum(abs(x) for x in p),p))
def r1_factor(M):
 if M.rank()!=1:return
 j=next(j for j in range(M.cols) if M[:,j]!=Matrix.zeros(M.rows,1));L=M[:,j];i=next(i for i,v in enumerate(L) if v)
 return L,M[i,:]/L[i]
def minus(M,R,ind):
 (i,j),(k,l)=ind
 a=M[i,k]*M[j,l]-M[i,l]*M[j,k]
 b=R[i,k]*M[j,l]+M[i,k]*R[j,l]-R[i,l]*M[j,k]-M[i,l]*R[j,k]
 if b==0:return
 t=a/b;W=M-t*R
 if W.rank()==1:return t,W
def pivot(M):
  return next(((i,s),(j,t)) for (i,s),(j,t) in product(combinations(range(M.rows),2),combinations(range(M.cols),2)) if M[i,j]*M[s,t]-M[i,t]*M[s,j])
def matrix_span(v,A,B,C):
 return B*Matrix.diag(*list(Matrix([v])*A))*C.T
def attempt(ix,ids,mode,Z1,Z2,Z3,radius):
 A,B,C1=make_terms(ids,mode,None);n,b,c=A.rows,B.rows,C1.rows
 V=points(Z1,radius);W=points(Z2,radius);U=points(Z3,1) if Z3 else []
 P=[]
 def ins(W,rk):
   for p in W:
      M=matrix_span(p,A,B,C1)
      if M.rank()==rk:P.append((p,M,rk))
 ins(V,1);ins(W,2);ins(U,3)
 lows=[i for i,(_,_,r) in enumerate(P) if r==1]
 mids=[i for i,(_,_,r) in enumerate(P) if r==2]
 basis_seq=lambda X:tuple(i for i in [*X])
 lb0=row(Matrix([P[i][0] for i in lows])) if lows else ()
 dat={}
 for i in mids:
   v,M,r=P[i];dat[i]=(row(M.T),row(M),pivot(M))
 E=[];stars={};best=99;bw=None
 def score(vertices,savings):
    nonlocal best,bw
    vals=[];S=()
    for i in [*vertices,*range(len(P))]:
      if i in vals:continue
      Q=stack(S,(P[i][0],),n)
      if len(Q)>len(S):vals.append(i);S=Q
      elif i in vertices:return None
      if len(S)==n:break
    if len(S)<n:return None
    h=sum(P[i][2] for i in vals)-savings
    if h<best:
      best=h;bw=vals
      print(ix,mode,'best',best,'special',vertices,'savings',savings,flush=True)
    return (h,vals)
 def emit(vals,group):
    pp=[P[i] for i in vals];Q=Matrix([p[0] for p in pp]);J=Q.inv()
    data=[]
    leftovers={i:M for i,(_,M,_) in zip(vals,pp)}
    for inds,R,c0 in group:
        v=Matrix.zeros(n,1)
        for i,t in zip(inds,c0):
            j=vals.index(i);v+=t*J[:,j];leftovers[i]-=t*R
        l,r=r1_factor(R);data.append((v,l,r))
    for j,i in enumerate(vals):
       G=leftovers[i]
       if not G:continue
       # Standard exact rank factorization by independent columns.
       piv=list(G.rref()[1]);L=G[:,piv];K=list(L.T.rref()[1]);h=L[K,:].inv()*G[K,:]
       for z in range(len(piv)):data.append((J[:,j],L[:,z],h[z,:]))
    shape=(n,b,c)
    assert len(data)<=8
    for i,j,k in product(*map(range,shape)):
       z=sum(d[i]*e[j]*f[k] for d,e,f in data)
       assert z==(B*Matrix.diag(*list(A[i,:]))*C1.T)[j,k]
    return dict(case=int(ix),ids=ids,mode=mode,shape=shape,rank=len(data),
                factors=[[list(map(str,g)) for g in q] for q in data],
                slice_basis=[list(map(str,P[i][0])) for i in vals],group_sizes=[len(inds) for inds,R,t in group])
 print(ix,mode,'candidate rank1/rank2/rank3',len(V),len(mids),sum(r==3 for _,_,r in P),flush=True)
 s=score([],0)
 if s and s[0]<=8:return emit(s[1],[])
 for i,j in combinations(mids,2):
    if len(stack(lb0,(P[i][0],P[j][0]),n))<len(lb0)+2:continue
    A0,B0,K=dat[i];A1,B1,L=dat[j]
    A2=intersect(A0,A1,b);B2=intersect(B0,B1,c)
    if not A2 or not B2:continue
    mi,mj=P[i][1],P[j][1]
    for v,w in product(points([A2]),points([B2])):
        R=Matrix(v)*Matrix([w]);d=minus(mi,R,K);e=minus(mj,R,L)
        if not(d and e):continue
        L0=normalize(list(R));p=(i,j,R,(d[0],e[0]));E.append(p);stars.setdefault(L0,[]).append(p)
        x=score([i,j],1)
        if x and x[0]<=8:return emit(x[1],[p[:2]+p[2:] if False else ((i,j),R,(d[0],e[0]))])
        break
 print(ix,mode,'edges',len(E),'corrections',len(stars),flush=True)
 for q in stars.values():
    ix0={i:t for i,j,R,tup in q for i,t in zip((i,j),tup)}
    if len(ix0)<3:continue
    for inds in combinations(sorted(ix0),3):
       x=score(inds,2)
       if x and x[0]<=8:
          R=q[0][2]
          cnew=[minus(P[i][1],R,dat[i][2])[0] for i in inds]
          return emit(x[1],[(inds,R,cnew)])
 for (i,j,R,s),(k,l,T,t) in combinations(E,2):
    V0=[i,j,k,l]
    if len(set(V0))!=4:continue
    x=score(V0,2)
    if x and x[0]<=8:return emit(x[1],[((i,j),R,s),((k,l),T,t)])
 return dict(case=int(ix),ids=ids,mode=mode,constructive_best=best,len_candidates=len(P),edge_count=len(E))
H=load('C-FMM-376-Ballard-nine-verified-coverage.json')['case_ids']
L=load('C-FMM-377-Ballard-final-three-rankone-all-modes.json')
M=load('C-FMM-378-Ballard-final-three-ranktwo-all-modes.json')
N=load('C-FMM-368-Ballard-nine-rankthree-locus-alt.json')
O=[]
for ix,ids in H.items():
 for lo in L[ix]['modes']:
    m=lo['mode'];mid=next((r for r in M.get(ix,{}).get('modes',[]) if r['mode']==m),None)
    top=next((r for r in N.get(ix,{}).get('modes',[]) if r['mode']==m),None)
    z=get_spaces(lo);q=get_spaces(mid) if mid else None;h=get_spaces(top) if top else None
    if z is None or q is None:continue
    R=attempt(ix,ids,m,z,q,h,1)
    O.append(R);print(R,flush=True)
    Path('C-FMM-379-Ballard-final-three-shared-construction.json').write_text(json.dumps(O,indent=2))
    if R.get('rank')==8:raise SystemExit(0)
