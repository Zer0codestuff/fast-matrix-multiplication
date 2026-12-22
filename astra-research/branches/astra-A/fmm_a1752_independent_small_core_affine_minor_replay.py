"""Recheck all literal six/eight-pin sets, and expand ordinary/Koszul minors independently."""
from pathlib import Path
import itertools as it,json,collections as co,functools,math
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1740_eight_pin_rank5_completion_ideal import clean
from fmm_a1748_small_core_affine_schur_probes import fixed_pivots
def file(p):return json.loads(Path(p).read_text())

def cv(W):return sp.Matrix(W).applyfunc(sp.Rational)
def coefficient(T,h,J):
 d=[0]*3
 for i in T:
    for m,j in enumerate(i):d[m]=max(d[m],j+1)
 a,b=(h+1)%3,(h+2)%3
 Z=sp.zeros(d[a],d[b])
 for i,v in T.items():Z[i[a],i[b]]+=J[i[h]]*v
 return Z
def dpoly(A):
 n=A.rows;assert n==A.cols
 rows=sorted(range(n),key=lambda j:sum(bool(v)for v in A[j,:]))
 sg=(-1)**sum(rows[i]>rows[j]for i in range(n)for j in range(i+1,n))
 @functools.lru_cache(maxsize=None)
 def dfs(q,used):
    if q==n:return sp.Integer(1)
    i=rows[q];r=sp.Integer(0);count=0
    for j in range(n):
       if (used>>j)&1:continue
       if A[i,j]:
          r+=(-1)**count*A[i,j]*dfs(q+1,used|(1<<j))
       count+=1
    return r.expand()
 return (sg*dfs(0,0)).expand()
def affine(T,d,J,Z,adapted):
    U=[]
    for h in range(3):
       D=[J[i]['f'].T for i in range(len(J))if J[i]['h']==h]
       L=sp.Matrix.vstack(*D)if D else sp.zeros(0,d[h]);assert L.rank()==L.rows
       ix=list(L.rref()[1]);Y=sp.eye(d[h])[:,ix]*L[:,ix].inv()if ix else sp.zeros(d[h],0)
       K=L.nullspace()
       if adapted:
          A=[J[i]['paired'][h]for i in Z['orders'][h]if J[i]['h']!=h]
          assert all((L*v).is_zero_matrix for v in A)
          K=sp.Matrix.hstack(*A,*K).columnspace()
       K=sp.Matrix.hstack(*K);U.append(K.row_join(Y).inv()[:K.cols,:])
    d0=[X.rows for X in U];assert d0==Z.get('shape',d0)
    X=co.defaultdict(lambda:sp.Integer(0))
    spcols=[[[ (r,v)for r,v in enumerate(C[:,j])if v]for j in range(C.cols)]for C in U]
    for i,z in T.items():
       for (a,u),(b,v),(c,w)in it.product(*(spcols[h][i[h]]for h in range(3))):X[a,b,c]+=z*u*v*w
    E=dict(X);vs=[]
    for i,p in enumerate(J):
       h=p['h'];G=[]
       for a in range(3):
          if a==h:
             v=[sp.Symbol(f'w{i}_{j}')for j in range(d0[h])];vs.extend(v)
          else:v=U[a]*p['paired'][a]
          G.append([(b,z)for b,z in enumerate(v)if z])
       for (a,u),(b,v),(c,w)in it.product(*G):X[a,b,c]+=u*v*w
    def flats(X):
       R=[]
       for h in range(3):
          a,b=(h+1)%3,(h+2)%3
          M=sp.zeros(d0[h],d0[a]*d0[b])
          for t,v in X.items():M[t[h],t[a]*d0[b]+t[b]]=v
          R.append(M)
       return R
    return X,flats(X),flats(E),d0,vs
def run():
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=file('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json')
 Q=file('FMM-A1749-symbolic-koszul-after-clean-pins-result.json')
 R=file('FMM-A1751-adapted-kernel-small-core-affine-minors-result.json')
 cases={}
 for g in Q:
    for q in g['tests']:
       if q['hit']:cases[tuple(g['I'])]=(dict(q,koszul=q['hit']),False);break
 for g in R:
    if g['certificates']:cases[tuple(g['I'])]=(g['certificates'][0],True)
 out=[]
 for p in P:
    I=tuple(p['I'])
    if I not in cases:continue
    Z,adapted=cases[I];T,d=compact(tensor([S[i]for i in I]))
    J=[dict(h=p['h'],f=cv(p['f']),paired=[cv(v)if v is not None else None for v in p['paired']])for p in (p['pins'][i]for i in Z['pins'])]
    for q in J:
       h=q['h'];a,b=(h+1)%3,(h+2)%3
       assert coefficient(T,h,q['f'])==q['paired'][a]*q['paired'][b].T
       assert all(p['h']==h or not q['f'].dot(p['paired'][h])for p in J)
    X,G,F,d0,vs=affine(T,d,J,Z,adapted)
    if 'schur'in Z:
       q=Z['schur'];U=[*q['U'],q['entry'][0]];V=[*q['V'],q['entry'][1]]
       cert=dpoly(G[q['h']].extract(U,V));assert cert==sp.Rational(q['det'])!=0
       number=0
    else:
       q=Z['koszul'];k=Z['k'];E=[];piv=None
       for h,A in enumerate(G):
          mask={(i,j)for i,j in it.product(range(A.rows),range(A.cols))if A[i,j].free_symbols}
          for S0,S1 in fixed_pivots(F[h],mask,k):
             D0=A.extract(S0,S1);assert not D0.free_symbols and D0.det()
             z=A-A[:,list(S1)]*D0.inv()*A[list(S0),:]
             W=[a.expand()for a in z if a.expand()!=0]
             E.extend(W);piv=(h,S0,S1)
             if W:break
       R0=clean(E,vs)
       assert R0['status']=='linear_done'
       values=R0['sub'];number=len(values)
       h=q['h'];a,b=(h+1)%3,(h+2)%3;proj=q['projection'];A=[sp.zeros(d0[b],d0[a])for _ in range(3)]
       for t,z in X.items():
          for i in range(3):
             if proj[i][t[h]]:A[i][t[b],t[a]]+=proj[i][t[h]]*z
       B=sp.zeros(3*d0[b],3*d0[a]);W=list(it.combinations(range(3),2))
       for i,j in it.product(range(3),repeat=2):
          if i==j:continue
          k0=W.index(tuple(sorted((i,j))));w=A[i]*(-1 if i<j else 1)
          B[k0*d0[b]:(k0+1)*d0[b],j*d0[a]:(j+1)*d0[a]]=w
       # the global exterior sign matches the explicit convention in A1749.
       cert=dpoly(B.extract(q['rows'],q['cols']).subs(values,simultaneous=True).applyfunc(sp.expand))
       assert abs(cert)==abs(sp.prod(sp.Rational(v)for v in q['pivots']))!=0
    print(I,'literal pins',len(J),'linear eliminations',number,'constant minor',cert,flush=True)
    out.append(dict(I=I,pins=len(J),constant=str(cert),linear=number,adaptive=adapted))
 with Path('FMM-A1752-independent-small-core-affine-minor-replay-result.json').open('x')as out_file:json.dump(out,out_file,indent=2)
if __name__=='__main__':run()
