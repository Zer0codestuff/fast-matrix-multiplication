"""Find feasible rational flattening completions, then attempt an exact rank-one basis and *physical* CP lift."""
from pathlib import Path
import collections as co,itertools as it,math,random,json,time
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1748_small_core_affine_schur_probes import forms,probe,clean
from fmm_a1749_symbolic_koszul_after_clean_pins import convert
from fmm_a1747_small_core_pin_routes import cv,fq,echelon
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
import fmm_a1237_portal_native_shears as mp
def first_pivot_at_zero(A,r,vs):
 Z=A.subs(dict.fromkeys(vs,0));D=fq(Z);J=echelon(D)
 if len(J)<r:return
 J=J[:r];I=echelon(fq(Z[:,J]).transpose());assert len(I)==r
 G=A.extract(I,J);d=G.det().expand()
 if d and not d.free_symbols:return I,J,G
def adapt(B,vs,k):
 G=clean([],vs);eq0=[];Q0=[M for M in B];history=[]
 for n in range(5):
    D0=[];E=[]
    for h,A in enumerate(Q0):
       p=first_pivot_at_zero(A,k,G['variables'])
       if p is None:continue
       I,J,Z=p;D0.append(dict(h=h,I=I,J=J))
       R=A-A[:,J]*Z.inv()*A[I,:]
       E.extend(t for s in R if (t:=s.expand()))
    if not E:break
    R=clean(E,G['variables'])
    history.append(dict(pivots=D0,equations=len(E),linear=len(R['sub']),left=len(R['ideal'])))
    if R['status']=='contradiction':return dict(status='contradiction',history=history)
    if not R['sub']:
       eq0=R['ideal'];break
    Q0=[A.subs(R['sub'],simultaneous=True)for A in Q0]
    G['sub']={v:t.subs(R['sub'],simultaneous=True)for v,t in G['sub'].items()};G['sub'].update(R['sub'])
    G['variables']=R['variables']
 return dict(status='possible',history=history,B=Q0,sub=G['sub'],vars=G['variables'],remaining=eq0)
def nsrange(n):return range(n)
def r1(A):
 if not any(A):return
 i,j=next((i,j)for i,j in it.product(range(A.rows),range(A.cols))if A[i,j])
 u=A[:,j];v=A[i,:].T/A[i,j]
 if A==u*v.T:return u,v
def r1basis(T,d,k):
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    L=[sp.zeros(d[a],d[b])for _ in range(d[h])]
    for t,z in T.items():L[t[h]][t[a],t[b]]=z
    M0=sp.Matrix.hstack(*(sp.Matrix(list(V))for V in L))
    R=M0.rank()
    if R!=k:continue
    D=[sp.Matrix(d[a],d[b],list(v))for v in M0.columnspace()]
    G=[];P=[]
    def add(f):
       if any(not sp.sympify(v).is_Rational for v in f): return
       A=sum((x*M for x,M in zip(f,D)),sp.zeros(d[a],d[b]))
       F=r1(A)
       if F is None:return
       Z=sp.Matrix(list(A))
       if sp.Matrix.hstack(*P,Z).rank()>len(P):
          P.append(Z);G.append(F)
    for f in it.product((0,1,-1),repeat=k):
       if any(f)and next(v for v in f if v)>0:add(f)
       if len(P)==k:break
    if len(P)<k:
       w=sp.symbols('p0:'+str(k));H=sum((q*A for q,A in zip(w,D)),sp.zeros(d[a],d[b]))
       m=[v for I,J in it.product(it.combinations(range(d[a]),2),it.combinations(range(d[b]),2))if (v:=H.extract(I,J).det().expand())]
       for j in range(k):
          W={v:0 for v in w[:j]};W[w[j]]=1;V=w[j+1:]
          E=[z for t in m if (z:=t.subs(W).expand())]
          if not V:
             if not E:add([W[v]for v in w])
             continue
          F=sp.groebner(E,*V)
          if list(F)==[1]:continue
          try:R0=sp.solve(list(F),V,dict=True)
          except (ValueError,NotImplementedError):continue
          for u in R0:
             O={**W,**u};B=set().union(*(sp.sympify(z).free_symbols for z in u.values()))|(set(V)-set(u))
             for x in it.product((0,1,-1,2),repeat=len(B)):
                J=dict(zip(sorted(B,key=str),x))
                add([sp.sympify(O.get(t,t)).subs(J)for t in w])
                if len(P)==k:break
             if len(P)==k:break
          if len(P)==k:break
    if len(P)==k:
       R=sp.Matrix.hstack(*P).gauss_jordan_solve(M0)[0];O=[]
       for j,(A,B)in enumerate(G):
          C=[None]*3;C[h]=R[j,:].T;C[a]=A;C[b]=B
          O.append(C)
       return O
 return None
def lift(I,S,T,d,P,rv,dim,order,J,values):
    # Recover kernel embeddings and canonical right inverses of all pin functionals.
    K=[];H=[]
    for h in range(3):
       group=[i for i in range(len(J))if J[i]['h']==h]
       if not group:
          K.append(sp.eye(d[h]));H.append({})
       else:
          M0=sp.Matrix.vstack(*(J[i]['f'].T for i in group));F=list(M0.rref()[1])
          D=sp.eye(d[h])[:,F]*M0[:,F].inv()
          K.append(sp.Matrix.hstack(*M0.nullspace()));H.append(dict(zip(group,D.columnspace())))
    O=[[K[h]*U[h]for h in range(3)]for U in rv]
    for i,p in enumerate(J):
       X=list(p['paired']);h=p['h'];X[h]=H[h][i]-K[h]*sp.Matrix([values.get(sp.Symbol(f'w{i}_{j}'),0)for j in range(dim[h])]);O.append(X)
    C=[[{i:Q(str(z))for i,z in enumerate(A)if z}for A in X]for X in O]
    assert tensor(C)==T
    V=[S[i]for i in I];Z=[]
    for h in range(3):
       M0=sp.Matrix.hstack(*(sp.Matrix([sp.Rational(V[j][h].get(i,0))for i in range(36)])for j in range(len(V))))
       W=sp.Matrix.hstack(*M0.columnspace());J0=W[P[h],:]
       assert J0.det();Z.append(W*J0.inv())
    Y=[[{i:Q(str(z))for i,z in enumerate(Z[h]*W[h])if z}for h in range(3)]for W in O]
    assert tensor(Y)==tensor(V)
    F=[S[i]for i in range(153)if i not in set(I)]+Y
    assert len(F)==152 and mp.brent(F)==36**3
    return F
def main():
 t0=time.monotonic();rr=random.Random(1750)
 D=json.loads(Path('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json').read_text())
 R=json.loads(Path('FMM-A1748-small-core-affine-schur-probes-result.json').read_text())
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 O=[]
 for x,y in zip(D,R):
    I=x['I'];assert I==y['I']
    if not any(z.get('forms')for z in y['tests']):continue
    T0=tensor([S[i]for i in I]);P=marginal_pivots(T0);T,d=compact(T0);Z=[]
    V=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in x['pins']]
    for route in y['tests'][:2]:
       if not route['forms']:continue
       J=[V[i]for i in route['pins']];k=route['k'];E,B,C,d0,vs=forms(T,d,J,None);A=adapt(B,vs,k)
       if A['status']=='contradiction':
          Z.append(dict(status='contradiction',history=A['history']))
          continue
       F=A['vars'];E0=A['remaining'];z0=[dict.fromkeys(F,0)];out=[]
       for _ in range(18):z0.append({u:rr.choice((0,0,1,-1))for u in F})
       for w in z0:
          if any(v.subs(w)for v in E0):continue
          BT=[M.subs(w)for M in A['B']]
          if any(fq(M).rank()>k for M in BT):continue
          U=convert(BT[0],d0);F0=r1basis(U,d0,k)
          out.append(dict(set={str(v):str(z)for v,z in w.items()},rankone=bool(F0)))
          if F0:
             val={**w,**{v:z.subs(w)for v,z in A['sub'].items()}}
             G=lift(I,S,T,d,P,F0,d0,route['pins'],J,val)
             mp.dump_tape('FMM-A1750-exact-r152.json',G,dict(replaced=I,pins=route['pins'],method='exact compatible rank-one lift'))
             print('EXACT RANK 152',I,flush=True)
             return
       Z.append(dict(status='open',history=A['history'],residual_vars=len(F),polys=len(E0),laws=out[:6],candidate_flatten_feasible=len(out)))
    print(I,Z,'seconds',round(time.monotonic()-t0,1),flush=True);O.append(dict(I=I,trials=Z))
    if time.monotonic()-t0>93:break
 with Path('FMM-A1750-small-affine-completion-exact-lift-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
