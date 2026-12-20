"""Necessary pairwise pencil compatibility among linear low-rank slice components."""
from pathlib import Path
from math import prod
from itertools import combinations, product, combinations_with_replacement
import argparse,json,collections,numpy as np
from sympy import symbols, Matrix, QQ, groebner, Poly, sympify
from flint import fmpz_mat
from fmm_ballard_standard_cyclic_two_fixed import seed
H=Path('fmm_Ballard_ten_cauchy_binet_slice_power.py').read_text();exec(H[H.index('def coeff'):H.index('O={}\nfor')]);
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--case',default='117');P.add_argument('--mode',type=int,default=0);a=P.parse_args();J=json.loads(Path(a.source).read_text());z=next(q for q in J[a.case] if q['mode']==a.mode);ids=z['ids'];m=z['mode'];goal=9
F,U=seed();terms=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]]).astype(np.int64)
W=[terms[ids,j,:].T[v,:] for j,v in enumerate(z['coordinates'])];A,B,C=W[m:]+W[:m];n,b,c=map(len,(A,B,C));x=symbols('a:'+str(n));ls={str(q):q for q in x};assert z['clear'] and len(z['charts'])==n
L=[]
for ch in z['charts']:
 for s in ch['strata']:
  assert s['tags']=='linear'
  v=Matrix([sympify(s['subs'][str(q)],locals=ls) if str(q) in s['subs'] else (int(i==ch['j']) if i<=ch['j'] else q) for i,q in enumerate(x)]);w={ls[t]:0 for t in s['vars']};U=Matrix.hstack(v.subs(w),*[v.diff(t) for t in w]);L.append(Matrix.hstack(*U.columnspace()))
S=[]
for U in sorted(L,key=lambda t:-t.cols):
 if any(z.row_join(U).rank()==z.cols for z in S):continue
 S.append(U)
print('components',len(S),[z.cols for z in S],flush=True)
k=goal-n+3;V=list(combinations(range(len(ids)),k));I,B0=minors(B,k,V);Z,C0=minors(C,k,V);G0=(B0[:,None,:]*C0[None,:,:]).reshape(-1,len(V));G0=np.asarray(Matrix(G0.tolist()).rref()[0].tolist(),dtype=object);BM=[G0[j,:] for j in range(len(G0)) if any(G0[j,:])];Lmat=Matrix(A.tolist()).T

def test(P0,Q0):
    n1,n2=P0.cols,Q0.cols
    share=P0.row_join(Q0).rank()<n1+n2
    yy=symbols('x:'+str(n1));zz=symbols('y:'+str(n2));x0=P0*Matrix(yy);y0=Q0*Matrix(zz);U0=Lmat*(x0+y0)
    dets=list(dict.fromkeys((x0[i]*y0[j]-x0[j]*y0[i]).expand() for i,j in combinations(range(n),2)));dets=[d for d in dets if d];
    if not dets:return False,'only-proportional'
    terms=[prod(U0[i] for i in v).expand() for v in V];E=[]
    for g in BM:
       if not any(g):continue
       h=sympify(sum(w*t for w,t in zip(g,terms) if w and t)).expand();P=Poly(h,*yy,*zz,domain='QQ');D={}
       for m0,c0 in P.terms():
          q=sum(m0[:n1]);
          if not 0<q<k:continue
          D[q]=D.get(q,0)+c0*prod(v**t for v,t in zip((*yy,*zz),m0) if t)
       E.extend(D.values())
    E=list(set(E));
    for i,j in product(range(n1),range(n2)):
       vv={v:(1 if k==i else 0) for k,v in enumerate(yy)}|{v:(1 if k==j else 0) for k,v in enumerate(zz)}
       if all(not e.xreplace(vv) for e in E) and any(d.xreplace(vv) for d in dets):return True,'independent-coordinate-sample'
    # Cover all nonzero pairs by the first nonzero charts in each group.
    for i,j in product(range(n1),range(n2)):
       vv={v:int(k==i) for k,v in enumerate(yy[:i+1])}|{v:int(k==j) for k,v in enumerate(zz[:j+1])}
       eq=[q.xreplace(vv).expand() for q in E]; eq=[q for q in eq if q];
       if any(e.is_number and e!=0 for e in eq):continue
       var=(*yy[i+1:],*zz[j+1:]);
       dd=list(dict.fromkeys(d.xreplace(vv).expand() for d in dets if d.xreplace(vv)))
       if not dd:continue
       if not var:
          if not eq:return True,'independent-point-chart'
          continue
       if not eq:return True,'empty-chart-ideal'
       G=groebner(eq,*var,domain='QQ',order='grevlex');
       if list(G)==[1]:continue
       hh=symbols('hh')
       ds=list(dict.fromkeys(G.reduce(d)[1] for d in dd));ds=[d for d in ds if d]
       for d0 in ds:
         if d0.is_number:return True,'independent-all-chart'
         h0=groebner([*G,1-hh*d0],*var,hh,domain='QQ',order='grevlex')
         if list(h0)!=[1]:return True,'independent-saturated-chart'
    return False,'all-charts-unit'
E={};states=[]
for i,j in combinations(range(len(S)),2):
 yes,why=test(S[i],S[j]);E[i,j]=yes;states.append([i,j,yes,why]);print(i,j,yes,why,flush=True)
M=[]
for ss in range(1,len(S)+1):
 for G in combinations(range(len(S)),ss):
    if all(E[i,j] for i,j in combinations(G,2)):
       M.append([list(G),Matrix.hstack(*(S[i] for i in G)).rank()])
mx=max(z for _,z in M); print('max clique span',mx,flush=True)
Path(a.out).write_text(json.dumps(dict(ids=ids,mode=m,spans=[[[str(v) for v in row] for row in z.tolist()] for z in S],edges=states,maxspan=mx,cliques=[G for G,z in M if z==mx],proof=mx<n),indent=2))
