"""Probe directions for a fixed exact square-certificate on parameterized anchor strata."""
from pathlib import Path
from itertools import product
import sys, json
from sympy import Matrix, Rational, symbols, sympify
H=Path('fmm_Ballard_ten_anchor_scout.py').read_text();i0=H.index("P=argparse.ArgumentParser()");exec(H[:i0]+H[H.index('F,U=seed()',i0):H.index('out={}\nfor')]);
D=json.loads(Path('C-FMM-547-Ballard-ten-anchor-square-candidate-chart.json').read_text());out={}
for ix,rr in D.items():
 if ix!='212':continue
 for z in rr:
  m=z['mode'];d,b,c=z['dims'];k=z['k'];ids=z['ids'];W=[term[ids,j,:].T[z['coords'][j],:] for j in range(3)];A,B,C=[W[(m+j)%3] for j in range(3)];T=np.einsum('ir,jr,kr->ijk',A,B,C);xs=symbols('a:'+str(d));i=z['eliminated'];e=sympify(z['elimination']);H=[list(s) for s in Matrix([z['hyperplane']]).nullspace()];H=np.asarray(H,dtype=np.int64);TT=np.einsum('ia,ajk->ijk',H,T)
  for ell,q in enumerate(z['strata']):
   S={symbols(u):sympify(w) for u,w in q['subs'].items()};v=[u.subs(S,simultaneous=True) for u in xs];v[i]=e.subs(dict(zip(xs,v)),simultaneous=True);u=tuple(symbols(t) for t in q['vars']);
   if 'groebner'in q:
    assert len(u)==3;v=[w.subs(xs[4],(1-1/xs[2])*xs[6]) for w in v];u=(xs[2],xs[6]);
   Ks=[];P=[];states={}
   for vv in product([-2,-1,0,1,2,3],repeat=len(u)):
    par=dict(zip(u,vv));w=[t.subs(par,simultaneous=True) for t in v];
    if not all(t.is_Rational for t in w):continue
    x=np.asarray([int(t.p)*pow(int(t.q),-1,p0)%p0 for t in w],dtype=np.int64);Y=np.einsum('i,ijk->jk',x,T)%p0;
    if (s:=rank(Y))!=k:states['r'+str(s)]=states.get('r'+str(s),0)+1;continue
    X=N=null(Y);R=null(Y.T).T;Q0=TT@X%p0;Q1=R@TT%p0;both=np.hstack((Q0.reshape(d-1,-1),Q1.reshape(d-1,-1)));r=rank(both)
    if r!=d-1:states['m'+str(r)]=states.get('m'+str(r),0)+1;continue
    G=np.vstack((quadrics(Q0),quadrics(Q1)));K=null(G);I,J=np.triu_indices(d-1);L=np.zeros((K.shape[1],d-1,d-1),dtype=np.int64);L[:,I,J]=K.T;L[:,J,I]=K.T;K0=null(L.reshape(-1,d-1)).T;Ks.append(L.reshape(-1,d-1));
    data={'at':vv,'dim_kernel':K.shape[1],'common_kernel':K0.tolist()};P.append(data)
   K0=null(np.vstack(Ks)).T if Ks else [];out[str(ell)]={'params':list(map(str,u)),'vector':list(map(str,v)),'sample_count':len(P),'common_fixed':(K0.tolist() if len(K0) else []),'states':states,'points':P};print(ell,u,len(P),out[str(ell)]['common_fixed'],states,flush=True)
Path('C-FMM-562-Ballard-case212-fixed-square-scout.json').write_text(json.dumps(out,indent=2))
