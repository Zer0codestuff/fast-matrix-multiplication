"""Exact rational low-rank atlas on hyperplane-complement charts selected by C532."""
from pathlib import Path
import sys
args=sys.argv[:];p=Path('fmm_Ballard_ten_degree45_slice_locus.py');H=p.read_text();i=H.index("P=argparse.ArgumentParser()");j=H.index('F,U=seed()');C=H[:i]+H[j:H.index('O={}\nfor')];exec(C)
P=argparse.ArgumentParser();P.add_argument('--scout',default='C-FMM-532-Ballard-ten-anchor-scout.json');P.add_argument('--out',required=True);P.add_argument('--only',default='*');P.add_argument('--cap',type=int,default=300);a=P.parse_args();J=json.loads(Path('C-FMM-414-Ballard-ten-koszul-survivors.json').read_text())['survivors'];S=json.loads(Path(a.scout).read_text());out={}
for ix,rr in S.items():
 if a.only!='*' and ix not in a.only.split(','):continue
 data=[]
 for z in rr:
  d,k,v,h,i=z['stats'];m=z['mode']
  if i>=d:continue
  rows=np.array([q['x'] for q in z['samples'] if q['label'] in ('low','drop','pass')]);R=Matrix(np.where(rows>p//2,rows-p,rows).tolist());HH=[]; # do not assume lifting the point rows preserves annihilator
  mod=nmod_mat(rows.tolist(),p).nullspace();V,n=mod
  for j in range(n):HH.append([int(V[q,j]) if int(V[q,j])<=p//2 else int(V[q,j])-p for q in range(d)])
  ids=z['ids'];W=[terms[ids,j,:].T[z['coords'][j],:] for j in range(3)];A,B,C=[W[(m+j)%3] for j in range(3)];assert len(A)==d
  S0=list(combinations(range(len(ids)),k+1));I,B0=minors(B,k+1,S0);J2,C0=minors(C,k+1,S0)
  mon=list(combinations_with_replacement(range(d),k+1));no=[tuple(q.count(i) for i in range(d)) for q in mon]
  P0=np.asarray([coeff(A,s,no) for s in S0],dtype=np.int64);G=((B0[:,None,:]*C0[None,:,:]).reshape(-1,len(S0)))@P0
  r=pp(nmod_mat(G.T.tolist(),p).rref()[0]);G0=G[r,:];x=symbols('a:'+str(d));mm=[prod(x[j] for j in q) for q in mon];ee=[sum(int(q)*u for q,u in zip(row,mm) if q) for row in G0]
  for l in HH:
   idx=next(j for j,u in enumerate(l) if u);sol=(1-sum(l[j]*x[j] for j in range(d) if j!=idx))/l[idx];xx=[q for j,q in enumerate(x) if j!=idx]
   vals=[e.subs(x[idx],sol).expand() for e in ee];res,n0=classify(vals,xx)
   counts=dict(collections.Counter((q['tags']+'_'+str(len(q['vars']))) for q in res));print(ix,m,l,len(res),counts,n0,flush=True)
   data.append(dict(ids=ids,mode=m,dims=[len(t) for t in (A,B,C)],coords=z['coords'],k=k,hyperplane=l,eliminated=idx,elimination=str(sol),minor_ids=r,strata=res,calls=n0));out[ix]=data;Path(a.out).write_text(json.dumps(out,indent=2))
