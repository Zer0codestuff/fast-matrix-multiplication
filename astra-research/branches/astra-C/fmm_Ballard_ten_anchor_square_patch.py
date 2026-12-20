"""Replay C534 roots; solve each unresolved stratum exactly by square-row-span witnesses."""
from pathlib import Path
zcode=Path('fmm_Ballard_ten_anchor_square_witness.py').read_text();exec(zcode[:zcode.rindex('exec(tail)')]);
J=json.loads(Path(a.source).read_text());out={}

def augment(base,T,M,h,d,k,u):
 if 'proved' in base:return {'proved':'base'}
 if 'branches' not in base:return search(T,M,h,d,k,u)
 O=[];good=True
 for w in base['branches']:
  q=Poly(sympify(w['eq']),*u);assert q.total_degree()==1;g=q.as_expr();v=next(x for x in u if q.coeff_monomial(x));s=-g.subs(v,0)/q.coeff_monomial(v)
  b=augment(w['branch'],T,M.subs(v,s),h,d,k,tuple(x for x in u if x!=v));O.append({'eq':w['eq'],'branch':b});good&='proved'in b
 return {('proved' if good else 'unresolved'):'base-factors','branches':O}

for ix,rr in J.items():
 if a.only!='*' and ix not in a.only.split(','):continue
 data=[]
 for z in rr:
  if ix=='203' and z['mode']!=0:continue
  m=z['mode'];d,b,c=z['dims'];k=z['k'];ids=z['ids'];W=[term[ids,j,:].T[z['coords'][j],:] for j in range(3)];A,B,C=[W[(m+j)%3] for j in range(3)];T=[Matrix(q) for q in np.einsum('ir,jr,kr->ijk',A,B,C).tolist()];xs=symbols('a:'+str(d));H=Matrix([z['hyperplane']]);h=[list(q) for q in H.nullspace()];i=z['eliminated'];e=sympify(z['elimination']);L=[]
  for ell,(q,w0) in enumerate(zip(z['strata'],z['witnesses'])):
   if q['tags']!='linear':L.append({'unresolved':q['tags']});continue
   S={symbols(u):sympify(w) for u,w in q['subs'].items()};v=[u.subs(S,simultaneous=True) for u in xs];v[i]=e.subs(dict(zip(xs,v)),simultaneous=True);u=tuple(symbols(t) for t in q['vars']);assert all(s.free_symbols<=set(u) for s in v)
   M=sum((w*q for w,q in zip(v,T)),Matrix.zeros(b,c));f=augment(w0,T,M,h,d,k,u);L.append(f);print(ix,m,z['hyperplane'],ell,len(u),f.get('proved',f.get('unresolved')),flush=True)
  data.append(z|{'patch':L,'proved':all('proved' in w for w in L)})
  out[ix]=data;Path(a.out).write_text(json.dumps(out,indent=2))
