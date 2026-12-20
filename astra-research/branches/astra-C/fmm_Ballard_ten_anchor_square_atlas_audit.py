"""Independent exact low-rank atlas coverage and construction for C542."""
from pathlib import Path
from sympy import sympify

H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
import argparse
P=argparse.ArgumentParser();P.add_argument('--source',default='C-FMM-542-Ballard-ten-anchor-square-patch.json');P.add_argument('--out',default='C-FMM-544-Ballard-ten-anchor-atlas-audit.json');a=P.parse_args();J=json.loads(Path(a.source).read_text());out={}
for ix,rr in J.items():
 z=rr[0];M=reconstruction(z);d,b,c=z['dims'];k=z['k'];x=symbols('a:'+str(d));piv=z['eliminated'];ell=z['hyperplane'];y=[i for i in range(d) if i!=piv];u=[x[i] for i in y];H=Matrix([ell]);x0=(1-sum(ell[i]*x[i] for i in y))/ell[piv];Z=sum(((x0 if i==piv else x[i])*m for i,m in enumerate(M)),Matrix.zeros(b,c));
 mins=[det(Z[list(I),list(J)]) for I,J in product(combinations(range(b),k+1),combinations(range(c),k+1))];
 G=groebner([a for a in mins if a],*u,domain='QQ');print(ix,'basis',list(G),flush=True)
 # If all strata were false, each would have one nonzero affine defining equation.
 # Impose complements via principal localizations; re-use identical radicals by caching.
 P=[]
 for w in z['strata']:
  assert w['tags']=='linear'
  S={symbols(a):sympify(b) for a,b in w['subs'].items()};P.append([a-b for a,b in S.items()]);assert set(S)|set(map(symbols,w['vars']))==set(u)
 # Prove (mechanically) the union of strata by a branch-and-bound of affine inequalities,
 # collapsing when a product is zero modulo G or when localization is the unit ideal.
 T=symbols('aux');from sympy import expand
 calls=[0,0];seen=set();GS=list(G)
 def no_point(i,f):
  if f==0:return
  if i==len(P):
   calls[0]+=1
   GG=groebner([*GS,1-T*f],*u,T,domain='QQ',order='grevlex');assert list(GG)==[1],(ix,i,f,GG)
   return
  for q in P[i]:
   v=G.reduce(expand(q*f))[1]
   if v==0:continue
   m=Poly(v,*u,domain='QQ').monic().as_expr();st=i,m
   if st in seen:continue
   seen.add(st);calls[1]+=1
   no_point(i+1,m)
 no_point(0,1)
 out[ix]={'groebner':[str(q) for q in G],'charts':len(P),'nonzero_localizations':calls[0],'state_count':calls[1]};print('OK',ix,out[ix],flush=True)
Path(a.out).write_text(json.dumps(out,indent=2))
