"""Independent exact guard, determinant, and square witnesses for C542 patched charts."""
from pathlib import Path
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
from sympy import sympify, fraction, cancel, factor_list
import argparse
P=argparse.ArgumentParser();P.add_argument('--source',default='C-FMM-542-Ballard-ten-anchor-square-patch.json');P.add_argument('--out',default='C-FMM-545-Ballard-ten-anchor-square-audit.json');a=P.parse_args();J=json.loads(Path(a.source).read_text());out={}
EX=json.loads(Path('C-FMM-618-Ballard-case276-partial-span-audit.json').read_text())
D=J['276'][0];TT=reconstruction(D);QQ={}
for stp,rr in EX.items():
 from ast import literal_eval
 v=literal_eval(stp);assert rr['anchor_rank']==3 and rr['observation_rank']==6 and rr['vanishing_coordinates']
 U=sum((t*m for t,m in zip(v,TT)),Matrix.zeros(*TT[0].shape));QQ[tuple(U)]=stp


def find(M,T,h,w):
 typ,I,K,*L=w;b,c=M.shape;d=len(T);n=len(h);kk=len(I);assert n==d-1
 I0=[i for i in range(b) if i not in I];K0=[j for j in range(c) if j not in K];D0=M[I,K];di=det(D0);D1=D0.inv();P=Matrix.eye(b)[:,I0].T-M[I0,K]*D1*Matrix.eye(b)[:,I].T;R=Matrix.eye(c)[:,K0]-Matrix.eye(c)[:,K]*D1*M[I,K0];P=(di*P).applyfunc(cancel);R=(di*R).applyfunc(cancel)
 assert all(cancel(e)==0 for e in P*M) and all(cancel(e)==0 for e in M*R)
 if typ=='B':ii,jj=L;assert len(ii)==len(jj)==d;return [di,det(Matrix.hstack(*[s*R for s in T])[ii,jj])]
 if typ=='C':ii,jj=L;assert len(ii)==len(jj)==d;return [di,det(Matrix.vstack(*[P*s for s in T])[ii,jj])]
 ii,jj,o0,o1=L[:4];assert len(ii)==len(jj)==n;S=[sum((u[i]*s for i,s in enumerate(T)),Matrix.zeros(b,c)) for u in h];Q0=[s*R for s in S];Q1=[P*s for s in S];W=Matrix([[*list(a),*list(b)] for a,b in zip(Q0,Q1)]);G=quad(Q0).col_join(quad(Q1));a0=det(W[ii,jj]);a1=det(G[o0,o1])
 if typ=='quadrics':assert len(o0)==len(o1)==comb(d,2)-(d-1)+1;return [di,a0,a1]
 assert typ=='square';v,c=[list(map(sympify,e)) for e in L[4:]];assert len(v)==n;w0=Matrix([[v[i]*v[j]*(1 if i==j else 2) for i,j in [(i,i) for i in range(n)]+list(combinations(range(n),2))]]);C=Matrix([c]);assert all(cancel(e)==0 for e in C*G[o0,:]-w0);v0=next(q for q in v if q!=0);cd=1
 for q in c:cd*=fraction(cancel(q))[1]
 return [di,a0,a1,v0,cd]

def forms(u,L):
 if not u:return {}
 G={}
 for f in L:
  pp=Poly(cancel(f),*u,domain='QQ');assert pp
  F=factor_list(pp)[1]
  for g,j in F:G[str(g.monic().as_expr())]=g
 return G

def subst(M,u,s):
 F=Poly(sympify(s),*u,domain='QQ');assert F.total_degree()==1;g=F.as_expr();v=next(x for x in u if F.coeff_monomial(x));q=-g.subs(v,0)/F.coeff_monomial(v)
 return M.subs(v,q),tuple(x for x in u if x!=v)

def audit(M,T,h,u,b,p,cnt):
 if p.get('proved') in ('base','base-factors') or not p:
  ws=b['witnesses'];D=[]
  for w in ws:
   F=find(M,T,h,w['witness']);f=1
   for v in F:f*=v
   assert cancel(f-sympify(w['polynomial']))==0 and f!=0;D.append(f);cnt['minor']+=1
  if not u:return
  g=Poly(D[0],*u,domain='QQ')
  for y in D[1:]:g=g.gcd(Poly(y,*u,domain='QQ'))
  keys=set(forms(u,[g.as_expr()]));B={str(Poly(q['eq'],*u,domain='QQ').monic().as_expr()):q for q in b.get('branches',[])};C={str(Poly(q['eq'],*u,domain='QQ').monic().as_expr()):q for q in p.get('branches',[])}
  assert keys==set(B) and (not C or keys==set(C))
  for s in keys:
   M1,u1=subst(M,u,s);audit(M1,T,h,u1,B[s]['branch'],C[s]['branch'] if C else {},cnt)
  return
 if p.get('unresolved')=='no witness':
  assert not u and tuple(M) in QQ,(u,M,p)
  cnt['rankone radical']+=1
  return
 F=find(M,T,h,p['cert']);assert len(F)==len(p['flags']);assert all(cancel(v-sympify(w))==0 and v!=0 for v,w in zip(F,p['flags']));cnt[p['cert'][0]]+=1
 roots=forms(u,F);C={str(Poly(q['eq'],*u,domain='QQ').monic().as_expr()):q for q in p.get('branches',[])};assert set(roots)==set(C)
 for s in roots:
  M1,u1=subst(M,u,s);audit(M1,T,h,u1,{},C[s]['branch'],cnt)

for ix,rr in J.items():
 z=rr[0];T=reconstruction(z);d,b,c=z['dims'];xs=symbols('a:'+str(d));H=Matrix([z['hyperplane']]);h=[list(q) for q in H.nullspace()];i=z['eliminated'];e=sympify(z['elimination']);from collections import Counter;cnt=Counter()
 for ell,(q,w0,p0) in enumerate(zip(z['strata'],[{}]*len(z['strata']),z.get('patch',z.get('witnesses')))):
  S={symbols(u):sympify(w) for u,w in q['subs'].items()};v=[u.subs(S,simultaneous=True) for u in xs];v[i]=e.subs(dict(zip(xs,v)),simultaneous=True);u=tuple(symbols(t) for t in q['vars']);assert all(s.free_symbols<=set(u) for s in v)
  M=sum((w*q for w,q in zip(v,T)),Matrix.zeros(b,c));audit(M,T,h,u,w0,p0,cnt);print(ix,ell,dict(cnt),flush=True)
 out[ix]={'ids':z['ids'],'proved':True,'witnesses':dict(cnt),'hyperplane':z['hyperplane']}
Path(a.out).write_text(json.dumps(out,indent=2))
