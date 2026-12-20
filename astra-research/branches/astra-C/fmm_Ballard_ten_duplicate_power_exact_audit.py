"""Independent exact C565 replay for modular candidates, including sparse minor combination."""
from pathlib import Path
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
from sympy import expand
J=json.loads(Path('C-FMM-566-Ballard-ten-duplicate-power-scout.json').read_text());out={}
for ix,rr in J.items():
 for z in rr['hits']:
  z=z.copy();z['dims']=z['dims'] if not z['flip'] else [z['dims'][0],z['dims'][2],z['dims'][1]];T=reconstruction(z);T=T if not z['flip'] else [S.T for S in T];d,b,c=map(int,[len(T),*T[0].shape]);k=z['k'];assert k==10-d
  lift=lambda w: [int(v) if int(v)<=32760 else int(v)-65521 for v in w];l=Matrix([lift(z['hyperplane'])]);N=l.nullspace();
  U=[Matrix([lift(z['left1'])]),Matrix([lift(z['left2'])])];B=[]
  for u in U:
   Z=Matrix([list(u*sum((v*M for v,M in zip(y,T)),Matrix.zeros(b,c))) for y in N]);assert Z.rank()==1;I=list(Z.T.rref()[1]);J0=list(Z.rref()[1]);q=Z[:,J0[0]];q0=next(t for t in q if t);B.append((q/q0,q0*Z[I[0],:]/q[I[0]]));
  assert B[0][0]==B[1][0];C=B[0][1].col_join(B[1][1]);assert C.rank()==2;P=Matrix.hstack(*C.nullspace());
  x=symbols('x:'+str(d));M=sum((y*u*P for y,u in zip(x,T)),Matrix.zeros(b,c-2));L=[];L0=[];F=expand(sum(s*t for s,t in zip(l,x))**k);
  for I,J0 in product(combinations(range(b),k),combinations(range(c-2),k)):
   v=expand(det(M[list(I),list(J0)]));
   if v:L.append(Poly(v,*x,domain='QQ'));L0.append((I,J0))
  f=Poly(F,*x,domain='QQ');S=sorted(set(f.monoms()).union(*(g.monoms() for g in L)));A=Matrix([[g.coeff_monomial(s) for s in S] for g in L]);t=Matrix([[f.coeff_monomial(s) for s in S]]);I=list(A.T.rref()[1]);C=A[I,:];K=list(C.rref()[1]);v=t[:,K]*C[:,K].inv();assert v*C==t
  W=[dict(rows=L0[i][0],cols=L0[i][1],coefficient=str(q),det=str(L[i].as_expr())) for i,q in zip(I,list(v)) if q];assert W
  out[ix]={'ids':z['ids'],'mode':z['mode'],'flip':z['flip'],'dims':[d,b,c],'hyperplane':lift(z['hyperplane']),'repeated_form':str(sum(a*b for a,b in zip(B[0][0],symbols('y:'+str(d-1))))),'left_rows':[lift(z['left1']),lift(z['left2'])],'row_directions':[[str(s) for s in W] for W in (B[0][1],B[1][1])],'projection':[[str(s) for s in row] for row in P.tolist()],'k':k,'minor_power':str(F),'certificate':W};print(ix,out[ix],flush=True)
Path('C-FMM-571-Ballard-ten-duplicate-power-exact-audit.json').write_text(json.dumps(out,indent=2))
