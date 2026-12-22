"""Find balanced-factor tangent obstructions at the pure-cube pole in all held modes."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)]
 X=sp.symbols('p q r');L=sp.eye(9)[:,8];shift=L*L.T
 old=json.loads(Path('FMM-A1570-pure-L-cube-Macaulay-local-timezero-result.json').read_text())['records'][1];out=[]
 for h in range(3):
    axes=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for k in range(9)]
    def mat(f):return sum((z*m for z,m in zip(f,M)),sp.zeros(9))
    rr=random.Random(74101+13*h)
    for it0 in range(110):
      f,u,v,w=[[rr.randint(-2,2)for _ in range(9)]for _ in range(4)]
      f[-1]=u[-1]=v[-1]=0;w[-1]=1
      if h==0 and it0==0:f,u,v,w=[old[k]for k in ('f','u','v','w')]
      N=mat(f)
      if not N.det():continue
      G=N.inv();A,B,C=[mat(d)*G for d in (u,v,w)];E=shift*G
      Q=[A*B-B*A,B*C-C*B,C*A-A*C]
      R=[sp.zeros(9),B*E-E*B,E*A-A*E]
      W=sum(Q+R,sp.zeros(9))
      co=list(W.rref()[1]);ro=list(W[:,co].T.rref()[1])
      if len(co)<8:continue
      co=co[:8];ro=ro[:8]
      if h==0 and it0==0:ro,co=old['minor_rows'],old['minor_cols']
      D=sum((k*V for k,V in zip(X,Q)),sp.zeros(9)).extract(ro,co)
      E0=sum((k*V for k,V in zip(X,R)),sp.zeros(9)).extract(ro,co)
      z0=D.det(method='domain-ge')
      det1=(D+E0).det(method='domain-ge');d1=(D-E0).det(method='domain-ge')
      F1=sp.Poly((det1-d1)/2,*X);F2=sp.Poly((det1+d1-2*z0)/2,*X)
      if not F2:continue
      terms=sp.factor_list(F2.as_expr(),*X)[1]
      if len(terms)!=8 or any(e!=1 or sp.Poly(t,*X).total_degree()!=1 for t,e in terms):continue
      forms=[sp.Matrix([q.coeff(x)for x in X])for q,k in terms]
      edges=[]
      for i,j in it.combinations(range(8),2):
         z=forms[i].cross(forms[j])
         assert any(z)
         value=F1.eval(dict(zip(X,z)))
         if value:edges.append(dict(i=i,j=j,point=list(map(str,z)),F1=str(value)))
      ok=[list(I)for I in it.combinations(range(8),4)if all((ed['i']in I)==(ed['j']in I)for ed in edges)]
      if ok:continue
      out.append(dict(h=h,it=it0,f=f,u=u,v=v,w=w,rows=ro,cols=co,ref_det=str(N.det()),
                      F1=str(F1.as_expr()),F2=str(F2.as_expr()),factored=[str(t)for t,e in terms],edges=edges,balanced_partitions=ok))
      print(h,it0,N.det(),ro,co,[(z['i'],z['j'])for z in edges],flush=True)
      break
    else: raise RuntimeError(f'no witness axis {h}')
 with Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':main()
