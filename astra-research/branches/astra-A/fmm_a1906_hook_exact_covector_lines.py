"""Enumerate the complete admissible u families for full 8×6×4 core and C cap3."""
from fmm_a1902_hook_kernel_pilot import *
def canonical():
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 L=prep([[S[k0]for k0 in J]for J in (H[0],H[3])],[0,1,2])
 return [x[0]for x in L]
def iter_cases():
 M=canonical();O=sp.zeros(3,1)
 B0=sp.eye(3).columnspace()
 fs=[[[B0[0]],[sp.Matrix([-1,1,0]),sp.Matrix([-1,0,1])]],[[B0[1],B0[2]],[B0[0],B0[1]]],
     [[B0[1],B0[2]],[B0[0],sp.Matrix([0,1,-1])]],[[B0[0],B0[1]],[sp.Matrix([1,1,-1])]]]
 C=[(0,0,0,1),(0,0,1,0),(0,1,0,1),(1,0,-1,0)]
 for k,c in enumerate(C):
  j=k//2
  embed=lambda u,v: u.col_join(v) if j==0 else v.col_join(u)
  P,Q=[[mx(M[i],v)for v in sp.Matrix.hstack(*[U*sp.Matrix(c)for U in M[i]]).nullspace()]for i in [j,1-j]]
  a=sp.symbols('p:2');ps=[]
  for h in range(3):
   ai=iter(a)
   u=sp.Matrix([sp.Integer(1)if j==h else next(ai)for j in range(3)])
   V=sp.Matrix.vstack(*[u.T*A for A in P])
   G=sp.groebner([V.extract(I,J).det()for I,J in it.product(it.combinations(range(3),2),it.combinations(range(4),2))],*a)
   if list(G)==[1]:continue
   assert G.is_zero_dimensional
   for sol in sp.solve_poly_system(list(G),*a):
    ps.append(list(u.subs(dict(zip(a,sol)))))
  ps=canon(ps)
  if k in [0,1]:assert len(ps)==2
  else:assert len(ps)==2
  cases=[]
  for p0 in ps:
   p=sp.Matrix(p0);R=sp.Matrix.vstack(*[p.T*A for A in P]);assert R.rank()==1
   N=annih(R.T.columnspace()[0]);K=sp.Matrix.vstack(*[N*V.T for V in Q]).nullspace()
   cases.append([embed(p,O)]+[embed(O,q)for q in K])
  cases += [[embed(O,p)for p in L]for L in fs[k]]
  yield j, c, cases
def main():
 R=[]
 for j,c,H in iter_cases():
  D=dict(primary=j,c=c,subspaces=[[[str(v)for v in q]for q in V]for V in H])
  print(D);R.append(D)
 with open('FMM-A1906-hook-exact-covector-lines-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
