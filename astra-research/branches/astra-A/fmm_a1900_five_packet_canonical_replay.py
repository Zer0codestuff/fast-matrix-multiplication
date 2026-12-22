"""Replays the canonical closed proof; no Groebner/solve call."""
from fmm_a1881_native_slice_annihilator_screen import frame, span, prep, annih, sp, json, it
zero=sp.zeros
def FL(A):return sp.Matrix(list(A))
def bank(M):return sp.Matrix.hstack(*map(FL,M))
def mx(T, x):return sum((m*c for m,c in zip(T,x)),zero(*T[0].shape))
def kernel(M, side, q):
    E=sp.Matrix.hstack(*[(W if side=='C' else W.T)*sp.Matrix(q) for W in M])
    return [mx(M,v)for v in E.nullspace()]
def Cspan(M):return sp.Matrix.vstack(*M)
def Bspan(M):return sp.Matrix.hstack(*M)
def equal(V,W):
    return V.rank()==W.rank()==V.row_join(W).rank()
def project(M,U):return [U*W for W in M]
def vector(M,side):
    if side=='C': M=M.T
    return next(M[:,j]for j in range(M.cols)if any(M[:,j]))
def has_poly(m,A):
    return m.expand()in A or (-m).expand()in A
def main():
 x,y,z,t=sp.symbols('x y z t')
 W=[sp.Matrix([[x-z,0,-z,0],[-x-y+z,-x-y,z,x+y-z],[0,-x-y+t,0,x+y-z]]),
    sp.Matrix([[-t,y,-t,-y],[-t,z,-t,-x-y],[-x-y-t,0,-x-y+z-t,0]])]
 M=[[V.diff(c)for c in [x,y,z,t]]for V in W]
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for k,(b,c) in enumerate([([1,1,1],[1,1,1,1]),([1,-1,1],[1,1,-1,-1]),([1,1,1],[1,-1,-1,1])]):
    F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)]
    L=prep(F,[d0.index(d)for d in [8,6,4]])
    for j in range(2):
      assert equal(bank([sp.diag(*(b if j==0 else [1,1,1]))*W0*sp.diag(*c)for W0 in L[j][0]]), bank(M[j]))
    R.append(dict(block=k,B0=b,C=c))
 u,v,w=sp.symbols('u v w');p,q,r,s=sp.symbols('p q r s')
 for i,needed in enumerate([[w*(u-v)**2,u*(v+w)**2],[u*w*w,v*v*(u+v+w)]]):
    E=sp.Matrix.hstack(*[Q.T*sp.Matrix([u,v,w])for Q in M[i]])
    m=[E.extract(a,b).det().expand()for a,b in it.product(it.combinations(range(4),3),it.combinations(range(4),3))]
    assert all(has_poly(g,m)for g in needed)
 for i,needed in enumerate([[p*q,p*(q-s),p*(p+q-s),q*(p+r),q*(p+q-s),q*(p+r-s),p*q+q*r-r*s],
                            [(p+r)**2,s*(q-s),q*(q-s),p*q+q*r-r*s]]):
    E=sp.Matrix.hstack(*[Q*sp.Matrix([p,q,r,s])for Q in M[i]])
    m=[E.extract(a,b).det().expand()for a,b in it.product(it.combinations(range(3),2),it.combinations(range(4),2))]
    assert all(has_poly(g,m)for g in needed)
 BS=[[(0,0,1),(0,1,0),(1,0,0),(1,1,-1)],[(0,0,1),(0,1,-1),(1,-1,0),(1,0,0)]]
 CLINE=[[(0,0,0,1),(0,0,1,0)],[(1,0,-1,0),(0,1,0,1)]]
 CN=[[sp.Matrix(q)for q in cs]for cs in CLINE]
 N=[ [sp.eye(3)[:,0]*sp.eye(4)[0,:],sp.eye(3)[:,2]*sp.eye(4)[1,:]],
     [sp.eye(3)[:,0]*sp.Matrix([[0,-1,0,1]]),sp.ones(3,1)*sp.Matrix([[1,0,1,0]])] ]
 T=[
   sp.Matrix([[0,-y+z,0,-x],[-x-y,-y,-x-y+z,y]]),
   sp.Matrix([[-z,y,-z,-x],[-x-z,0,-x+y-z,0]]),
   sp.Matrix([[x-z,0,-z,0],[-x-y+z,-x-y,z,x+y-z]]),
   sp.Matrix([[-x+y,-x,y,x-y],[0,-x+z,0,x-y]]) ]
 # Inputs above are canonical complementary C-rank-one cuts; exact known projection templates.
 Qtest=[[x*(x+y),(x+y)*(y-z),x*(x+y-z),y*(x+y-z),(y-z)*(x+y-z)],
        [y*(x+z),x*(x+z),y*(x-y+z)],
        [y*z,z*(x+y),z*(x+y-z)],[(x-y)**2]]
 cases=[]
 for i in [0,1]:
    C0=sp.Matrix.hstack(*CN[i]);C1=sp.Matrix.hstack(*CN[1-i]);assert C0.row_join(C1).det()
    assert equal(bank(M[i]),bank(M[i]+N[i]))
    other_eval=sp.Matrix.hstack(*[vector(W0,'C')for W0 in N[1-i]]).T*C0
    assert all(sum(x!=0 for x in other_eval[j,:])==1 for j in range(2)) and other_eval.det()
    for b in BS[i]:
      P=kernel(M[i],'B',b);assert len(P)==2 and Bspan(P).rank()==2
      C=Cspan(P);assert (C.rank()==4)or all(C*k==zero(C.rows,1) for k in C.nullspace()) 
      assert all(C0.row_join(k).rank()==2 for k in C.nullspace())
    for c in CN[i]:
      P=kernel(M[i],'C',c);Q=kernel(M[1-i],'C',c)
      assert len(P)==3 and len(Q)==2 and Bspan(P).rank()==Bspan(Q).rank()==3
      assert all(N0*c==zero(3,1)for N0 in N[i])
      n=tuple(W0 for W0 in N[1-i]if W0*c==zero(3,1));assert len(n)==1
      m0=annih(Bspan(N[i]));d=vector(n[0],'C')
      assert any((m0*W0).T.row_join(d).rank()==2 for W0 in P)
      U=annih(vector(n[0],'B'));Q0=project(M[1-i],U)
      k=2*i+CN[i].index(c)
      assert equal(bank(Q0),bank([T[k].diff(v)for v in [x,y,z]]))
      assert all(has_poly(a,[T[k][:,J].det().expand()for J in it.combinations(range(4),2)])for a in Qtest[k])
      assert all(len(kernel(M[i],'B',b))==2 for b in BS[i])
      cases.append(dict(primary=i,C=list(c),quotient_template=str(T[k])))
 with open('FMM-A1900-five-packet-canonical-replay-result.json','x')as file:json.dump(dict(isotopies=R,canonical_cases=cases),file,indent=2,default=str)
 print('3 independently replayed core equivalences; direct projective minors, 4 distinct exceptional cuts, 4 quotient obstructions')
if __name__=='__main__':main()
