#!/usr/bin/env python3
"""Signed block Gram kernel: exact rational spectral bounds on actual classical macro."""
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path('../astra-F/f303-replay').resolve()))
import check_macro_operator as R

def ldl(A):
 A=[list(map(Q,x))for x in A]
 n=len(A);out=[]
 for i in range(n):
    v=A[i][i];assert v>0
    out.append(v)
    for j in range(i+1,n):
      u=A[j][i]/v
      if u:
       for k in range(i+1,n):
          A[j][k]-=u*A[k][i]
 return out

def signed(T,qg,is_macro):
 A=np.asarray(T,dtype=np.int64)
 U,V,W=A[:,0],A[:,1],A[:,2]
 # Nonzero singular values of lifted signed pair Gram are those of
 # D^(1/2) (V V^T elementwise W W^T) D^(1/2).
 small=(V@V.T)*(W@W.T)
 ug=U@U.T
 if len(sys.argv)>1 and sys.argv[1]=='--reprice':
    m=len(T)
    def obj(x):
        a=np.exp(np.r_[x,0.0]/2)
        r,P=np.linalg.eigh(a[:,None]*small*a[None,:]);s,S=np.linalg.eigh(ug/a[:,None]/a[None,:])
        return np.log(r[-1])+np.log(s[-1]),P[:-1,-1]**2-S[:-1,-1]**2
    z=minimize(obj,np.zeros(m-1),jac=True,method='BFGS',options={'gtol':1e-10,'maxiter':300})
    a=np.exp(np.r_[z.x,0.0]);sc=100000
    weights=[int(round(x*sc))for x in a]
    av=np.array(weights)/sc
    gs=np.linalg.eigvalsh(av[:,None]**.5*small*av[None,:]**.5)[-1]
    gp=np.linalg.eigvalsh(ug/av[:,None]**.5/av[None,:]**.5)[-1]
    print('repriced',is_macro,weights,'r,s',gs,gp,flush=True)
    return {}
 row=json.loads(Path('D815-signed-block-gram-rational-weights.json').read_text())['macro' if is_macro else 'base']
 av=list(map(Q,row['weights']))
 assert len(av)==len(T) and min(av)>0
 gs,gp=Q(row['upper_pair']),Q(row['upper_unpaired'])
 A0=[[gs/av[i]*int(i==j)-int(small[i,j])for j in range(len(T))]for i in range(len(T))]
 x=ldl(A0)
 A1=[[gp*int(i==j)-sum(int(U[k,i])*int(U[k,j])/av[k] for k in range(len(T)))for j in range(U.shape[1])]for i in range(U.shape[1])]
 y=ldl(A1)
 assert gs*gp<qg*qg
 return dict(terms=len(T),signed_macro_upper=str(qg),pair_eigenvalue_upper=str(gs),
             singleton_eigenvalue_upper=str(gp),eigenvalue_product_upper=str(gs*gp),
             pair_LDL=len(x),unpaired_LDL=len(y),pair_min_approx=float(min(x)),unpaired_min_approx=float(min(y)))

def abssafe(eps,G,u):return G*eps*(1+1/u)

def main():
 S=list(zip(R.U,R.V,R.C));gs=(0,3,2,3,2,1,1)
 M=[tuple(R.kron(a,b) for a,b in zip(s,R.state(t,g))) for s,g in zip(S,gs) for t in S]
 assert R.brent(S,2)==64 and R.brent(M,4)==4096
 p=Q('4.551')
 v=signed(S,Q('5.197'),False)
 w=signed(M,p*p,True)
 if not v:return
 # A conservative independently certified absolute termwise bound for perturbation terms.
 # On macro scales use the full unsigned flattening <= 31; on one level <= 25/4.
 absb=Q(25,4);absm=Q(31)
 for X,a in [(S,absb),(M,absm)]:
     G=R.gram_rows(R.flatten(R.kernel(X)))
     x=ldl([[a*a*int(i==j)-z for j,z in enumerate(row)]for i,row in enumerate(G)])
     assert len(x)==len(G)
 # Explicit error prefactors, independently of any first-order approximation.
 finite=[]
 for d,q0,even,htail in [(1024,'4.585',17,37),(256,'4.686',18,38)]:
    u=Q(1,d)
    eta=(1+u)**10-1
    eps=(1+u)**5-1
    r=Q(q0)
    g=p*p
    assert g+absm*eta<r*r
    ratio=(eta/u)*absm/(g-1)
    assert 1+ratio<even
    gtail=Q('5.197')
    assert gtail+abssafe(eps,absb,u)<htail
    assert htail+ratio<even*r
    finite.append({'u':str(u),'eta':str(eta),'sqrt_g_plus_eta_G_upper':str(r),'prefactor':even})
 rec=dict(single=v,macro=w,input_and_output_paths_macro=[2,2,6],
     perturbation_absolute_coefficients_macro=str(absm),perturbation_absolute_coefficients_base=str(absb),
     power_base_u_to_zero=str(p), finite_u_tests=finite,
     brent_counts=[64,4096])
 Path('verify-D815-signed-block-gram-forward-error.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(json.dumps(rec))
if __name__=='__main__':main()
