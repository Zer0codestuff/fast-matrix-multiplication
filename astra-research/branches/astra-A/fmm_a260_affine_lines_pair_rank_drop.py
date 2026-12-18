"""Exact rank-drop detection along verified affine families of 313-product algorithms."""
from fmm_a254_native313_fixed_output_full_rational_tangent import *
from fmm_a209_local_hensel_2adic import ev
from fmm_a06_quotient_flip import Elim
from fmm_a03_targeted_flips import render
from flint import fmpq_poly,fmpq,fmpz_poly
import math

def pairs(A,B):return np.einsum('ri,rj->ijr',A,B,optimize=False).reshape(A.shape[1]*B.shape[1],A.shape[0])

def bilides(C0,C1,C2,deg):
 values=[]
 for t in range(deg+1):
    V=(C0+t*C1+t*t*C2).tolist();values.append(int(fmpz_mat(V).det()))
 d=[]
 while values:d.append(values[0]);values=[q-p for p,q in zip(values,values[1:])]
 P=fmpq_poly([0]);Q=fmpq_poly([1]);c=1
 for i,x in enumerate(d):
    if i:Q*=fmpq_poly([-(i-1),1]);c*=i
    if x:P+=Q*fmpq(x,c)
 assert all(int(x.denominator)==1 for x in P.coeffs())
 return fmpz_poly([int(x.numerator) for x in P.coeffs()])

def exact_drop(A,D,t,k):
 W=[[[F(int(x))+t*int(y) for x,y in zip(u,v)] for u,v in zip(a,b)] for a,b in zip(A,D)];i,j=(k+1)%3,(k+2)%3;B=Elim([])
 def col(u,v):return {d*len(v)+e:x*y for d,x in enumerate(u) if x for e,y in enumerate(v) if y}
 for h,(u,v) in enumerate(zip(W[i],W[j])):
    w=col(u,v);z,q=B.reduce(w,trace=True)
    if not z:
        q[h]=F(1);J=[]
        for r in range(len(W[0])):
            if r==h:continue
            v0=[tuple(W[m][r]) for m in range(3)];c=q.get(r,0);v0[k]=tuple(u-c*v for u,v in zip(v0[k],W[k][h]));
            if all(any(v) for v in v0):J.append(tuple(v0))
        return J,h,q
    s=min(z);g=1/z[s];q[h]=F(1);B.hist[s]=({i:u*g for i,u in z.items()},{i:u*g for i,u in q.items()})
 return None

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('out',type=Path);p.add_argument('schemes',nargs='+',type=Path);p.add_argument('--seconds',type=int,default=80);a=p.parse_args();start=time.monotonic();assert len(a.schemes)%2==0
 F0=[];win=None;prime=65521;done=False
 for s1,s2 in zip(a.schemes[::2],a.schemes[1::2]):
    Z,Q=[json.loads(f.read_bytes()) for f in [s1,s2]];shape=Z['n'];A=[np.array(Z[k],dtype=np.int64) for k in ('u','v','w')];AA=[np.array(Q[k],dtype=np.int64) for k in ('u','v','w')];assert AA[0].shape==A[0].shape
    D=[u-v for u,v in zip(AA,A)];g=math.gcd(*(int(x) for v in D for x in v.ravel()));assert g>0;D=[w//g for w in D];K=np.where(np.any(D[0],axis=1)|np.any(D[1],axis=1)|np.any(D[2],axis=1))[0];R=[v[K] for v in A];S=[v[K] for v in D];
    q1=sum(ev([S[k] if k==j else R[k] for k in range(3)]) for j in range(3));q2=sum(ev([R[k] if k==j else S[k] for k in range(3)]) for j in range(3));q3=ev(S);V=dict(source=str(s1),other=str(s2),primitive_step_scale=g,changed_products=K.tolist(),exact_affine=not any(np.any(v) for v in (q1,q2,q3)),modes=[])
    if not V['exact_affine']:F0.append(V);continue
    for k in range(3):
       if time.monotonic()-start>a.seconds:break
       i,j=(k+1)%3,(k+2)%3;X0=pairs(A[i],A[j]);J=np.where(np.any(D[i],axis=1)|np.any(D[j],axis=1))[0];f=len(J);
       Z0=piv(X0.T,prime);assert len(Z0)==len(A[0])
       C=X0[Z0,:];Y=pairs(D[i][J],A[j][J])+pairs(A[i][J],D[j][J]);YY=pairs(D[i][J],D[j][J]);G=fmpz_mat(C.tolist()).solve(fmpz_mat(np.hstack((Y[Z0],YY[Z0])).tolist()));
       V1=[[G[int(i),k] for k in range(f)] for i in J];V2=[[G[int(i),k+f] for k in range(f)] for i in J];
       d=math.lcm(*(int(x.denominator) for V in [V1,V2] for a0 in V for x in a0));
       Y1=np.array([[int(w.numerator)*(d//int(w.denominator)) for w in row] for row in V1],dtype=object);Y2=np.array([[int(w.numerator)*(d//int(w.denominator)) for w in row] for row in V2],dtype=object)
       H=np.eye(f,dtype=object)*d;degree=sum(2 if np.any(Y2[:,k]) else 1 if np.any(Y1[:,k]) else 0 for k in range(f));
       P=bilides(H,Y1,Y2,degree) if f else fmpz_poly([1]);assert P[0] and P.degree()<=degree
       fac=P.factor();roots=[];rational=[]
       for u,w in fac[1]:
          if u.degree()==1:roots.append(F(-int(u[0]),int(u[1])))
       for t in sorted(set(roots)):
          c=exact_drop(A,D,t,k);rational.append(dict(parameter=str(t),rank_drop=c is not None))
          if c is None:continue
          J,i0,l=c;f=a.out.with_name(a.out.stem+'-RANK-DROP-EXACT.json');render(shape,J,f);win=dict(path=str(f),rank=len(J),integer=all(v.denominator==1 for w in J for u0 in w for v in u0),parameter=str(t),axis=k);break
       R0=dict(axis=k,affected_pair_columns=f,independent_minor_rows=Z0,degree=P.degree(),denominator=d,
             determinant_factor_degrees=[(u.degree(),w) for u,w in fac[1]],fractional_roots=rational,chosen_minor_polynomial=[str(v) for v in P.coeffs()]);V['modes'].append(R0)
       print({**{k:v for k,v in R0.items() if not isinstance(v,list)},'roots':rational,'elapsed':time.monotonic()-start},flush=True)
       if win:break
    F0.append(V)
    if win or time.monotonic()-start>a.seconds:break
 with a.out.open('x') as q:json.dump(dict(lines=F0,exact_rank_drop=win,scope='For complete affine lines and each completed paired-axis test, every rational rank drop must annul a certified exact square minor. All rational roots of that polynomial are tested by full exact paired-column elimination.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
