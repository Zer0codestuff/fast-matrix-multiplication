"""Exhaustive unimodular gauge search in one physical index for a ternary rank313 algorithm."""
from fmm_a226_global_bases_small_coeffs import *
from flint import fmpz_mat
import math

def canonical(T):
 return sorted({tuple(w if next(x for x in w if x)>0 else -w) for w in T if np.any(w)})

def feasible(T):
 D=T.shape[1];C=np.array(canonical(T),dtype=np.int64);H=[]
 for i in range(D):
    p=tuple(int(j==i) for j in range(D))
    if np.any(np.all(C==p,axis=1)):H.append(p)
 if len(H)<D:
    for r in C:
       if fmpz_mat([list(t) for t in H]+[r.tolist()]).rank()>len(H):H.append(tuple(map(int,r)))
       if len(H)==D:break
 assert len(H)==D and fmpz_mat([list(t) for t in H]).rank()==D
 M=fmpz_mat([list(q) for q in H]).solve(fmpz_mat([[int(i==j) for j in range(D)] for i in range(D)]));g=math.lcm(*(int(M[i,j].denominator) for i in range(D) for j in range(D)))
 assert g>0
 V=np.array([[int(M[i,j].numerator)*(g//int(M[i,j].denominator)) for j in range(D)] for i in range(D)],dtype=np.int64);assert np.array_equal(np.array(H)@V,g*np.eye(D,dtype=np.int64))
 Z=np.array(list(product((-1,0,1),repeat=D)),dtype=np.int64)@V.T;Z=Z[np.all(Z%g==0,axis=1)]//g
 C0=[]
 for a0 in range(0,len(Z),256):
    M=Z[a0:a0+256];ok=np.max(np.abs(M@C.T),axis=1)<=1
    C0.extend(M[ok])
 G=np.array(canonical(C0),dtype=np.int64);return G,H,g,len(Z)

def search(R,S,d,line_limit):
 P=R@S.T;K=[(i,j,1 if P[i,j]==1 else -1) for i,j in zip(*np.where(np.abs(P)==1))];nr,ns=len(R),len(S)
 zr=[sum(1<<int(j) for j in np.flatnonzero(P[i]==0)) for i in range(nr)];zs=[sum(1<<int(i) for i in np.flatnonzero(P[:,j]==0)) for j in range(ns)]
 pairs=[[(j,1 if P[i,j]==1 else -1) for j in np.flatnonzero(np.abs(P[i])==1)] for i in range(nr)];nodes=0;bad=set();tm=time.monotonic();cap=False
 def rec(U,V,J):
    nonlocal nodes,cap
    nodes+=1
    if nodes%512==0 and time.monotonic()-tm>line_limit:cap=True;return None
    n=len(J)
    if n==d:return J
    if min(U.bit_count(),V.bit_count())<d-n:return None
    key=U,V,n
    if key in bad:return None
    while U:
       b=U&-U;U^=b;i=b.bit_length()-1
       if U.bit_count()+1<d-n:break
       for j,s in pairs[i]:
          if not(V>>j&1):continue
          X=U&zs[j];Y=V&zr[i]
          if min(X.bit_count(),Y.bit_count())<d-n-1:continue
          q=rec(X,Y,J+[(i,int(j),s)])
          if q:return q
          if cap:return None
    bad.add(key)
    return None
 J=rec((1<<nr)-1,(1<<ns)-1,[]);return J,nodes,cap,len(K)

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=10);a=p.parse_args();n,T=data0(a.seed);Q=[];win=None
 for k in range(3):
    j=(k+2)%3;d=n[k];
    if np.max(np.abs(T[(k+1)%3]))>1:
        Q.append(dict(axis=k,dim=d,complete=True,ternary=False,blocked='unchanged physical factor has a nonternary entry'));continue
    A=T[k];B=T[j];C=A.transpose(0,2,1).reshape(-1,d);D=B.reshape(-1,d);R,H,r0,n0=feasible(C);S,I,s0,n1=feasible(D)
    J,steps,cap,npairs=search(R,S,d,a.seconds);W=dict(axis=k,dim=d,rows=len(R),columns=len(S),integer_points_by_independent_constraints=[n0,n1],matching_pairs=npairs,
        independent_constraints_for_rows=H,independent_constraints_for_columns=I,nodes=steps,complete=not cap,ternary=J is not None)
    if J is not None:
        X=np.array([R[i] for i,j,e in J],dtype=np.int64);Y=np.array([S[j]*e for i,j,e in J],dtype=np.int64).T;assert np.array_equal(X@Y,np.eye(d,dtype=np.int64))
        U=list(T);U[k]=np.einsum('ij,rjk->rik',X,A,dtype=np.int64);U[j]=np.einsum('rij,jk->rik',B,Y,dtype=np.int64)
        assert max(np.abs(w).max() for w in U)<=1
        m=len(T[0]);A0=[w.astype(np.int64).reshape(m,-1) for w in T];B0=[w.astype(np.int64).reshape(m,-1) for w in U];assert np.array_equal(ev(A0),ev(B0));
        f=a.out.with_name(a.out.stem+'-TERNARY-EXACT.json')
        with f.open('x') as q:json.dump(dict(n=n,m=m,**{z:B0[i].tolist() for i,z in enumerate('uvw')}),q,separators=(',',':'));q.write('\n')
        W.update(basis=X.tolist(),dual_basis=Y.tolist());win=str(f)
    Q.append(W);print({k:v for k,v in W.items() if not isinstance(v,list)},flush=True)
    if win:break
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),results=Q,exact_ternary=win,scope='Complete all integer unimodular changes of just one of the three global physical spaces when marked complete; no simultaneous two-axis gauge claim.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
