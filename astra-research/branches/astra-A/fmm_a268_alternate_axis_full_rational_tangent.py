"""Full exact rational fixed-axis tangent of the 38-term active packet, compressed by pair independence."""
from fmm_a206_exact_native_basis_completion import *
from flint import nmod_mat
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
from collections import Counter
from itertools import product
import time

def rank1(a,b):
 return {(i*len(b)+j):x*y for i,x in enumerate(a) if x for j,y in enumerate(b) if y}

def compact0(T):
 B=[];V=[]
 for U in T:
    C=list(map(list,zip(*U)));d,X,Y=smith(C);m=len(U);X=np.array(X,dtype=object).T;Q=np.array([[d[i]*Y[i][j] for i in range(len(d))] for j in range(m)],dtype=object);
    assert np.array_equal(Q@X.T,np.array(U,dtype=object));B.append(np.array(X,dtype=np.int64));V.append(np.array(Q,dtype=np.int64))
 return B,V

def piv(A,p):
 B=nmod_mat(A.astype(np.int64).tolist(),p);R,r=B.rref(inplace=True);C=[]
 for i in range(r):
    C.append(next(j for j in range((C[-1]+1) if C else 0,R.ncols()) if R[i,j]));
 return C

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--fixed',choices='uvw',required=True);a=p.parse_args();start=time.monotonic()
 A=json.loads(a.seed.read_bytes());k0='uvw'.index(a.fixed);axis_order='uvw'[k0+1:]+'uvw'[:k0+1];T=[A[k][275:] for k in axis_order];r=len(T[0]);S,P=compact0(T);D=[Q.shape[1] for Q in P];d0=[len(v[0]) for v in T];prime=65521;ds=math.prod(D);n=r*(D[0]+D[1]);M=np.zeros((ds,n),dtype=np.int64);J=[0,r*D[0]];
 for k in range(2):
    u,v=(k+1)%3,(k+2)%3;Z=[]
    for i in range(r):
       C=rank1(P[u][i].tolist(),P[v][i].tolist());Z.append(C)
       for w in range(D[k]):
          for q,c in C.items():
             z=[0,0,0];z[k]=w;z[u],z[v]=divmod(q,D[v]);j=(z[0]*D[1]+z[1])*D[2]+z[2];M[j,J[k]+i*D[k]+w]=c
    C0=np.zeros((D[u]*D[v],r),dtype=np.int64)
    for i,q in enumerate(Z):
        for j,c in q.items():C0[j,i]=c
    assert nmod_mat(C0.tolist(),prime).rank()==r  # forces all fixed-axis tangent vectors to stay in old U/V factor spans
 M=M[np.any(M!=0,axis=1)];M=np.unique(np.vstack((M,-M)),axis=0);O=[]
 for row in M:
    if row[np.flatnonzero(row)[0]]>0:O.append(row)
 M=np.array(O,dtype=np.int64);P0=piv(M,prime);JC=piv(M[:,P0].T,prime);assert len(JC)==len(P0)
 K=[j for j in range(n) if j not in set(P0)];print(dict(compact_dims=D,rows=len(M),variables=n,rank=len(P0),nullity_head=len(K),elapsed=time.monotonic()-start),flush=True)
 B=fmpz_mat(M[np.ix_(JC,P0)].tolist());C=fmpz_mat(M[np.ix_(JC,K)].tolist());X=B.solve(C);N=[]
 for j,k in enumerate(K):
    v=[X[i,j] for i in range(len(P0))];den=math.lcm(*(int(x.denominator) for x in v));z=[0]*n;z[k]=den
    for i,b in enumerate(P0):z[b]=(-den//int(v[i].denominator))*int(v[i].numerator)
    g=math.gcd(*z);z=[v//g for v in z];assert not np.any(M.astype(object)@np.array(z,dtype=object))
    N.append(z)
 print(dict(stage='exact tangent',elapsed=time.monotonic()-start,directions=len(N)),flush=True)
 F=[];O=[0,r*D[0]]
 for z in N:
    W=[]
    for k in range(2):
        C0=np.array(z[O[k]:O[k]+r*D[k]],dtype=object).reshape(r,D[k])@S[k].T.astype(object);W.extend(int(x) for x in C0.ravel());
    g=math.gcd(*W);F.append([x//g for x in W]);
 X=np.array(F,dtype=np.float64).T;Y=np.concatenate([np.array(v,dtype=np.int64).ravel() for v in T[:2]]);Q=np.any(X!=0,axis=1);lin=linprog(np.zeros(X.shape[1]),A_ub=np.vstack((X[Q],-X[Q])),b_ub=np.concatenate((1-Y[Q],1+Y[Q])),bounds=(None,None),method='highs',options={'time_limit':10});
 mins=[]
 for t in np.flatnonzero(abs(Y)>1):mins.append([int(t),int(Y[t]),int(np.count_nonzero(X[t]))])
 out=dict(source=str(a.seed),axis_order=axis_order,fixed_axis=a.fixed,compact_dims=D,raw_dimensions=d0,prime=prime,rank_exact=len(P0),nullity_exact=len(K),Jacobian_rows=len(M),local_fixed_W_orbit_support_generators=[[(i,x) for i,x in enumerate(v) if x] for v in F],
      outlier_entries=mins,ternary_in_tangent_box_status=int(lin.status),ternary_in_tangent_box_numeric_solution=lin.x.tolist() if lin.success else None,
      scope='Exact fixed-axis tangent space; this is only the first-order locus. The optional continuous LP box is a numerical approximation to feasibility, not an actual decomposition or rigorous LP exclusion.' )
 with a.out.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
 print(dict(exact_directions=len(F),outliers=mins,LP=lin.status,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
