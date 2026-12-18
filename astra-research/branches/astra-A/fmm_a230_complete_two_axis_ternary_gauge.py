"""Exhaustive simultaneous two-axis unimodular search for a ternary 313 algorithm."""
from fmm_a229_complete_one_axis_ternary_gauge import *
from itertools import combinations

def inversion(M):
 Z=fmpz_mat(M.tolist());g=int(Z.det())
 if abs(g)!=1:return None
 P=Z.solve(fmpz_mat([[int(i==j) for j in range(len(M))] for i in range(len(M))]));
 assert all(int(P[i,j].denominator)==1 for i,j in product(range(len(M)),repeat=2))
 return np.array([[int(P[i,j].numerator) for j in range(len(M))] for i in range(len(M))],dtype=np.int64)

def constraints(T,k,kind):
 X=T[k]
 if kind=='rows':return X.transpose(0,2,1).reshape(-1,X.shape[1])
 return X.reshape(-1,X.shape[2])

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=75);p.add_argument('--basis-cap',type=int,default=12000);a=p.parse_args();start=time.monotonic();n,T=data0(a.seed);Q=[];win=None;plans=[]
 for k in range(3):
    j=(k+1)%3;h=(k+2)%3;S,_,_,_=feasible(constraints(T,h,'cols'));R,_,_,_=feasible(constraints(T,j,'rows'))
    m0=math.comb(len(S),n[k]);m1=math.comb(len(R),n[j]);plans.append((min(m0,m1),k,S,R,m0,m1))
 print([(k,m0,m1,len(S),len(R)) for l,k,S,R,m0,m1 in plans],flush=True)
 for _,k,S,R,m0,m1 in sorted(plans,key=lambda u:u[0]):
    if time.monotonic()-start>a.seconds:break
    j=(k+1)%3;h=(k+2)%3;A=T[k];checked=0;uni=0;nodes=0;cap=False;side=m1<m0;V=R if side else S;N=n[j] if side else n[k]
    for X in combinations(V,N):
       if checked>=a.basis_cap or time.monotonic()-start>a.seconds:cap=True;break
       checked+=1
       X=np.array(X,dtype=np.int64) if side else np.array(X,dtype=np.int64).T;I=inversion(X)
       if I is None:continue
       uni+=1
       if side:
          XI=np.einsum('rij,jk->rik',A,I,dtype=np.int64);C,_,_,_=feasible(XI.transpose(0,2,1).reshape(-1,n[k]));
          Lj,np0,flag,ps=search(C,S,n[k],4);nodes+=np0
          if flag:cap=True;continue
          if Lj is None:continue
          bP=np.array([C[v] for v,w,s in Lj],dtype=np.int64);aP=np.array([S[w]*s for v,w,s in Lj],dtype=np.int64).T
          U=list(T);U[k]=np.einsum('ij,rjk->rik',bP,XI,dtype=np.int64);U[j]=np.einsum('ij,rjk->rik',X,T[j],dtype=np.int64);U[h]=np.einsum('rij,jk->rik',T[h],aP,dtype=np.int64)
          basis=dict(first=bP.tolist(),second=X.tolist())
       else:
          XI=np.einsum('ij,rjk->rik',I,A,dtype=np.int64);C,_,_,_=feasible(XI.reshape(-1,n[j]));
          Lj,np0,flag,ps=search(R,C,n[j],4);nodes+=np0
          if flag:cap=True;continue
          if Lj is None:continue
          bP=np.array([R[v] for v,w,s in Lj],dtype=np.int64);aP=np.array([C[w]*s for v,w,s in Lj],dtype=np.int64).T
          U=list(T);U[k]=np.einsum('rij,jk->rik',XI,aP,dtype=np.int64);U[j]=np.einsum('ij,rjk->rik',bP,T[j],dtype=np.int64);U[h]=np.einsum('rij,jk->rik',T[h],X,dtype=np.int64)
          basis=dict(first=I.tolist(),second=bP.tolist())
       assert max(np.abs(w).max() for w in U)<=1
       m=len(T[0]);A0=[w.astype(np.int64).reshape(m,-1) for w in T];B0=[w.astype(np.int64).reshape(m,-1) for w in U];assert np.array_equal(ev(A0),ev(B0));
       f=a.out.with_name(a.out.stem+'-TERNARY-EXACT.json')
       with f.open('x') as q:json.dump(dict(n=n,m=m,**{z:B0[i].tolist() for i,z in enumerate('uvw')}),q,separators=(',',':'));q.write('\n')
       win=dict(path=str(f),axes=[k,j],bases=basis);break
    S0=dict(axes=[k,j],first_possible_bases=m0,second_possible_bases=m1,enumerated=checked,unimodular=uni,secondary_nodes=nodes,
            complete=not cap and checked==min(m0,m1),outcome=win);Q.append(S0);print(S0,flush=True)
    if win:break
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),results=Q,exact_ternary=win,scope='All simultaneous integer changes of two physical axes, fixing the third, on completed branches. Signed permutations of the independently enumerated basis are quotiented out exactly.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
