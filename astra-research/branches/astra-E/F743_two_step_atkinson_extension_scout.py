"""Explore cubic noncommuting Schur terms in a valid scalar bounded-rank family."""
from F730_triangular_linear_rank_scout import *
from fractions import Fraction
from itertools import combinations_with_replacement
MAT=np.array([[[0,1],[0,0]],[[0,0],[1,0]],[[0,0],[0,1]]],dtype=np.int64)
mons={s:i for i,s in enumerate(combinations_with_replacement(range(3),3))}
def constraints(L,R,left,right):
    l=len(left);r=len(right);u=L[0].shape[1];v=R[0].shape[0]
    A=np.zeros((10,v,u,3,l,r),dtype=np.int64)
    for i,j,k in itertools.product(range(3),repeat=3):
        A[mons[tuple(sorted((i,j,k)))],:,:,j]+=np.einsum('ip,qj->ijpq',R[i][:,left],L[k][right,:])
    return A.reshape(-1,3*l*r)
def schur(L,R,left,right):
    return sum(np.kron(R[i]@L[j],MAT[i]@MAT[j])for i,j in itertools.product(range(3),repeat=2))%P
def ef(L,R,left,right,X):
    r=L[0].shape[0];E=np.zeros((3,r,r),dtype=np.int64)
    for j in range(3):E[j][np.ix_(left,right)]=X[j]
    return sum(np.kron(R[i]@E[j]@L[k],MAT[i]@MAT[j]@MAT[k])for i,j,k in itertools.product(range(3),repeat=3))%P
def main():
    rng=np.random.default_rng(743);best=Fraction(0);trial=0
    for i in range(12000):
        m=int(rng.integers(2,10));rels=int(rng.integers(0,3*m));style=['simple','two','three','four','full'][i%5]
        U=gen(rng,m,rels,style);L=np.split(ns(U),3,axis=1)
        v=scout(L)
        if not v:continue
        h,r,R=v
        if r<6 or R[0].shape[0]*2 <=r or 2*m<=r:continue
        # Pad basis transformation inside V (change only via unimodular shears).
        if i%2:
            for j in range(r):
                u,w=map(int,rng.choice(r,2,replace=False));c=int(rng.choice([-1,1]))
                for l,q in zip(L,R):l[u,:]=(l[u,:]+c*l[w,:])%P;q[:,w]=(q[:,w]-c*q[:,u])%P
        left=sorted(rng.choice(r,int(rng.integers(1,r)),replace=False));right=sorted(set(range(r))-set(left))
        MAT0=schur(L,R,left,right);shape=(3,len(left),len(right))
        X=ns(constraints(L,R,left,right)).reshape(-1,*shape)
        if len(X)==0:continue
        Z=np.array([ef(L,R,left,right,x) for x in X])
        if not np.any(Z):continue
        trial+=1
        for j in range(8):
            w=rng.integers(-2,3,len(Z));h=rank(MAT0-np.einsum('i,ijk->jk',w,Z))
            if Fraction(h,r)>best:
                best=Fraction(h,r);print(i,m,r,h,str(best),'active_trials',trial,flush=True)
            if h>r:
                json.dump(dict(i=i,r=r,h=h,L=[l.tolist()for l in L],R=[a.tolist()for a in R],left=[int(j)for j in left],right=[int(j)for j in right],E=(np.einsum('i,iajk->ajk',w,X)%P).tolist()),open('F743-two-step-atkinson-positive.json','w'))
                return
    print('done',trial,str(best))
if __name__=='__main__':main()
