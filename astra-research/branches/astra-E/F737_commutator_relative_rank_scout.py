"""Look for better relative linear flattenings of the complete triangular commutator tensor."""
from F730_triangular_linear_rank_scout import *
from fractions import Fraction
def score(X,Y,Z):
    O=np.zeros(X.shape,dtype=np.int64)
    S=np.block([[O,X,Y],[-X,O,Z],[-Y,-Z,O]])
    K=np.block([[-Z,X+Z,Y],[Y-Z,Z,Z-Y]])
    return rank(K),rank(S)
def main():
    rng=np.random.default_rng(737);best=Fraction(0);witness=None
    for i in range(50000):
        a,b=rng.integers(1,8,size=2)
        def mat():
            mode=int(rng.integers(0,8))
            if mode<=1:return np.zeros((a,b),dtype=np.int64)
            if mode<=3:
                u=rng.integers(-1,2,size=(a,1),dtype=np.int64);v=rng.integers(-1,2,size=(1,b),dtype=np.int64)
                return u@v
            return rng.integers(-2,3,size=(a,b),dtype=np.int64)
        X,Y,Z=[mat()for _ in range(3)]
        if i%4==0:
            # Compression and rank-defect small graph patterns.
            k=rng.integers(0,a+1);l=rng.integers(0,b+1)
            for x in (X,Y,Z):x[k:,l:]=0
        h,r=score(X,Y,Z)
        if r and Fraction(h,r)>best:
            best=Fraction(h,r);witness=[x.tolist()for x in (X,Y,Z)]
            print(i,a,b,h,r,str(best),flush=True)
            if best>Fraction(6,5):break
    with open('F737-complete-commutator-relative-scout.json','w') as f:json.dump(dict(tests=i+1,best=str(best),witness=witness),f)
if __name__=='__main__':main()
