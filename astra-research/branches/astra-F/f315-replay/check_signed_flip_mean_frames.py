from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
anc=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(anc/'astra-F'/'f295-replay'))
from check_strassen_valuation import U,V,C,brent

def matrix(rows,cols,f):return [[f(i,j) for j in range(cols)] for i in range(rows)]
def sumM(ls):
    first=ls[0]
    return matrix(len(first),len(first[0]),lambda i,j:sum(x[i][j] for x in ls))
def G(t,g):
    a,b,c=t;p,h,q,r,k,z=g
    def ss(m,i):return -1 if m*i else 1
    aa=[a[(i^p)*2+(j^h)]*ss(r,i)*ss(k,j) for i,j in product(range(2),repeat=2)]
    bb=[b[(i^h)*2+(j^q)]*ss(k,i)*ss(z,j) for i,j in product(range(2),repeat=2)]
    cc=[c[(i^q)*2+(j^p)]*ss(z,i)*ss(r,j) for i,j in product(range(2),repeat=2)]
    return aa,bb,cc
def outer(w,scale=1):return [[scale*x*y for y in w]for x in w]
def avg(a):
    s=sumM(a);return [[F(x,len(a))for x in r]for r in s]
def diagonal(X):
    assert all(not x for i,row in enumerate(X)for j,x in enumerate(row)if i!=j)
    return [X[i][i] for i in range(len(X))]
def trace(X):return sum(r[i] for i,r in enumerate(X))
def check_fams(banks):
    K=[]
    for x in range(4):
        for j in range(2):
            arr=[[outer(t[j],abs(t[2][x])) for t in s] for s in banks]
            assert max(trace(m)for p in arr for m in p)==2
            di=diagonal(avg([sumM(a)for a in arr]))
            assert sorted(di)==[F(3,4),F(3,4),F(7,4),F(7,4)]
            K.append(arr)
    def wide(t,j,k):
        a,b,c=t;d=1 if j in (0,5,6) else 2
        if k==0:return outer(c,F(1,d))
        return outer([x*y for x in a for y in b],d)
    Q=[[wide(t,j,0)for j,t in enumerate(s)]for s in banks]
    W=[[wide(t,j,1)for j,t in enumerate(s)]for s in banks]
    sq=[2,4]
    ds=[]
    for j,fam in enumerate((Q,W)):
        d=diagonal(avg([sumM(a)for a in fam]));ds.append(sorted(set(d)))
        assert max(trace(m)for p in fam for m in p)==sq[j]
    assert ds==[[F(2)],[F(5,4),F(9,4)]]
    return K,Q,W
def fixture(T,B):
    aa,bb=T[4],T[51]
    checks=0
    for a,b in product(aa,bb):
        n=len(b)
        nz={(i*n+k,j*n+l):x*y
            for i,ar in enumerate(a)for j,x in enumerate(ar)if x
            for k,br in enumerate(b)for l,y in enumerate(br)if y}
        diag={i:x for (i,j),x in nz.items()if i==j}
        assert all(x>0 for x in diag.values()) and sum(diag.values())<=B*B
        assert all(i in diag and j in diag for i,j in nz)
        if diag:
            h=min(diag);d=diag[h]
            # Rank-one symmetric PSD iff aa^T for the pivot column / d;
            # hence the exact second-moment identity L^2=tr(L)L.
            assert all(nz.get((i,j),0)*d==nz.get((i,h),0)*nz.get((j,h),0)
                       for i,j in product(diag,repeat=2))
        checks+=1
    return checks
def main():
    s=list(zip(U,V,C))
    banks=[[G(t,g)for t in s]for g in product(range(2),repeat=6)]
    assert sum(brent(s,2)for s in banks)==4096
    K,Q,W=check_fams(banks)
    checks=fixture(K[4],2)+fixture(Q,2)+fixture(W,4)
    assert 320*4096+600 < 2**24/4
    print(json.dumps(dict(status='PASS',physical_orientations=64,exact_signed_Brent_equations=4096,
                          signed_max_entry_mean_caps=['7/4','7/4'],signed_Frobenius_mean_caps=['2','9/4'],
                          max_entry_atom_caps=[2,2],Frobenius_atom_caps=[2,4],
                          two_level_exact_psd_square_checks=checks),indent=2))
if __name__=='__main__':main()
