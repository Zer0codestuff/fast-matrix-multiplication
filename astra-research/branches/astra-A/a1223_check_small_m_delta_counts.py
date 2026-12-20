"""Small-size numerical deltas; the geometric proofs are in the audit note."""
from math import comb,ceil
for m in (6,7):
    R=8*m+4;r=R-6*m;p=m+6
    maximal_v=4 if m==6 else 6
    for v in range(m-4,maximal_v+1):
        assert v>=2 and p >= v+7
        assert 5*(2*m-v-6)>2*m-v
    assert 4*m+ceil((24*m+2)/5)>R
    assert 9*m>R and 12*m-18>R
    full=(m-1,r-p);square=(3*(m-2),m+1);virtual=(2*(m-2),m+1)
    normal_eigen=(2*(m-2),m+2)
    assert all(x>y for x,y in (full,square,virtual))
    if m==6:
        assert normal_eigen==(8,8)
        assert r-p==4 and 5*(m-2)==20
        assert m-5==1
    else:
        assert normal_eigen==(10,9)
        assert 5*(m-3)-4>m+2
    source=-4*m;target=3*m-2
    det=target-source
    assert R-det==p and 6*m-p>comb(5,2)
    assert (p-(m-1)-6)==1
    print(m,R,r,'det',det,'exclusive',p,'cap',6*m-p,'growth tight gap',5*(2*m-maximal_v-6)-(2*m-maximal_v))
assert comb(4,2)==6 and comb(5,2)==10
