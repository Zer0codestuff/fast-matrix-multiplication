"""Independent endpoint check, using the corrected g≥m+3 stable dimension."""
for n in range(9,161):
    d=n-1
    m=max(5*n,((1<<d)+n)//d+1)
    r=2*m+n-2;p=m+n;R=(n+2)*m+n-2
    for rho in [d,d+1]:
        candidates=[]
        for q in range(1,d+1):
            # For this test use the explicit cost of optimally dispersing the few extra ranks.
            L=[]
            for a in range(max(0,rho-q),d+2):
                for b in range(max(a,n-q,0),p):
                    if d*a+(d-4)*b > 2*d*(d-1)-2*(d-1)*q:break
                    ext=b-a
                    if ext>=d:raise AssertionError
                    skew=(d-1)*a+ext*(d-2)-ext*(ext-1)//2
                    if skew<=b+d*(d-1)-(d-1)*q:
                        L.append((a,b))
            if L:candidates.append((q,L))
        assert candidates==([(1,[(d-1,d),(d,d)]),(2,[(d-2,d-1),(d-1,d-1)]),(3,[(d-3,d-2)])] if rho==d else [(1,[(d,d)]),(2,[(d-1,d-1)])])
    assert (d-1)+d*(r-(m+2))==d*m+(d-1)**2-2
    assert (n-1)*(m-3)-(m+n)>m+2
    assert (n-1)*(m-2)>m-1
    assert (n-1)*(m-1)-4>m+1
    stable_guaranteed=min(m+3,m+n-3)
    assert stable_guaranteed==m+3
    assert r-stable_guaranteed==m+n-5 < (n-3)*(m-2)
    assert 2*(m-2)>m+n-4
    assert (m+2)*(n-3)>3*(2*n-5)
    assert (n-4)*(m-2)>m+1
    assert 3*n*m>2*R and 2*(n-1)*m-6>R
    assert ((m-n)+r)-(-(d-1)*m)==(n+1)*m-2
    assert R-((n+1)*m-2)==p
    assert n*m-p>1<<d
    if n in [9,10,12,16,24,64,160]:
        print(n,m,'square gap', (n-3)*(m-2)-(m+n-5), 'virtual gap',(n-4)*(m-2)-(m+1))
