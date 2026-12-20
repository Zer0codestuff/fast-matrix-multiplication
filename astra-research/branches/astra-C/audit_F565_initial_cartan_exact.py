"""Exact integer checks around the smallest and larger F565 physical regimes."""
def parts(n, maximum, slots):
    if n==0:
        yield (0,)*slots
        return
    if slots==0: return
    for a in range(min(n,maximum),1-1,-1):
        for p in parts(n-a,a,slots-1): yield (a,)+p
for n in range(9,129):
    d=n-1
    lower=[]
    for a in range(3):
        for b in range(1,2*d+1):
            rho,l=d+a,d+b
            if l<rho or d*a+(d-4)*b>2*d: continue
            mn=min(sum((d-i)*v for i,v in enumerate((rho,)+es,start=1))
                   for es in parts(l-rho,rho,d-1))
            if mn<=l+d*(d-1): lower.append((rho,l,mn))
    assert lower==[(d,d+1,d*d-2),(d+1,d+1,d*d-1)], (n,lower)
    assert n*(n+1)//2>2*n+2
    m=max(5*n,((1<<(n-1))+n)//(n-1)+1)
    for M in (m,m+1,m+101):
        R=(n+2)*M+n-2
        assert (n-1)*M-n>1<<(n-1)
        assert 2*n*M-6>R
        assert (n+3)*M>R
        assert (5*n+11)*M>5*R
print("n=9..128: all physical Cartan integer profiles and minimal-width bounds exactly replayed.")
