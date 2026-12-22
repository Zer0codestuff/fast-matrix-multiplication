from math import log,log2
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,check_tensor
check_tensor(STRASSEN)

def price(n):
    k=0;b=1
    best=n[0]*n[1]*n[2]
    while min(n)>4:
        s=sum(x.bit_length() for x in n)
        den=25*s
        num=2*den-n[0].bit_length()
        v=tuple((den*x+num-1)//num for x in n)
        assert all(w>=(u+1)//2 for w,u in zip(v,n))
        assert all(w<u for w,u in zip(v,n))
        k+=1;b*=7;n=v
        best=min(best,b*n[0]*n[1]*n[2])
    return best,k

def predicted(ray,N=20000):
    m=min(ray); S=sum(ray)
    ell=lambda t:log(2-(ray[0]-t)/(25*(S-3*t)))
    ans=S-3*m+log(7)*(m/N)*sum(1/ell((j+0.5)*m/N) for j in range(N))
    return ans

ans=[]
for ray in ((1,1,1),(1,2,4),(4,2,1)):
    exp=predicted(ray)
    checked=[]
    for bits in (16,32,64,128,256,512):
        n=tuple(2**(c*bits) for c in ray)
        cost,depth=price(n)
        normalized=log2(cost)/bits
        checked.append((bits,depth,normalized))
    assert abs(checked[-1][-1]-exp)<0.002
    ans.append({'ray':ray,'computed_limit_numerically':exp,'exact_price_log_summary':checked})
print(json.dumps({'Brent_eq':64,'fixtures':ans},indent=2))
