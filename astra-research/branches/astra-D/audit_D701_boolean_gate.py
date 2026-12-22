"""Exact Z CNF gate with arbitrary degree, eight small-field local censuses."""
from itertools import product
from contextlib import redirect_stdout
from io import StringIO
import json
with redirect_stdout(StringIO()):
    from audit_D699_code_corridor_and_CNF import add,u,build,expand,check

def with_gates(cl,bits,sel,skip=()):
    T=build(cl,bits,sel)
    def mask(key,x,y,value):
        T[key]=[u(x),u(y),add(u(key),u('0'),-value)]
    for v,x in bits.items():
        if v in skip:continue
        p=('M',v); j=('G-p2',v); q=('G-q',v)
        d=('d',v); dp=('d-gate',v)
        r=('G-row',v); rp=('G-row2',v)
        z=1-x; w=x-1; wp=x
        T[p][0]=add(add(T[p][0],u(r),w),u(rp),-1)
        T[p][1]=add(T[p][1],u(dp))
        T[j]=[{j:1,r:1,rp:1},add(u(j),u(dp),z),u('0')]
        T[q]=[add(u(q),u(rp),wp),{q:1,d:1,dp:1},u('0')]
        mask(('G-maskz',v),j,dp,z)
        mask(('G-maskw',v),r,p,w)
        mask(('G-maskwp',v),rp,q,wp)
    return T

def expose(T,v,cl):
    B=T
    unchanged=expand(B)
    def shear(a,b,ax,op,c):
        assert B[a][3-ax-op]==B[b][3-ax-op]
        B[a][ax]=add(B[a][ax],B[b][ax],c)
        B[b][op]=add(B[b][op],B[a][op],-c)
        check(B);assert expand(B)==unchanged
    count=0
    for i,c in enumerate(cl):
        if v not in dict(c):continue
        s=dict(c)[v]
        shear(('M',v),('L',i,v),0,1,-s)
        shear(('ym',v),('yl',i,v),0,2,-s)
        count+=2
    return count

def replay(deg):
    bits={i:1 if i else 0 for i in range(deg+1)}
    cl=[[(0,-1 if i%2 else 1),(i+1,1)] for i in range(deg)]
    sel={i:i+1 for i in range(deg)}
    A=with_gates(cl,bits,sel)
    bits[0]=1
    B=with_gates(cl,bits,sel)
    check(A);check(B); assert expand(A)==expand(B)
    cnt=expose(A,0,cl)+expose(B,0,cl)
    touched={i for i in A if A[i]!=B[i]}
    expect={('M',0),('G-p2',0),('G-q',0),('ym',0),
            ('G-maskw',0),('G-maskz',0),('G-maskwp',0)}
    assert touched==expect
    assert expand({i:A[i] for i in touched})==expand({i:B[i] for i in touched})
    return dict(degree=deg,exposure_checks=cnt,central_exact_packet=len(touched))

local=[]
for p in (2,3,5,7,11,13,17,19):
    ok=[]
    for x,z,w,wp in product(range(p),repeat=4):
        if (wp-x)%p==(-1+z+wp)%p==(w+z)%p==(w*x)%p==0:
            ok.append((x,z,w,wp))
    assert ok==[(0,1,p-1,0),(1,0,0,1)]
    local.append(dict(field=p,exact_tuples=p**4,completions=ok))
print(json.dumps(dict(local_fields=local,signed_replay=[replay(d) for d in (0,1,3,8,19,43)]),indent=2))
