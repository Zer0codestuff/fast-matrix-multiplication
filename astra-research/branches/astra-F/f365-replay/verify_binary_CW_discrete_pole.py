from itertools import product, permutations
from pathlib import Path
import json

def fixture(q,k,anchors):
    D=q+2; N=4*k+9; MASK=(1<<N)-1
    def mul(a,b):
        ans=0
        while b:
            l=b&-b;ans^=a<<(l.bit_length()-1);b^=l
        return ans&MASK
    def inv(a):
        assert a&1
        b=1
        for i in range(1,N):
            if mul(a,b)>>i&1:b|=1<<i
        assert mul(a,b)==1
        return b
    def xsum(vals):
        a=0
        for x in vals:a^=x
        return a
    def dot(u,v):return xsum(mul(a,b) for a,b in zip(u,v))
    def sc(a,v):return [mul(a,x) for x in v]
    t=2;one_plus_t=3
    ip=inv(one_plus_t)
    M=[[1 if i==j else mul(t,ip) for j in range(q)] for i in range(q)]
    def gram(u,v):return dot(u,[dot(row,v) for row in M])
    S=[]
    for j in range(q):
        v=[int(i==j) for i in range(q)]
        for u in S:v=[a^b for a,b in zip(v,sc(gram(v,u),u))]
        norm=xsum(v)
        assert gram(v,v)==mul(norm,norm) and norm&1
        S.append(sc(inv(norm),v))
    assert [[gram(u,v) for v in S]for u in S]==[[int(i==j) for j in range(q)]for i in range(q)]
    ps=[[0]*q]+[[int(i==j) for i in range(q)]for j in range(q)]+[[t]*q]
    ps=[[dot(u,v) for u in S]for v in ps]
    # w_s=t*lambda_s', all regular.
    w=[mul(1^((q&1)*t),ip)]+[mul(t,ip)]*q+[ip]
    invlam=[(t//(a&-a))*inv(a//(a&-a)) for a in w]
    assert all(mul(a,b)==t for a,b in zip(w,invlam))
    assert xsum(w)==0
    assert [xsum(mul(ws,a[j]) for ws,a in zip(w,ps)) for j in range(q)]==[0]*q
    assert [[xsum(mul(ws,mul(a[i],a[j])) for ws,a in zip(w,ps))for j in range(q)]for i in range(q)]==[[t*int(i==j) for j in range(q)]for i in range(q)]
    L=[[[1]+[((a^b)<<k)&MASK for a,b in zip(p,ps[anchors[(m+1)%3]])]
        +[((invlam[s]<<(2*k))&MASK) if s==anchors[m] else 0] for s,p in enumerate(ps)]
        for m in range(3)]
    def val(x):return (x&-x).bit_length()-1 if x else N
    exact=0; base=2*k+1
    for a,b,c in product(range(D),repeat=3):
        J=[u for u in (a,b,c) if u]
        target=(J==[D-1]) or (len(J)==2 and J[0]==J[1]<=q)
        coeff=xsum(mul(w[s],mul(L[0][s][a],mul(L[1][s][b],L[2][s][c])))for s in range(D))
        assert val(coeff^(int(target)<<base))>=base+k
        # The exact rational tape has degrees by weights, not by t, and all
        # terms of weight >=4 are already identically absent term by term.
        degree=sum(0 if i==0 else 2 if i==D-1 else 1 for i in (a,b,c))
        if degree>=4:
            assert all(not (L[0][s][a] and L[1][s][b] and L[2][s][c]) for s in range(D))
        exact+=int(bool((coeff>> (base+k))&1))
    assert exact
    return dict(q=q,k=k,anchors=anchors,coefficients=D**3,exact_bias_support=exact)

cases=[fixture(q,k,a) for q in range(1,11) for k in (1,2,3,7,10)
       for a in ((0,1,q+1),(q+1,0,1))]
r=dict(status='PASS',cases=len(cases),coefficient_checks=sum(c['coefficients'] for c in cases),fixtures=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({a:b for a,b in r.items() if a!='fixtures'}))
