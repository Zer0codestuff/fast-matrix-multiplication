"""Exact monomial audit of C41/C42, including partial transpose and extra cell."""
from random import Random
from itertools import product, permutations
from collections import Counter
import json

def primitive(a,b,mid,k,h):
    d=a-1
    j=k+h-(d if mid else 0)
    n=b if mid else b+d
    return j if 0<=j<n else None

def gadget(a,b,K,extra):
    d=a-1; s=b+d; L=s+b
    m=K*L+(b if extra else 0)
    slots=[(False,i,i*L) for i in range(K+extra)]
    slots += [(True,i,i*L+b) for i in range(K)]
    D={}
    for mi,i,oi in slots:
        for mo,j,oj in slots:
            for k in range(a):
                for h in range(s if mi else b):
                    v=k+h+oi-oj-(d if mo else 0)
                    got=v if 0<=v<(b if mo else s) else None
                    if mi==mo and i==j:
                        assert got==primitive(a,b,mi,k,h)
                    if (not mi and mo) or (mi==mo and i!=j):
                        assert got is None,(a,b,K,extra,mi,i,mo,j,k,h)
                    D[mi,i,mo,j,k,h]=got
    assert all(o+(s if mi else b)<=m for mi,_,o in slots)
    return D, slots

def verify_tensors():
    R=Random(4242); checked=0; crossed=0
    for _ in range(500):
        r=R.randrange(2,7)
        a,b,K=R.randrange(2,8),R.randrange(1,6),R.randrange(1,4)
        F,slots=gadget(a,b,K,True)
        d=a-1; s=b+d
        sig=[R.randrange(2) for _ in range(r)]
        local=[[(mi^t,i) for mi,i,_ in slots] for t in sig]
        pw=R.randrange(0,r+1)
        def pick():
            p=set(R.sample(range(r),pw))
            return [(j in p,R.choice([I for M,I in local[j] if M==(j in p)])) for j in range(r)]
        ti=pick(); to=ti if R.randrange(4)==0 else pick()
        for _ in range(64):
            crossed+=ti!=to; checked+=1
            r0=1
            for ax,((mi,i),(mo,j)) in enumerate(zip(ti,to)):
                k=R.randrange(a); h=R.randrange(s if mi else b)
                l=R.randrange(b if mo else s)
                if sig[ax]:
                    # J X^T J gives the dual primitive with unchanged A:
                    # reverse target right h in old output, target output l in old right.
                    old_out=(s if mi else b)-1-h
                    old_in=(b if mo else s)-1-l
                    z=F[not mo,j,not mi,i,k,old_in]
                    r0&=z==old_out
                else:
                    z=F[mi,i,mo,j,k,h]
                    r0&=z==l
                if ti==to:
                    assert ((z==old_out) if sig[ax] else (z==l))==(primitive(a,b,mi,k,h)==l)
            if ti!=to:
                assert not r0
    return dict(sampled_tensor_entries=checked,off_diag=crossed)

def verify_interleaving():
    configs=0; entries=0
    for a,b,K,extra in product(range(1,11),range(1,8),range(1,5),range(2)):
        D,_=gadget(a,b,K,extra)
        configs+=1; entries+=len(D)
    return dict(local_configs=configs,local_basis_coordinates=entries)

def verify_one_source():
    R=Random(41); configs=0; entries=0
    for _ in range(240):
        a=R.randrange(1,11)
        pool=sorted((bool(R.randrange(2)),R.randrange(1,10)) for __ in range(R.randrange(1,10)))
        off=[]; o=0; d=a-1
        for mi,b in pool:
            off.append(o); o+=b+d
        for i,(mi,bi) in enumerate(pool):
            for j,(mo,bj) in enumerate(pool):
                for k in range(a):
                    for h in range(bi+d if mi else bi):
                        z=k+h+off[i]-off[j]-(d if mo else 0)
                        z=z if 0<=z<(bj if mo else bj+d) else None
                        expected=primitive(a,bi,mi,k,h) if i==j else None
                        assert z==expected
                        entries+=1
        configs+=1
    return dict(univariate_configs=configs,univariate_basis_coordinates=entries)

if __name__=="__main__":
    print(json.dumps({**verify_one_source(),**verify_interleaving(),**verify_tensors()},indent=2))
