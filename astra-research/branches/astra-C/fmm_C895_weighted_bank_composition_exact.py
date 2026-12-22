"""Integration replay: literally use the C892 tape on the C893 support-union cover."""
from pathlib import Path
from itertools import product
p=Path(__file__).with_name("fmm_C892_code_thin_exact.py")
exec(p.read_text().split("\nlocal()\n")[0])
def subgroups(C,L):
    d=len(C).bit_length()-1
    assert len(set(C))==1<<d and 0 in C
    assert all(x^y in C for x,y in product(C,repeat=2))
    assert max(x.bit_count() for x in C)<=L-d
    N=1<<L
    S={t for t in range(N) if any(c and not c&t for c in C)}
    groups=[]
    for t in range(N):
        if t not in S: H=[c&t for c in C]
        else:
            c=next(c for c in C if c and not c&t)
            free=[1<<i for i in range(L) if not c>>i&1][:d]
            assert len(free)==d
            H=[sum(q for j,q in enumerate(free) if x>>j&1) for x in range(1<<d)]
        assert len(set(H))==len(C)
        assert all(t^x in S for x in H if x)
        groups.append(H)
    return S,groups

def integrate(C,L,w,full):
    N=1<<L;k=len(C);m=int(k**0.5); assert m*m==k
    W=words(m,w)
    S,Hs=subgroups(C,L); bank=set()
    compiled=output_count=0; Dset=set()
    if full: checked=bytearray(N*N)
    for t,H in enumerate(Hs):
        seen=set()
        for a in range(N):
            if a in seen:continue
            rr=[a^x for x in H];cc=[x^t for x in rr]
            assert len(set(rr))==len(set(cc))==k
            assert not seen.intersection(rr)
            seen.update(rr)
            Dset.update(t^x for x in H if x)
            if (not full) and ((a*17+t*31)%257): continue
            # This function is loaded verbatim from the original C892 test script.
            G,P,E=code_gates(rr,cc,W,w)
            assert len(G)+len(P)==k+(w-1)*m
            for i,(r,c) in enumerate(zip(rr,cc)):
                assert r^c==t
                if full:
                    assert not checked[r*N+c];checked[r*N+c]=1
                for z,coef in E[i].items():
                    assert z[0]^z[2] in S and abs(coef)==1
                    bank.add(z)
                output_count+=1
            compiled+=1
        assert len(seen)==N
    if full:assert sum(checked)==output_count==N*N
    assert Dset<=S and len(bank)<=N*len(S)*w*w
    print(f"N={N} w={w} code={k}: all {N} H_t and coset partitions pass; {compiled} groups with literal C892 tape, {output_count} exact outputs, {len(bank)} distinct physical lane keys of cap {N*len(S)*w*w}; actual differences {len(Dset)} contained in S {len(S)}")

integrate([0,0b001111,0b111100,0b110011],6,3,True)
K=[x for x in range(1,16) if x not in (1,2,4,8,15)]
C=[sum(((x&c).bit_count()%2)<<j for j,c in enumerate(K)) for x in range(16)]
integrate(C,10,5,False)
