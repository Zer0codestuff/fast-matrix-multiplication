#!/usr/bin/env python3
"""Verify ambient isotropies fixing each rank47 seed, rather than root-to-seed switches."""
from pairframe_isotopies import *
from itertools import product

def mm(a,b):
    return sum(xor_words((b>>(4*j))&15 for j in bits((a>>(4*i))&15))<<(4*i) for i in range(4))

def inv(a):
    rows=[((a>>(4*i))&15)|(1<<(i+4)) for i in range(4)]
    for j in range(4):
        k=next(k for k in range(j,4) if rows[k]>>j&1);rows[j],rows[k]=rows[k],rows[j]
        for k in range(4):
            if k!=j and rows[k]>>j&1:rows[k]^=rows[j]
    q=sum((x>>4)<<(4*i) for i,x in enumerate(rows));assert mm(a,q)==mm(q,a)==33825
    return q

def main():
    conf=json.loads((H/'global_pairspan_switches.json').read_text())
    out={}
    for d in conf:
        name=d['name'];m=d['mode'];A=frame(d);S=read(name)
        P=tuple((m+j)%3 for j in (1,2,0))
        v0=[tuple(t[q] for q in P) for t in S];assert v0==list(zip(*(r[:47] for r in A)))
        ars=[]
        for typ,U in [('direct',A),('transpose',[[trans(x) for x in A[1]],[trans(x) for x in A[0]],[trans(x) for x in A[2]]])]:
            F,_=frames(A,U)
            for x,y,z,d0,*p in F:
                if p[47]!=47:continue
                assert not d0 and sorted(p[:47])==list(range(47))
                Q=(x,y,z);W=list(map(inv,Q))
                for i in range(48):
                    v=tuple(mm(mm(Q[k],A[k][i]),W[(k+1)%3]) for k in range(3))
                    assert v==tuple(r[p[i]] for r in U)
                ars.append({'flag':typ,'GL4':Q,'permutation':p[:47]})
        perm={tuple(a['permutation']) for a in ars};assert tuple(range(47)) in perm
        assert all(tuple(x[j] for j in y) in perm for x,y in product(perm,repeat=2))
        dct={'mode':m,'maps':ars,'unique_permutations':sorted(perm)}
        out[name]=dct
        print(name,len(ars),'perms',len(perm),flush=True)
    (H/'n9_seed_stabilizers.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))

if __name__=='__main__':main()
