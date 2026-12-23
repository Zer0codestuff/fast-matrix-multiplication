#!/usr/bin/env python3
"""Exact independent workspace DP and reverse suffix-basis sanity replay."""
from itertools import product, combinations
from functools import lru_cache
from random import Random
import json

class Model:
    def __init__(self,n,q):
        self.n=n; self.q=q
        self.vs=tuple(product(range(q),repeat=n))
        self.S=self.states()

    @staticmethod
    def rk(U):
        r=0
        while len(U)>1:
            q = min(j for j in range(2,len(U)+1) if len(U)%j==0)
            z=len(U)
            while z>1:
                assert z%q==0
                z//=q
                r+=1
            return r
        return 0

    @lru_cache(None)
    def add(self,U,v):
        if v in U: return U
        return frozenset(tuple((x+t*y)%self.q for x,y in zip(w,v))
                         for w in U for t in range(self.q))

    def states(self):
        S={frozenset([self.vs[0]])}
        for v in self.vs:
            S|={self.add(U,v) for U in S}
        return tuple(sorted(S,key=self.rk))

    def suffix(self,tape):
        el=[]
        for t in range(len(tape)+1):
            U=self.S[0]; ids=[]; r=0
            for z,(k,v) in enumerate(tape[t:],t):
                if v not in U:
                    U=self.add(U,v)
                    ids.append(z)
                    r+=k=="w"
            el.append((r,tuple(ids)))
        return el

    def backward(self,tape,fw):
        basis=[]
        for t in range(len(tape)-1,-1,-1):
            _,v=tape[t]
            coeff=next((c for c in product(range(self.q),repeat=len(basis))
                        if tuple(sum(s*tape[j][1][i] for j,s in zip(basis,c))%self.q
                                 for i in range(self.n))==v),None)
            if coeff is None:
                basis=[t,*basis]
            elif any(coeff):
                a=max(j for j,c in zip(basis,coeff) if c)
                basis=[t,*[j for j in basis if j!=a]]
            assert tuple(basis)==fw[t][1]

    def dp(self,tape,expected):
        states={self.S[0]:0}
        for k,v in tape:
            if k=="w":
                states={U:r for U,r in states.items() if v in U}
                if not states: return False
            else:
                nxt={}
                for U,r in states.items():
                    V=self.add(U,v)
                    for W in self.S:
                        if W<=V: nxt[W]=min(nxt.get(W,99),max(r,self.rk(W)))
                states=nxt
        assert min(states.values())==expected
        return True

    def proof_check(self,tape,fw):
        for t,(r,basis) in enumerate(fw):
            know=self.S[0]
            for j in basis:
                k,v=tape[j]
                if k=="r": know=self.add(know,v)
            side_rank=self.rk(know)
            for j,(k,v) in enumerate(tape[t:],t):
                if k=="r": assert v in know
                if k=="w" and j in basis: know=self.add(know,v)
            assert self.rk(know)==side_rank+r

def main():
    rng=Random(573566)
    stats={"feasible":0,"infeasible":0,"suffix_cuts_compared":0,
           "dependent_read_tapes":0,"finite_fields":[2,3]}
    for n,q in ((2,2),(3,2),(3,3)):
        M=Model(n,q)
        if n==2:
            cases=(tuple(("w" if j in outs else "r",v) for j,v in enumerate(vs))
                   for outs in combinations(range(5),2)
                   for vs in product(M.vs,repeat=5))
        else:
            samples=[]
            for _ in range(850):
                k=rng.randrange(1,6)
                seq=['r']*k+['w']*rng.randrange(2,6)
                rng.shuffle(seq)
                samples.append(tuple((a,rng.choice(M.vs)) for a in seq))
            cases=iter(samples)
        for tape in cases:
            fw=M.suffix(tape)
            M.backward(tape,fw)
            M.proof_check(tape,fw)
            stats["suffix_cuts_compared"]+=len(fw)
            if M.dp(tape,max(r for r,_ in fw)):
                stats["feasible"]+=1
            else:
                stats["infeasible"]+=1
            g=[v for k,v in tape if k=="r"]
            U=M.S[0]
            for v in g: U=M.add(U,v)
            stats["dependent_read_tapes"]+=M.rk(U)<len(g)
    print(json.dumps(stats,indent=2))
if __name__=="__main__":
    main()
