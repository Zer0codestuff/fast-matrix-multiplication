"""Small ternary lifts of the abstract nine-to-eight binary packet identities."""
import json
from itertools import product,combinations
from pathlib import Path
from collections import defaultdict,Counter
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from binary312_trade_census import bits
from binary312_small_rank_packets_complete6_replay import exact_small,compress
C0=Path('binary312_small_rank_packets_complete9_exceptions_result.json')
D0=Path('binary312_small_rank_packets_complete9_template_lifts_result.json')

class CNF:
    def __init__(self):self.n=0;self.clauses=[]
    def new(self):self.n+=1;return self.n
    def add(self,*a):self.clauses.append(list(a))
    def xor(self,a,b):
        x=self.new()
        self.add(a,b,-x);self.add(-a,-b,-x);self.add(-a,b,x);self.add(a,-b,x)
        return x
    def half(self,L):
        k=len(L)
        assert k>0 and k%2==0
        if k==2:self.add(*L);self.add(*(-t for t in L))
        else:
            c=CardEnc.equals(lits=L,bound=k//2,top_id=self.n,encoding=EncType.seqcounter)
            self.n=c.nv;self.clauses+=c.clauses

def min_core(P):
    S=list(range(len(P)))
    for n in range(2,len(P)):
        for I in combinations(S,n):
            R=[tuple(P[i])for i in I]
            d,B,K=compress(R)
            if max(d)>=n:continue
            from binary312_trade_census import exact
            Z=exact_small(d,tuple(sorted(exact(B))),n-1)
            if Z is not None:return I
    return S
def lift2(P,Q):
    F=CNF();P=[tuple(p)for p in P];Q=[tuple(p)for p in Q]
    C=defaultdict(list);T=[]
    for j,p in enumerate(P+Q):
        A=[[(q,F.new()) for q in bits(x)]for x in p]
        T.append(A)
        for h in (0,1):F.add(-A[h][0][1])
        for (i,u),(k,v),(l,w) in product(*A):
            s=F.xor(F.xor(u,v),w);C[i,k,l].append(-s if j>=len(P)else s)
    for V in C.values():F.half(V)
    with Solver(name='cadical195',bootstrap_with=F.clauses) as U:
        if not U.solve():return False,dict(vars=F.n,clauses=len(F.clauses))
        K=set(x for x in U.get_model()if x>0)
    W=[tuple(tuple((i,1-2*(v in K))for i,v in row)for row in t)for t in T]
    check=Counter()
    for j,w in enumerate(W):
        sign=1 if j<len(P)else -1
        for (a,x),(b,y),(c,z) in product(*w):check[a,b,c]+=sign*x*y*z
    assert not any(check.values())
    info=dict(vars=F.n,clauses=len(F.clauses),LHS=W[:len(P)],RHS=W[len(P):],equations=len(check))
    return True,info
if __name__=='__main__':
    A=json.loads(C0.read_bytes())['abstract_leq8'];R=[]
    for j,p in enumerate(A):
        P=p['initial'];Q=p['solution'];m=min_core(P)
        r,k=lift2(P,Q)
        out=dict(profile=j,tag=p['tag'],format=p['shape'],min_decreasing_subpacket=list(m),pure_nine=len(m)==9,lift=r,**k)
        R.append(out)
        print(j,p['tag'][0],p['shape'],'core',m,'ternary exact',r,flush=True)
    D0.write_text(json.dumps(R,indent=2)+'\n')
