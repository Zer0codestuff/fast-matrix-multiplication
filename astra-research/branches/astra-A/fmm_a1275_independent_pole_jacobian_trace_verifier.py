"""Independent kernel witness recount and binary Jacobian rank for one pole seed."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
def load(path):
    D=json.loads(Path(path).read_text());return [[{k:Q(v)for k,v in V}for V in F]for F in D['formula']]
def rankbits(L):
    P={}
    for x in L:
        while x:
            k=x.bit_length()-1
            if k not in P:P[k]=x;break
            x^=P[k]
    return len(P)
def rank_mod2(S):
    W=(1296,36,1)
    def cols():
        for F in S:
            for h in range(3):
                a,b=(h+1)%3,(h+2)%3
                x=sum(1<<(W[a]*j+W[b]*k)for j,v in F[a].items()for k,w in F[b].items()if v.numerator%2 and w.numerator%2)
                for i in range(36):yield x<<(i*W[h])
    assert all(v.denominator%2 for F in S for A in F for v in A.values())
    return rankbits(cols())
def verify_trace_kernel(S,B):
    for K in B:
        T=co.defaultdict(Q);H=co.defaultdict(Q)
        for t,b in K:
            i,j=divmod(t,108);h,k=divmod(j,36)
            F=S[i].copy();F[h]={k:Q(b)}
            for q in it.product(*F):
                a=F[0][q[0]]*F[1][q[1]]*F[2][q[2]]
                T[q]+=a
                if q[0]%6==q[1]//6 and q[1]%6==q[2]//6 and q[2]%6==q[0]//6:H[i]+=a
        assert not any(T.values()) and not any(H.values())
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);B=H['kernel']
    verify_trace_kernel(S,B)
    R=rank_mod2(S)
    print('independent mod2 rank',R,'target',H['modular_rank'],'exact trace-null vectors',len(B),flush=True)
    # Pivots originally make directions triangular by last variable; exact independence.
    assert len({max(j for j,x in K)for K in B})==len(B)
    if R!=H['modular_rank']:raise SystemExit('rank lower at 2; need odd-prime replay')
    assert R+len(B)==108*len(S)
if __name__=='__main__':main()
