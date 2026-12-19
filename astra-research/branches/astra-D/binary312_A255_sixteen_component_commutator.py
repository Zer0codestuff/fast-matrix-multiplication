"""Finite exact commutator tests for the peeled size-12 core (all square pencil normalizations)."""
from binary312_small_rank_packets_complete6_replay import *
def prodM(A,B,m):
    return [xrow(v,B) for v in A]
def xrow(v,B):
    r=0
    for i in bits(v):r^=B[i]
    return r
def invM(A,n):
    X=[a|(1<<(n+i))for i,a in enumerate(A)]
    j0=0
    for j in range(n):
        k=next((k for k in range(j0,n)if X[k]>>j&1),None)
        if k is None:return None
        X[j0],X[k]=X[k],X[j0]
        for k in range(n):
            if k!=j0 and (X[k]>>j&1):X[k]^=X[j0]
        j0+=1
    assert [x&((1<<n)-1)for x in X]==[1<<i for i in range(n)]
    return [x>>n for x in X]
def plus(A,B):return [a^b for a,b in zip(A,B)]
def spanM(P,all=True):
    X=tuple([0]*len(P[0]));Y=[]
    for k in range(1,1<<len(P)):
        X=tuple(plus(X,P[(k&-k).bit_length()-1]));Y.append((k^(k>>1),X))
    return Y
def main():
    A=load_all()[0];U=[22,39,125,128,140,142,167,172,178,187,188,235,239,250,252,268]
    P=[A[i]for i in U];Q,n,_=peel(P);dim,V,R=compress(Q);T=exact(V)
    assert dim==(8,7,8)
    S=[[0]*8 for _ in range(7)]
    for i,j,k in T:S[j][i]^=1<<k
    best=0;arg=None;count=0
    for k,M in spanM(S):
        I=invM(M,8)
        if I is None:continue
        count+=1
        L=[prodM(I,s,8)for s in S]
        N=spanM(L)
        for t,(x,A0)in enumerate(N):
            for y,B0 in N[t+1:]:
                K=plus(prodM(A0,B0,8),prodM(B0,A0,8))
                q=len(Linear(K).p)
                if q>best:best=q;arg=(k,x,y,K)
                if best==8:break
            if best==8:break
        if best==8:break
    print('invertible',count,'max',best,'arg',arg,'LB',n+8+(best+1)//2,flush=True)
    Path('binary312_A255_sixteen_component_commutator_result.json').write_text(json.dumps(dict(ambient_dim=dim,peeled=n,invertible=count,maximum=best,witness=arg,lower=n+8+(best+1)//2),indent=2))
if __name__=='__main__':main()
