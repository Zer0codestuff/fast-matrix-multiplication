"""Recompute exact Koszul flattening block ranks, including small characteristic."""
from itertools import combinations
from pathlib import Path
from math import comb
import json
from replay_fixed_binary_packing_descent import BinaryField
from replay_odd_prime_relative_label_bank import ADD as A3, MUL as M3, NEG as N3, pw as P3
HERE=Path(__file__).parent

def field(p):
    if p==2:
        F=BinaryField(4,0b10011)
        return 16,lambda a,b:a^b,F.mul,lambda a:a,lambda a:F.pow(a,14)
    if p==3:
        return 81,lambda a,b:A3[a][b],lambda a,b:M3[a][b],lambda a:N3[a],lambda a:P3(a,79)
    return p,lambda a,b:(a+b)%p,lambda a,b:a*b%p,lambda a:(-a)%p,lambda a:pow(a,-1,p)
def rank(A,add,mul,neg,inv):
    P={}
    for v in A:
        for i in range(len(v)):
            b=v[i]
            if not b:continue
            if i not in P:
                c=inv(b)
                P[i]=[mul(a,c)for a in v];break
            o=P[i]
            v[i:]=[add(a,neg(mul(b,c)))for a,c in zip(v[i:],o[i:])]
    return len(P)
def fixture(neighbors,nrows,w,u,p,tamper=False):
    a=u+w-1;q=w-1
    cardinal,add,mul,neg,inv=field(p)
    assert a+nrows<=cardinal
    nodes=list(range(a))
    if tamper:nodes[-1]=nodes[0]
    c=list(range(a,a+nrows))
    powers=[[1]*w for _ in range(a)]
    for i,z in enumerate(nodes):
        for j in range(1,w):powers[i][j]=mul(powers[i][j-1],z)
    S=list(combinations(range(a),q));D=list(combinations(range(a),w))
    assert len(S)==comb(a,q)
    inds={s:j for j,s in enumerate(S)}
    result=[]
    for y,E in enumerate(neighbors):
        A=[]
        for W in D:
            for lane in range(w):
                row=[0]*(len(E)*len(S))
                for i,t in enumerate(W):
                    s=W[:i]+W[i+1:];j=inds[s]
                    for pos,x in enumerate(E):
                        k=mul(powers[t][lane],inv(add(nodes[t],neg(c[x]))))
                        if i%2:k=neg(k)
                        row[pos*len(S)+j]=add(row[pos*len(S)+j],k)
                A.append(row)
        got=rank(A,add,mul,neg,inv)
        expect=comb(a,q)*min(u,len(E))
        if not tamper:assert got==expect,(p,w,u,y,got,expect)
        result.append((got,expect))
    return result
def main():
    N=[[(x-1)%7 for x in range(i)]for i in [3,0,5,7,2,6,1]]
    # Affine-incidence graph of order3. Rows slope/intercept, columns x/y.
    M=[[3*a+(y-a*x)%3 for a in range(3)]for x in range(3)for y in range(3)]
    rows=0;rank_total=0;examples=[]
    for G,n,scope in [(N,7,'irregular'),(M,9,'affine_Q3')]:
        for p,w,u in [(2,2,1),(2,3,3),(3,4,2),(3,3,5),(17,2,7),(17,4,4),(2,1,3)]:
            data=fixture(G,n,w,u,p)
            r=sum(x for x,y in data);rank_total+=r;rows+=len(G)
            examples.append(dict(graph=scope,characteristic=p,width=w,u=u,rank=r))
    tamper=fixture(M,9,3,3,2,True)
    loss=sum(y-x for x,y in tamper)
    assert loss>0
    report=dict(examples=examples,verified_blocks=rows,sum_exact_block_ranks=rank_total,
                negative_control_repeated_node_rank_loss=loss)
    print(report)
    (HERE/'MASKED-MULTIPLICATION-GLOBAL-KOSZUL-LOWER-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
