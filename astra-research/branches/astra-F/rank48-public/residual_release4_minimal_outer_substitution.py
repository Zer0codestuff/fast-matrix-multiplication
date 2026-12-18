#!/usr/bin/env python3
'''Exact projection witness for minimal four outer-C terms in the single (3,3,2) release orbit.'''
from residual_release4_rank20_pencil_sat import prepare,D
from itertools import product,permutations
from find_rank3_completion import system,solve
from residual_structure import rank,xor_words
import sys,json

def mul(L,q):return xor_words(x for i,x in enumerate(L) if q>>i&1)
def dual(B):
    X=system(B);U=[solve(X,1<<i) for i in range(2)]
    return [sum((v>>j&1)<<i for i,v in enumerate(U)) for j in range(2)]
def compatible(W):
    B={}
    for x in W:
        q=x>>8;r=x&255
        while q:
            j=q.bit_length()-1
            if j not in B:B[j]=(q,r);break
            p,t=B[j];q^=p;r^=t
        else:
            if r:return None
    D0=[]
    for j in range(3):
        q,r=B.get(j,(0,0));D0.append(r^mul(D0,q&((1<<j)-1)))
    return D0

def main(n='4x4x4_48_201'):
    R,I,BB,ds,Q,G=prepare(n);A=sum(G,[]);B0=list(permutations((1,2,3),2));report=[]
    assert ds==[11,11,10]
    for L0,L1 in product(B0,repeat=2):
        T=[];witness=None;ct=0
        for L,g in zip((L0,L1),G):
            X,Y,_=zip(*g)
            T.extend([[mul(X,x),mul(Y,y)] for x,y in zip(L,dual(L))])
        for k in product(range(2),repeat=4):
            U=[[t[m] for m,t in zip(k,T) if m==j] for j in range(3)]
            if any(compatible(X) is None for X in U):continue
            for J in product(range(3),repeat=4):
                V=[X+[t[m] for m,t in zip(J,A) if m==j] for j,X in enumerate(U)]
                W=[compatible(X) for X in V]
                if any(x is None for x in W):continue
                f=lambda x,m:(x&255)^mul(W[m],x>>8)
                assert all(not f(t[m],m) for t,m in zip(T,k)) and all(not f(t[m],m) for t,m in zip(A,J))
                if witness is None:witness=(k,J,W)
                ct+=1
        report.append({'ordered_outer_bases':[L0,L1],'candidate_outer_AB':T,'count':ct,'projection_witness':witness})
    print(n,I,'compatible basis patterns',sum(bool(v['count']) for v in report),'of',len(report),'outstanding',[v['ordered_outer_bases'] for v in report if not v['count']],flush=True)
    (D/(n+'_release4_minimal_outer_substitution.json')).write_text(json.dumps(report,separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
