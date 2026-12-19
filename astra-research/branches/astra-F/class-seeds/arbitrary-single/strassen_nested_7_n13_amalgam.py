#!/usr/bin/env python3
"""Find planted nested gadgets with two 4-cubes sharing one rank-one coordinate."""
from strassen_nested_7_n13_blocks import *
import sys

def matrix_rank(T):return [len(system_cols(x[m] for x in T)) for m in range(3)]

def coords(T,A):
    E={}
    for i,x in enumerate(A):
        y=1<<i
        while x:
            h=x.bit_length()-1
            if h not in E:E[h]=(x,y);break
            u,v=E[h];x^=u;y^=v
        assert x
    L=[]
    for x in T:
        y=0
        while x:
            h=x.bit_length()-1;u,v=E[h];x^=u;y^=v
        L.append(y)
    return L

def main():
    F=json.loads((H/'pair49_deep_removals_classified_n13_nested7.json').read_text());Z=[]
    for i in map(int,sys.argv[1:] or (19,96,167)):
        T=F[i]['terms'];R=F[i]['rank_type'];assert R==[7]*3 and len(T)==13
        q=[]
        for j,t in enumerate(T):
            I=[k for k in range(13) if k!=j]
            for K in combinations(I[1:],5):
                L=(I[0],*K);M=tuple(k for k in I if k not in L)
                U=[t]+[T[k] for k in L];V=[t]+[T[k] for k in M]
                if matrix_rank(U)!=[4]*3 or matrix_rank(V)!=[4]*3:continue
                A=[]
                for m in range(3):
                    B=[t[m]]
                    for W in (U,V):
                        for x in W[1:]:
                            if len(system_cols(B+[x[m]]))>len(B):B.append(x[m])
                    assert len(B)==7
                    A.append(B)
                X=list(zip(*(coords([x[m] for x in T],A[m]) for m in range(3))))
                assert all(x[m]==xor_words(A[m][k] for k in bits(X[j0][m])) for j0,x in enumerate(T) for m in range(3))
                assert all(all(x&112==0 for x in X[k]) for k in L) and all(all(x&14==0 for x in X[k]) for k in M)
                q.append({'anchor':j,'blocks':[L,M],'embedding':A,'terms':X})
        Z.append({'type':i,'witnesses':q});print(i,len(q),[(p['anchor'],p['blocks']) for p in q],flush=True)
    (H/'strassen_nested_7_n13_amalgam.json').write_text(json.dumps(Z,separators=(',',':'))+chr(10))
if __name__=='__main__':main()
