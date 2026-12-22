from math import sqrt
from check_three_level_operator import *
sys.path.insert(0,'f303-replay');from check_macro_operator import spectral_probe,gram_rows
E=build_and_certify()
def sector(B,g,e,f,sign=1):
    n=len(B);I=[i for i in range(n) if i<(i^g)]
    return [[[(sum((-1)**(e*l+f*r)*B[x][i^(g*l)][j^(g*r)] for l,r in product(range(2),repeat=2))) for j in I]for i in I]for x in I]
def compress(B,g,scale):
    n=len(B);I=[i for i in range(n) if i<(i^g)]
    A=sector(B,g,0,0)
    for e,f in ((0,1),(1,0),(1,1)):
        W=sector(B,g,e,f);k=[];d=len(W)
        for l in range(3):
            flat=[[W[a][b][c] for a,b,c in product(range(d),repeat=3) if [a,b,c][l]==s] for s in range(d)]
            k.append(spectral_probe(gram_rows(flat))/sqrt(scale))
        print('g',g,e,f,k,flush=True)
    return A,I
B=[[[E[x].get((i,j),0) for j in range(64)]for i in range(64)]for x in range(64)]
A,I=compress(B,9,2); h=I.index(min(I[0]^36,I[0]^36^9));print('h',h,I,flush=True)
assert all(I[j^h] in [I[j]^36,I[j]^36^9] for j in range(32))
Q,J=compress(A,h,4)
print('n final',len(Q))
