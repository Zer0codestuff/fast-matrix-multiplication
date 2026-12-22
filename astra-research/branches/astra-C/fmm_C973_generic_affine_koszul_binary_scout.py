from random import Random
from itertools import combinations

def add(x,y,q):
    if q!=9:return x^y
    return ((x%3+y%3)%3)+3*((x//3+y//3)%3)

def mul(x,y,q,poly):
    if q==9:
        return (x%3*(y%3)-x//3*(y//3))%3+3*((x%3*(y//3)+x//3*(y%3))%3)
    z=0
    while y:
        if y&1:z^=x
        x<<=1;y>>=1
        if x&q:x^=poly
    return z

def run(q,poly,A,r):
    w=A*(A-1)//2
    ij={s:i for i,s in enumerate(combinations(range(A),2))}
    labels=[[r.getrandbits(A) for _ in range(q*q)] for leg in range(2)]
    def wedge(bits,i):
        return sum(1<<ij[tuple(sorted((i,j)))] for j in range(A) if i!=j and (bits>>j&1))
    port=[[[wedge(x,i) for i in range(A)] for x in lab] for lab in labels]
    base={}
    for a in range(q):
        for b in range(q):
            left=a*q+b
            for x in range(q):
                right=x*q+add(b,mul(a,x,q,poly),q)
                for j in range(A):
                    v=(port[0][left][j]<<((q*q+right)*w))^(port[1][right][j]<<(left*w))
                    while v:
                        k=v.bit_length()
                        u=base.get(k)
                        if u is None:
                            base[k]=v
                            break
                        v^=u
    return q**3*A-len(base)

if __name__=='__main__':
    r=Random(973)
    for q,poly in [(4,7),(8,11),(9,0),(16,19)]:
        for A in [q+1,q+2,q+3]:
            for seed in range(2):
                k=run(q,poly,A,r)
                print(q,A,seed,k,flush=True)
