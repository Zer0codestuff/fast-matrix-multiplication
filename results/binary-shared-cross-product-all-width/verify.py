from itertools import product,combinations

def basis(v):
    B={}
    for x in v:
        while x:
            t=x.bit_length()-1
            if t not in B:B[t]=x;break
            x^=B[t]
    return B
def red(x,B):
    for k in sorted(B,reverse=True):
        if x>>k&1:x^=B[k]
    return x
def rank(v):return len(basis(v))

spaces=((),(1,),(2,),(3,),(1,2))
nt=0
for S in product(spaces,repeat=7):
    n=sum(map(len,S))
    k=rank(x for A in S for x in A)
    q=rank(x | sum(x<<(2*(j+1)) for j in range(3) if a>>j&1)
           for a,A in enumerate(S,1) for x in A)
    assert n-q<=q-k
    nt+=1
print('seven-space filtration',nt)

planes={tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,64),2)}
assert len(planes)==651
for l,fams in [(0,[()]),(1,[(a,) for a in range(1,64)]),(2,sorted(planes))]:
    count=0;mini=999
    for A in fams:
        Q=basis(A)
        v=sorted(set(red(x,Q) for x in range(64)))
        M=[(red(a,Q),red(a<<3,Q)) for a in range(1,8)]
        for x,y in product(v,repeat=2):
            r=0
            for b,c in M:
                u=b^x;w=c^y
                r+=int(bool(u or w))+int(bool(u and w and u!=w))
            assert r>=12-2*l
            count+=1;mini=min(mini,r)
    print('affine quotients',l,len(fams),count,mini)

tape=((1,6,2),(2,5,1),(4,3,7),(5,2,6),(6,1,5))
for m in (1,2,3,4,5,6,9):
    terms=[(a,b<<(3*j),c<<(3*j)) for j in range(m) for a,b,c in tape]
    N=0
    for i,b,g in product(range(3),range(3*m),range(3*m)):
        assert sum(((x>>i)&(y>>b)&(z>>g)&1) for x,y,z in terms)%2==int(b//3==g//3 and len({i,b%3,g%3})==3)
        N+=1
    print('literal cross upper',m,len(terms),N)
