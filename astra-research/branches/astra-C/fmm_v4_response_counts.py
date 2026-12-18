from itertools import product
V=(2,1,3)
g=lambda u: tuple((u[f]*V[f])^(u[(f+1)%3]*V[(f+1)%3]) for f in range(3))
response={a:{g(tuple(int(k==j) for k in range(3))):"h",
             g(tuple(int(k!=j) for k in range(3))):"c",
             **{t:"z" for t in ((a,a,0),(a,0,a),(0,a,a))
                if t!=g(tuple(int(k==j) for k in range(3)))}} for j,a in enumerate(V)}
for ell in (1,2,3):
    for p,q in ((0,1),(1,0),(1,1)):
        S={(i,j,i^j) for i,j in product(range(4),repeat=2)
           if ((i&ell).bit_count()%2,(j&ell).bit_count()%2)==(p,q)}
        T=[(a,t,x) for a,R in response.items() for t,x in R.items() if t in S]
        assert len(T)==3 and sorted(x for a,t,x in T) in (["c","h","z"],["c","z","z"])
        if any(x=="h" for a,t,x in T):
            assert next(a for a,t,x in T if x=="h")!=next(a for a,t,x in T if x=="c")
        assert max(sum(a==b for a,t,x in T) for b in V)<=2

        print(ell,p,q,T)
