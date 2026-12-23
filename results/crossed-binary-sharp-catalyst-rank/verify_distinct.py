from collections import Counter
import itertools,json
cnt=Counter()
def rank(A,p):
    A=[list(a) for a in A]
    if not A or not A[0]:return 0
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]%p),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i]
        t=pow(A[k][j],-1,p)
        for i in range(k+1,len(A)):
            u=A[i][j]*t%p
            if u:A[i]=[(a-u*b)%p for a,b in zip(A[i],A[k])]
        k+=1
    return k
def norm(a,p):
    b=next((x for x in a if x),None)
    return tuple(a) if b is None else tuple(x*pow(b,-1,p)%p for x in a)
def span(u,v,p):
    return frozenset(norm(tuple((a*x+b*y)%p for x,y in zip(u,v)),p) for a,b in itertools.product(range(p),repeat=2))-frozenset({(0,)*len(u)})
def det(u,p):return (u[0]*u[3]-u[1]*u[2])%p
def w(u,v,p):return (u[0]*v[2]+u[1]*v[3]-u[2]*v[0]-u[3]*v[1])%p
def row(u):return u[:2] if any(u[:2]) else u[2:]
for p in (2,3,5):
    xs=sorted({norm(x,p) for x in itertools.product(range(p),repeat=4) if any(x)})
    ss={span(u,v,p) for u,v in itertools.combinations(xs,2)}
    for U in ss:
        V={v for v in xs if all(w(u,v,p)==0 for u in U)}
        assert len(V)==p+1
        z1=[u for u in U if det(u,p)==0];z2=[v for v in V if det(v,p)==0]
        if len(z1)==1:
            assert len(z2)==1
            assert sum(a*b for a,b in zip(row(z1[0]),row(z2[0])))%p==0
            cnt['Jordan_orthogonal_distinguished_lines']+=1
        if len(z1)==2:
            assert len(z2)==2
            cnt['semisimple_complement_cases']+=1
        if len(z1)==p+1:
            # Entire pencil singular: a common raw or a common tag factor.
            assert len({norm(row(u),p) for u in U})==1 or len({norm((u[0],u[2]) if (u[0] or u[2]) else (u[1],u[3]),p) for u in U})==1
            cnt['entirely_singular_pencils']+=1
        cnt['all_qubit_pencil_complements']+=1

for p in (2,3,5):
    V=[(1,0),(0,1),(1,1)]
    I=[(1,0,0),(0,1,0),(0,0,1)]
    P=[(1,0),(1,0),(0,1)]
    product=lambda a,b:tuple(x*y%p for x in a for y in b)
    for L,R in itertools.product((V,I,P),repeat=2):
        if L==P and R==P:continue
        S=[product(a,b) for a,b in zip(L,R)]
        assert rank(S,p)==3
        if L!=P and R!=P:
            lines={norm(x,p) for x in itertools.product(range(p),repeat=len(L[0])) if any(x)}
            for u in lines:
                forms=[v for v in itertools.product(range(p),repeat=len(R[0])) if any(v) and rank(S+[product(u,v)],p)==3]
                assert rank(forms,p)<=1
                cnt['distinct_pair_line_sections']+=1
        if L==P:
            u=P[2]
            for t in itertools.product(range(p),repeat=len(R[0])):
                if rank(S+[product(u,t)],p)==3:
                    assert rank([t,R[2]],p)==1
                    cnt['collision_singleton_pair_sections']+=1

# Local Jordan normal terms: output tag, physical, and the two raw excitation flags.
# The two distinguished rays are orthogonal; one excitation is needed on every edge.
loc=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
for tape in itertools.product(loc,repeat=4):
    if any((tape[i][3]|tape[(i+1)%4][2])==0 for i in range(4)):continue
    assert all(t[0]==t[1]==0 and t[2]+t[3]==1 for t in tape)
    cnt['surviving_cyclic_raw_excitation_tapes']+=1
assert cnt['surviving_cyclic_raw_excitation_tapes']==2
print(json.dumps(dict(cnt),sort_keys=True,indent=2))
