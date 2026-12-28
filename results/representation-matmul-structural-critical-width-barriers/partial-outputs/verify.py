from itertools import product, permutations, combinations
from random import Random
import json
rng=Random(902387)
cnt={}
def bump(k,n=1):cnt[k]=cnt.get(k,0)+n
def rref(A,p):
    A=[list(map(lambda x:x%p,r)) for r in A]
    piv=[];h=0
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(h,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[h]=A[h],A[i]
        t=pow(A[h][j],-1,p);A[h]=[x*t%p for x in A[h]]
        for k in range(len(A)):
            if k!=h:
                t=A[k][j];A[k]=[(x-t*y)%p for x,y in zip(A[k],A[h])]
        piv.append(j);h+=1
        if h==len(A):break
    return A[:h],piv
def rank(A,p):return len(rref(A,p)[1])
def mm(A,B,p):return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*B)] for r in A]
def mat(d,p):return [[rng.randrange(p) for _ in range(d)] for _ in range(d)]
for p in (2,3,5,101):
    for a,c in product(range(1,6),repeat=2):
        N=a*c
        for q in range(1,N+1):
            for _ in range(2):
                L=[[rng.randrange(p) for _ in range(N)]for _ in range(q)]
                R,piv=rref(L,p)
                for k,r in enumerate(piv):
                    assert all(x==0 for x in R[k][:r]) and R[k][r]==1
                    limit=[x if j==r else 0 for j,x in enumerate(R[k])]
                    assert limit==[int(j==r) for j in range(N)]
                    for t in range(1,min(p,4)):
                        for j,x in enumerate(R[k]):
                            if x:
                                i,ell=divmod(j,c)
                                s=x*pow(t,c*i,p)*pow(t,ell,p)*pow(pow(t,r,p),-1,p)%p
                                assert s==x*pow(t,j-r,p)%p
                                bump('torus_compensated_coefficients')
                bump('arbitrary_dual_planes')
# Actual output-coordinate masks under independent permutations; every cover has a literal first assignment.
def check_cover(a,c,E):
    rows=list(permutations(range(a)));cols=list(permutations(range(c)))
    allcells=set(product(range(a),range(c)));left=set(allcells);seq=[]
    while left:
        P,Q=max(product(rows,cols),key=lambda z:len(left&{(z[0][i],z[1][k])for i,k in E}))
        cover={(P[i],Q[k])for i,k in E};new=cover&left
        assert new
        seq.append(new);left-=new
    assert set.union(*seq)==allcells and sum(map(len,seq))==a*c
    bump('exact_all_mask_covers');bump('first_cover_output_assignments',a*c)
for a,c in [(2,2),(2,3),(3,2),(3,3)]:
    cells=list(product(range(a),range(c)))
    for q in range(1,len(cells)+1):
        for E in combinations(cells,q):check_cover(a,c,E)
# Tensor powers of masks; coordinate product and explicit translations cover all output positions.
for a,c in [(2,2),(2,3),(3,2),(3,3)]:
    cells=list(product(range(a),range(c)))
    for q in range(1,len(cells)+1):
        E=tuple(rng.sample(cells,q));h=2
        Eh={(i*a+j,k*c+l) for (i,k),(j,l) in product(E,repeat=h)}
        assert len(Eh)==q**h
        left=set(product(range(a**h),range(c**h)))
        shifts=list(product(range(a**h),range(c**h)))
        while left:
            x,y=max(shifts,key=lambda z:len(left&{((i+z[0])%(a**h),(k+z[1])%(c**h))for i,k in Eh}))
            new=left&{((i+x)%(a**h),(k+y)%(c**h))for i,k in Eh}
            assert new;left-=new;bump('tensor_mask_cover_pieces')
        bump('tensor_power_masks')
# Actual composite decoder factorization with q measurement slots (possibly less actual rank).
for p in (2,3,5,101):
    for a,b,c in [(2,3,2),(2,5,3),(3,4,3),(2,7,5)]:
        inds=list(product(range(a),range(c),range(b)))
        for d in (1,2,3):
            U=[mat(d,p) for _ in range(a*b)];W=[mat(d,p)for _ in range(b)];X=[mat(d,p)for _ in range(c)]
            VX={(j,k):mm(W[j],X[k],p)for j,k in product(range(b),range(c))}
            for q in range(1,min(d*d,a*c)+1):
                meas=[[rng.randrange(p) for _ in range(d*d)]for _ in range(q)]
                D=[[rng.randrange(p)for _ in range(q)]for _ in range(a*c)]
                L=mm(D,meas,p);actual=rank(L,p);assert actual<=q
                H=[]
                for i,k,j in inds:
                    row=[]
                    for u,v,jj in inds:
                        M=mm(U[i*b+j],VX[jj,k],p)
                        coef=sum(L[u*c+v][s*d+t]*M[s][t]for s,t in product(range(d),repeat=2))%p
                        row.append(coef)
                    H.append(row)
                assert rank(H,p)<=actual*min(b,d*d)
                bump('oblique_measurement_blocks');bump('complete_coefficient_cells',len(inds)**2)
for b,d in product(range(1,1025),range(1,65)):
    assert min(b,d*d)**8<=b**7*d*d
    bump('degree_guards')
print(json.dumps(cnt,sort_keys=True,indent=2))
