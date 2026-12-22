#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f242-replay'/'check_f242.py'
prefix=src.read_text().split('def enumerate_small(')[0]
exec(compile(prefix,str(src),'exec'))
def zmat(m,n):return [[Q(0)]*n for _ in range(m)]
def bd(blocks):
    n=sum(len(a) for a in blocks);Z=zmat(n,n);l=0
    for A in blocks:
        for i,a in enumerate(A):
            Z[l+i][l:l+len(a)]=a
        l+=len(A)
    return Z
def cpow(A,v,s,p=None):
    if not p:
        vec=[[x] for x in v]
        for j in range(s):yield [a[0] for a in vec];vec=mm(A,vec)
        return
    vec=[[x] for x in v]
    for j in range(s):yield [a[0] for a in vec];vec=mm_p(A,vec,p)
def inv(A,p=None):
    n=len(A)
    W=[a+b for a,b in zip(A,ident(n))]
    if p:W=[[int(x)%p for x in a] for a in W]
    for i in range(n):
        k=next(k for k in range(i,n) if W[k][i])
        W[i],W[k]=W[k],W[i]
        u=pow(W[i][i],-1,p) if p else Q(1)/W[i][i]
        W[i]=[x*u%p if p else x*u for x in W[i]]
        for k in range(n):
            if k==i or not W[k][i]:continue
            u=W[k][i];W[k]=[(x-u*y)%p if p else x-u*y for x,y in zip(W[k],W[i])]
    return [a[n:] for a in W]
def one(p,irreducible,degrees,seed):
    fs=[]
    for d in degrees:
        f=[Q(1)]
        for _ in range(d):f=pell(f,irreducible)
        fs.append(f)
    b=len(fs);B=bd([companion(f) for f in fs]);n=len(B)
    s=max((n+p-1)//p,b);ds=[len(f)-1 for f in fs]+[0]*(s-b)
    Vs=[];pos=0
    for d in ds:
        Vs.append([int(i==pos) if d else 0 for i in range(n)]);pos+=d
    rng=Random(seed);T=ident(n)
    for _ in range(3*n):
        i,j=rng.sample(range(n),2);Z=ident(n);Z[i][j]=rng.choice([-2,-1,1,2]);T=mm(T,Z)
    B=mm(mm(T,B),inv(T));Bp=[[mod(x,p) for x in a] for a in B]
    Vs=[[mod(sum(a[j]*v[j] for j in range(n)),p) for a in T] for v in Vs]
    def make_basis():
        return tr(sum([list(cpow(Bp,v,d,p)) for d,v in zip(ds,Vs)],[]))
    old_lengths=ds[:];steps=0;bad_c=0
    while max(ds)-min(ds)>1:
        i,j=ds.index(max(ds)),ds.index(min(ds));L,d=ds[i],ds[j]
        C=make_basis()
        row=inv(C,p)[sum(ds[:i])+L-1]
        wo=list(cpow(Bp,Vs[j],d+1,p))[-1]
        a=sum(x*y for x,y in zip(row,wo))%p
        c=next(t for t in range(1,p+1) if (a+t)%p)%p
        bad_c+=int(c!=1)
        vv=list(cpow(Bp,Vs[i],L-d,p))[-1]
        Vs[j]=[(x+c*y)%p for x,y in zip(Vs[j],vv)]
        ds[i]-=1;ds[j]+=1;steps+=1
        assert rankp(make_basis(),p)==n
    assert max(ds)<=p and sum(ds)==n
    bad_digit_patches=0
    for _ in range(3*n):
        i,j=rng.randrange(n),rng.randrange(n);B[i][j]+=p*rng.randrange(-3,4);bad_digit_patches+=1
    K=tr(sum([list(cpow(B,v,d)) for d,v in zip(ds,Vs)],[]))
    Kinv=inv(K)
    assert all(v.denominator%p for a in Kinv for v in a)
    coordinates=mm(mm(Kinv,B),K)
    assert all(v.denominator%p for a in coordinates for v in a)
    ordinary=bd([companion(prod_tags(list(range(d)))) for d in ds])
    compensated=set();pos=0
    for d in ds:
        pos+=d;compensated.add(pos-1)
    assert all(coordinates[i][j]==ordinary[i][j] for i in range(n) for j in range(n) if j not in compensated)
    for d in ds:
        V=[[Q(a)**j for j in range(d)] for a in range(d)]
        assert rankp([[mod(x,p) for x in a] for a in V],p)==d
    for t in range(p):
        assert rankp([[(x-t*int(i==j))%p for j,x in enumerate(a)] for i,a in enumerate(Bp)],p)==n
    return dict(p=p,n=n,b=b,rank=n+s,initial_chain_lengths=old_lengths,balanced_chain_lengths=ds,transfer_steps=steps,excluded_one_choices=bad_c,higher_digit_entries_perturbed=bad_digit_patches,exact_change_basis_coefficients=n*n,independent_final_columns=len(compensated))
print(json.dumps(dict(status='PASS',fixtures=[
one(2,[1,1,0,1],[1,1],961),
one(2,[1,1,1],[1,2,3],962),
one(3,[1,0,1],[3,1,1],963),
one(5,[2,0,1],[1,3,2,1],964),
]),indent=2))
