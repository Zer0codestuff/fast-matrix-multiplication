from collections import Counter
from itertools import product, permutations, combinations
import json

bits=(0,1)
out=Counter()
for sector,h in product(bits,repeat=2):
    for e in product(bits,repeat=4):
        row=[]
        for i in range(4):
            position=(i-sector)%4
            a,b=e[(i-1)%4],e[i]
            if position in (0,2):
                if a!=b:break
                row.append((h,1-sector,0))
            elif position==1:
                row.append((a,1-sector,b))
            else:
                row.append((b,1-sector,a))
        if len(row)==4:out[tuple(row)]+=1
target=Counter()
for x,y,s,h in product(bits,repeat=4):
    target[tuple((x if i%2==0 else y,s,h if i%2==s else 0) for i in range(4))]=1
assert out==target and max(out.values())==1
adj={(w[:2],w[2:]) for w in target}
assert len({u for u,v in adj})==len({v for u,v in adj})==16

def det(M,p):return (M[0]*M[3]-M[1]*M[2])%p
def mm(x,y,p):return tuple((x[2*i]*y[j]+x[2*i+1]*y[2+j])%p for i in bits for j in bits)
def dyad(a,b,p):return tuple(x*y%p for x in a for y in b)
pencil_count=Counter()
factor_count=Counter()
for p in (2,3,5):
    F=list(product(range(p),repeat=4))
    P=[f for f in F if any(f) and next(x for x in f if x)!=0 and next(x for x in f if x)==1]
    nonsq=next((x for x in range(1,p) if x not in {y*y%p for y in range(p)}),None)
    def mul(a,b):
        x,y=a;z,w=b
        return ((x*z+y*w*(1 if p==2 else nonsq))%p,(x*w+y*z+(y*w if p==2 else 0))%p)
    def sub(a,b):return tuple((x-y)%p for x,y in zip(a,b))
    seen=set()
    for M,N in combinations(P,2):
        lines=tuple(sorted([N]+[tuple(x*pow(next(z for z in f if z),-1,p)%p for x in f) for k in range(p) for f in [tuple((a+k*b)%p for a,b in zip(M,N))]]))
        if lines in seen:continue
        seen.add(lines)
        if any(det(f,p)==0 for f in lines):
            pencil_count['base_singular']+=1
            continue
        found=False
        for a,b in product(range(p),range(1,p)):
            V=tuple(((x+a*y)%p,b*y%p) for x,y in zip(M,N))
            if sub(mul(V[0],V[3]),mul(V[1],V[2]))==(0,0):
                assert any(v!=(0,0) for v in V)
                found=True
                break
        assert found
        pencil_count['extension_singular']+=1
    assert len(seen)=={2:35,3:130,5:806}[p]
    for L in F:
        d=det(L,p)
        if not d:continue
        Linv=tuple((u*pow(d,-1,p))%p for u in (L[3],-L[1],-L[2],L[0]))
        rays=[(1,z) for z in range(p)]+[(0,1)]
        for a,b in product(rays,repeat=2):
            x=((Linv[0]*a[0]+Linv[1]*a[1])%p,(Linv[2]*a[0]+Linv[3]*a[1])%p)
            k=sum(u*v for u,v in zip(b,x))%p
            if k:
                R=tuple((u-v*pow(k,-1,p))%p for u,v in zip(L,dyad(a,b,p)))
                assert any(R) and det(R,p)==0
                factor_count['shared_dyad']+=1
            else:
                z=next(zz for zz in rays if det((x[0],zz[0],x[1],zz[1]),p))
                d=det((x[0],z[0],x[1],z[1]),p)
                f=(z[1]*pow(d,-1,p)%p,-z[0]*pow(d,-1,p)%p)
                g=(-x[1]*pow(d,-1,p)%p,x[0]*pow(d,-1,p)%p)
                y=((L[0]*z[0]+L[1]*z[1])%p,(L[2]*z[0]+L[3]*z[1])%p)
                assert det((*g,*b),p)==0
                assert tuple((u+v)%p for u,v in zip(dyad(a,f,p),dyad(y,g,p)))==L
                factor_count['opposite_dyads']+=1

patterns=Counter()
for q in product(('I','V',0,1,2),repeat=4):
    d=[x for x in q if isinstance(x,int)]
    counts=sorted(Counter(d).values())
    if len(d)<=1:where='distinct_or_single'
    elif len(d)==4 or (len(d)==2 and len(set(d))==2) or (len(d)==3 and len(set(d))==3):where='collision_cases'
    elif len(d)==3 and len(set(d))==1:where='not_minimal'
    elif len(d)==2 and q.count('I')==2:where='two_tag_portfolio'
    elif q.count('I')==1:where='three_P_and_I'
    else:where='rebase_to_four_P'
    patterns[where]+=1
assert sum(patterns.values())==625
print(json.dumps({'literal_integral_entries':6**4,'target_nonzeros':len(out),'target_return_adjacent_cut_rank':4,'binary_chart_pencils':pencil_count,'marked_basis_changes':factor_count,'non_scalar_presence_classes':patterns},sort_keys=True,indent=2))
