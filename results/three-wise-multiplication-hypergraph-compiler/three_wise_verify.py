import itertools,json
from collections import defaultdict
from fractions import Fraction as F

def shell(r,q):
    pools=defaultdict(list)
    for x in itertools.product(range(q),repeat=r):
        pools[sum(t*t for t in x)].append(sum(t*(2*q)**j for j,t in enumerate(x)))
    S=max(pools.values(),key=lambda z:(len(z),tuple(z)))
    L=(2*q)**r
    assert len(S)*(r*(q-1)**2+1)>=q**r
    SS=set(S)
    for x in S:
        for z in S:
            if x+z in set(2*y for y in S):
                assert x==z
    return L,S

def tri(L,S,d=None):
    labels=list(itertools.product(range(L),S))
    if d is not None:labels=labels[:d]
    m=3*L
    tabs=[{}, {}, {}]
    for h,(a,s) in enumerate(labels):
        i,j,k=a,a+s,a+2*s
        assert max(i,j,k)<m
        for tab,e in zip(tabs,[(i,j),(j,k),(k,i)]):
            assert e not in tab
            tab[e]=h
    joined=0
    second=defaultdict(list)
    for (j,k),h in tabs[1].items():second[j].append((k,h))
    for (i,j),h in tabs[0].items():
        for k,h2 in second[j]:
            if (k,i) in tabs[2]:
                assert h==h2==tabs[2][k,i]
                joined+=1
    assert joined==len(labels)
    return labels,tabs

tri_count=0;shell_sizes=[]
for r,q in [(1,3),(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)]:
    L,S=shell(r,q)
    labels,_=tri(L,S);tri_count+=len(labels)
    shell_sizes.append([r,q,L,len(S),len(labels)])
for L,S in [(3,[0,1]),(9,[0,1,3,4]),(13,[0,1,3,4,9,10,12,13])]:
    S=[s for s in S if s<L]
    labels,_=tri(L,S);tri_count+=len(labels)

# Four labels are indexed by the vertex omitted from their triangle.
# Each coordinate map at a site is a tuple of 3 pairs, reassembled by source edges.
def all_coeffs(widths):
    labels=[]
    for e,n in enumerate(widths):
        L=max(2,n);S=[0]
        lab,_=tri(L,S,n);assert len(lab)==n
        labels.append(lab)
    sites=range(4)
    triples=[tuple(t for t in sites if t!=e) for e in sites]
    coords=[]
    for v in sites:
        inc=[e for e in sites if e!=v]
        rows=[]
        for data in itertools.product(*(range(widths[e]) for e in inc)):
            physical=dict(zip(inc,data))
            src={}
            for e,h in physical.items():
                a,s=labels[e][h];tup=(a,a+s,a+2*s)
                tr=triples[e];pos=tr.index(v)
                # vertex position 0: wire i on edge01, wire j on edge02? use
                # triangle sites local pairs (i,j),(j,k),(k,i) explicitly:
                shared={(tr[0],tr[1]):tup[1],(tr[1],tr[2]):tup[2],(tr[0],tr[2]):tup[0]}
                for uv,x in shared.items():
                    if v in uv:
                        u=uv[0] if uv[1]==v else uv[1]
                        src[(u,e)]=x
            rows.append((physical,src))
        # element at each site embeds injectively
        assert len({tuple(sorted(x.items())) for _,x in rows})==len(rows)
        coords.append(rows)
    checked=good=0
    for data in itertools.product(*coords):
        ps=[x[0] for x in data];ss=[x[1] for x in data]
        want=all(len({ps[v][e] for v in sites if v!=e})==1 for e in sites)
        have=all(ss[v][(u,e)]==ss[u][(v,e)]
                 for v in sites for u in range(v)
                 for e in sites if e!=u and e!=v)
        assert have==want
        checked+=1;good+=int(have)
    prod=1
    for n in widths:prod*=n
    assert good==prod and checked==prod**3
    return [widths,checked,good]

checks=[all_coeffs(w) for w in [[1,2,3,2],[2,2,2,2],[2,3,2,3],[2,3,4,2],[3,3,3,3]]]
# Integer output recoveries modulo a prime power, and exact exponent arithmetic.
rec=0
for mod in [3**8,5**6,7**5]:
    for x in range(-400,401):
        r=x%mod
        assert (r if 2*r<=mod else r-mod)==x
        rec+=1
beta=F(1799,500);old=F(38403,10000);lam=beta-3
assert beta<old<4 and lam==F(299,500) and 4-beta==F(201,500)
assert (old-beta)/(old-3)>F(28,100)
print(json.dumps({"shell_sizes":shell_sizes,"literal_triangles":tri_count,"four_site_coefficients":checks,
 "centered_residues":rec,"new_exp":str(beta),"prior_exp":str(old),
 "tiled_inner_exp":str(lam),"tiled_saving":str(4-beta)},sort_keys=True,indent=2))
