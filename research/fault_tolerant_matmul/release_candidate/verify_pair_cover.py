"""Enumerate every two-direction representation overlap, using exact projective line keys."""
from verify import D, W,states,sign_normal
import itertools,math,collections,json
pr=2147483647
n=len(states);weights=collections.Counter(map(sign_normal,W));weights=[weights[w] for w in states]
raws=set(states)
H=json.loads((D/'two-fault.json').read_text())['checks']
C=[tuple(sum(a[z%7]*b[z//7]*w for z,w in enumerate(v)) for a,b in H) for v in states]
M=[[x%pr for x in c] for c in C]
axis=list(itertools.combinations(range(4),2));pairs=list(itertools.combinations(range(n),2));where={g:i for i,g in enumerate(pairs)};link=list(range(len(pairs)))
def found(x):
    while x!=link[x]:link[x]=link[link[x]];x=link[x]
    return x
def merge(x,y):
    a=found(x);b=found(y)
    if a!=b:link[b]=a
def det(i,j,k):
    a,b,c=C[i],C[j],C[k]
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def normalize(v):
    u=math.gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
    return tuple(x//u for x in v)
classes=collections.defaultdict(set);raw_deps=0;nq=0;triples=set()
for i in range(n-2):
    a=M[i]
    for j in range(i+1,n-1):
        b=M[j];r,s=next((x,y) for x,y in axis if (a[x]*b[y]-a[y]*b[x])%pr)
        t,u=[h for h in range(4) if h not in (r,s)];d=(a[r]*b[s]-a[s]*b[r])%pr
        x0=(a[t]*b[s]-b[t]*a[s])%pr;y0=(b[t]*a[r]-a[t]*b[r])%pr
        x1=(a[u]*b[s]-b[u]*a[s])%pr;y1=(b[u]*a[r]-a[u]*b[r])%pr
        bins={};zeros=[]
        for k in range(j+1,n):
            v=M[k];x=(d*v[t]-x0*v[r]-y0*v[s])%pr;y=(d*v[u]-x1*v[r]-y1*v[s])%pr
            if x:label=y*pow(x,-1,pr)%pr
            elif y:label=-1
            else:
                assert det(i,j,k)==0;zeros.append(k)
                merge(where[i,j],where[i,k]);merge(where[i,j],where[j,k]);triples.add((i,j,k));continue
            bins.setdefault(label,[]).append(k)
        nq+=math.comb(n-j-1,2)
        for group in bins.values():
            for k,l in itertools.combinations(group,2):
                ds=(det(j,k,l),-det(i,k,l),det(i,j,l),-det(i,j,k))
                if not all(ds):continue
                q=(i,j,k,l)
                assert all(sum(a*b for a,b in zip(ds,s))==0 for s in zip(*(states[z] for z in q)))
                raw_deps+=1
                for h,v,w in [(1,2,3),(2,1,3),(3,1,2)]:
                    k1,k2=q[0],q[h];k3,k4=q[v],q[w]
                    row=normalize([ds[0]*x+ds[h]*y for x,y in zip(states[k1],states[k2])])
                    if row not in raws:
                        classes[row].add(where[k1,k2]);classes[row].add(where[k3,k4])
assert nq==math.comb(n,4)
plane=collections.defaultdict(set)
for x,(i,j) in enumerate(pairs):plane[found(x)].update((i,j))
# Distinct planes through the same nontrivial line are disjoint in primitive
# directions, so a valid cover is the union of each plane's cheapest cover.
def cost(ids):
    w=[weights[i] for i in ids];return sum(w)-max(w)
within=collections.Counter(cost(v) for v in plane.values())
across=collections.Counter()
heavy={j:[] for j in (3,4,5)}
for row,cl in classes.items():
    pids={found(q) for q in cl};assert len(pids)>1
    v=[plane[q] for q in pids];assert sum(map(len,v))==len(set().union(*v))
    c=sum(map(cost,v));across[c]+=1
    for thresh in heavy:
        if c>thresh:heavy[thresh].append(row)
def key(v):
    c=[sum(a[z%7]*b[z//7]*w for z,w in enumerate(v)) for a,b in H[:3]]
    assert any(c)
    return normalize(c)
def fieldkey(v):
    P=(1<<61)-1
    c=[sum(a[z%7]*b[z//7]*w for z,w in enumerate(v))%P for a,b in H[:3]]
    inv=pow(next(x for x in c if x),-1,P)
    return tuple(x*inv%P for x in c)
assert all(max(map(abs,row))<=12 for row in classes)
danger={}
for threshold,vs in heavy.items():
    by=collections.Counter(map(key,vs));danger[threshold]=dict(expensive_lines=len(vs),largest_syndrome_bucket=max(by.values(),default=0),finite_field_largest_bucket=max(collections.Counter(map(fieldkey,vs)).values(),default=0),zero_coordinate_rational=sum(0 in key(row) for row in vs),zero_coordinate_prime=sum(0 in fieldkey(row) for row in vs))

print(json.dumps(dict(total_quadruples=nq,essential_rank_three_subsets=raw_deps,rank_two_triples=len(triples),single_plane_cost_histogram=dict(sorted(within.items())),cross_plane_line_cost_histogram=dict(sorted(across.items())),max_pair_support_cover=max(max(within),max(across)),dangerous=danger),indent=2))
