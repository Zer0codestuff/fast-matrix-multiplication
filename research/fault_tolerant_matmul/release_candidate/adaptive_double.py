"""Generate exact fault support abstractions for an adaptive third scalar probe."""
from verify import D, W,states,sign_normal
import json,itertools,functools,math
P=(1<<61)-1
h=4
for _ in range(59):h=(h*h-2)%P
assert h==0
H=json.loads((D/'rational.json').read_text())['checks'];n=len(states);C=[tuple(sum(a[z%7]*b[z//7]*c for z,c in enumerate(w)) % P for a,b in H) for w in states]+[(1,0),(0,1)]
support=[[(z,v) for z,v in enumerate(w) if v] for w in states]+[[],[]]
group=[[] for _ in states]
lookup={w:i for i,w in enumerate(states)}
for j,w in enumerate(W):group[lookup[sign_normal(w)]].append(j)
mass=list(map(len,group))+[0,0]
pairs=[]
for i,a in enumerate(C):
    for j in range(i+1,len(C)):
        b=C[j];det=(a[0]*b[1]-a[1]*b[0])%P
        assert det
        s=pow(det,-1,P);pairs.append((i,j,b[1]*s%P,-b[0]*s%P,-a[1]*s%P,a[0]*s%P))
def candidates(s):
    x,y=s
    for i,j,u,v,w,z in pairs:
        a=(x*u+y*v)%P;b=(x*w+y*z)%P
        yield (i,j,a,b)
def expanded(c):
    i,j,a,b=c;t=[0]*63
    if a:
        for k,w in support[i]:t[k]=w*a
    if b:
        for k,w in support[j]:t[k]+=w*b
    return tuple(v%P for v in t)
def observe(c,vs):
    i,j,a,b=c;return (vs[i]*a+vs[j]*b)%P
def used(c):
    i,j,a,b=c
    return tuple(k for k,m in ((i,a),(j,b)) if k<n and m)
def choose(edges):
    edges=tuple(sorted(set(map(tuple,edges))))
    @functools.lru_cache(None)
    def opt(edges):
        if not edges:return (0,())
        e=min(edges,key=len)
        best=(100,())
        for i in e:
            s,v=opt(tuple(h for h in edges if i not in h));best=min(best,(s+mass[i],tuple(sorted((i,)+v))))
        return best
    return opt(edges)
def table():
    out={}
    for s in ((1,0),(0,1)):
        buckets={}
        for c in candidates(s):
            e=used(c)
            if not e:continue
            w=expanded(c)
            if any(w):buckets.setdefault(w,set()).add(e)
        tc={}; hh={}
        for w,edges in buckets.items():
            value,cover=choose(edges)
            hh[value]=hh.get(value,0)+1
            if len(edges)>1:tc[' '.join(map(str,w))]=cover
        row=dict(groups=len(buckets),distinct_explanations=sum(map(len,buckets.values())),histogram=hh,max_cost=max(hh),multisupport=tc)
        out[' '.join(map(str,s))]=row
    return out
if __name__=='__main__':
    data=table();(D/'adaptive-double-cover.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(json.dumps({k:{a:b for a,b in h.items() if a!='multisupport'} for k,h in data.items()},indent=2))
