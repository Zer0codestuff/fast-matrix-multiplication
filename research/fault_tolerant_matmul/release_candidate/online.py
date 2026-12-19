"""Characteristic-blind reference algorithm. Only the provided mul callback multiplies ring entries."""
from pathlib import Path
import json,itertools,functools,random
from verify import D,M,U,V,W,states,sign_normal,bezout
S=json.loads((D/'shared4.json').read_text()); CATALOG=json.loads((D/'budget.json').read_text())
N=len(states); GROUP={w:[] for w in states}
for j,w in enumerate(W):GROUP[sign_normal(w)].append(j)
positions=[GROUP[w] for w in states]+[[] for q in range(4)]
def direct(h):return dict(h=h)
def spec(q):
    if 'shared' in q:return q['shared']
    x,y=q['probe'];return direct(([(x>>i)&1 for i in range(7)],[(y>>k)&1 for k in range(9)]))
early=[dict(h=S['checks'][0],**S['shared'])]+[direct(h) for h in S['checks'][1:]]
extra=[spec(q) for q in CATALOG['pool']]
def meta(q):
    a,b=q['h'];d=dict(q.get('reused',[]));v=[]
    for t,w in enumerate(states):
        off={next(x for x in W[j] if x)*d.get(j,0) for j in positions[t]};assert len(off)==1
        v.append(sum(a[z%7]*b[z//7]*ww for z,ww in enumerate(w))-next(iter(off)))
    return v,7 if 'residual' not in q else len(q['residual'])
colp=list(zip(*(meta(q)[0] for q in early)))+[tuple(int(j==k) for k in range(4)) for j in range(4)]
bez=[bezout(c) for c in colp]
aux=[(v+[0]*4,c) for v,c in map(meta,extra)]
def correct(A,B,mul):
    """Both inputs are flat row-major. The returned 7×9 result is also flat row-major.
    Supply a ring product and exact +, unary -, == for its values. No integer division,
    scalar ring products, hashability, field characteristic or subgroup orders are needed.
    """
    assert len(A)==49 and len(B)==63
    z=A[0]+(-A[0])
    def sc(n,v):
        if n<0:return -sc(-n,v)
        if not n:return z
        if n==1:return v
        zz=sc(n//2,v);zz=zz+zz
        return zz+v if n%2 else zz
    def lin(cs,vs):
        acc=z
        for c,v in zip(cs,vs):
            if c:acc=acc+sc(c,v)
        return acc
    def calc(i):return mul(lin(U[i],A),lin(V[i],B))
    products=[calc(j) for j in range(313)]
    out=[lin([w[k] for w in W],products) for k in range(63)] # trace orientation
    def probe(q):
        a,b=q['h']; x=[lin(a,A[h::7]) for h in range(7)];y=[lin(b,B[h*9:(h+1)*9]) for h in range(7)]
        if 'residual' in q:
            check=lin([d for _,d in q['reused']],[products[j] for j,_ in q['reused']])
            for u,v in q['residual']:check=check+mul(lin(u,x),lin(v,y))
        else:
            check=z
            for u,v in zip(x,y):check=check+mul(u,v)
        cproj=lin([a[i]*b[k] for k in range(9) for i in range(7)],out)
        return cproj+(-check)
    def rowmajor(v):return [v[k*7+i] for i in range(7) for k in range(9)]
    s=[probe(q) for q in early]
    if all(v==z for v in s):return rowmajor(out)
    errs={}
    for i,c in enumerate(colp):
        e=lin(bez[i],s)
        if all(sc(h,e)==y for h,y in zip(c,s)):errs[i]=e
    assert errs
    def fallback(ids):
        if len(ids)<=1:return 0
        vv=[len(positions[i]) for i in ids]
        return sum(vv)-(max(vv) if min(vv)>0 else 0)
    pred={}
    def responses(q,ids):
        out=[]
        for i in ids:
            if (q,i) not in pred:pred[q,i]=sc(aux[q][0][i],errs[i])
            y=pred[q,i]
            for yy,sub in out:
                if y==yy:sub.append(i);break
            else:out.append((y,[i]))
        return [(y,tuple(g)) for y,g in out]
    @functools.lru_cache(None)
    def plan(ids,budget):
        if fallback(ids)<=budget:return ('replay',ids)
        opts=[]
        for k,(_,cost) in enumerate(aux):
            if cost>budget:continue
            groups=responses(k,ids)
            if len(groups)>1:opts.append((max(fallback(g) for _,g in groups)+cost,k,groups))
        for _,k,groups in sorted(opts,key=lambda x:(x[0],x[1])):
            left=budget-aux[k][1];children=[]
            for y,g in groups:
                kid=plan(g,left)
                if kid is None:break
                children.append((y,kid))
            else:return (k,children)
        return None
    tree=plan(tuple(errs),CATALOG['tail_cost_max'])
    assert tree is not None, 'the verified finite probe pool should suffice'
    while tree[0]!='replay':
        k,kids=tree;v=probe(extra[k]);tree=next(t for y,t in kids if y==v)
    remaining=set(tree[1]);todo=sorted((i for i in remaining if i<N),key=lambda i:(len(positions[i]),i))
    if all(i<N for i in remaining):todo=todo[:-1]
    if len(remaining)>1:
        for i in todo:
            if any(not (calc(j)==products[j]) for j in positions[i]):remaining={i};break
            remaining.remove(i)
    assert len(remaining)==1
    i=remaining.pop()
    if i<N:out=[x+(-sc(k,errs[i])) for x,k in zip(out,states[i])]
    return rowmajor(out)
class Mat:
    __slots__=('a',)
    def __init__(self,a):self.a=tuple(v%6 for v in a)
    def __add__(x,y):return Mat([u+v for u,v in zip(x.a,y.a)])
    def __neg__(x):return Mat([-u for u in x.a])
    def __eq__(x,y):return x.a==y.a
def matmul(x,y):
    a,b,c,d=x.a;e,f,g,h=y.a
    return Mat([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h])
if __name__=='__main__':
    rng=random.Random(30131);A=[Mat([rng.randrange(6) for _ in range(4)]) for _ in range(49)];B=[Mat([rng.randrange(6) for _ in range(4)]) for _ in range(63)]
    truth=[sum((matmul(A[7*i+j],B[9*j+k]) for j in range(7)),Mat([0]*4)) for i in range(7) for k in range(9)]
    assert not matmul(A[0],B[0])==matmul(B[0],A[0])
    cuts=[None,0,1,7,23,41,92,101,210,312,313,314,315,316,317,320,323,330,337]
    tests=0;worst=0
    for cut in cuts:
        for err in [Mat([3,3,0,0]),Mat([2,4,0,2]),Mat([1,0,1,3])] if cut is not None else [Mat([0]*4)]:
            count=[0]
            def counted(a,b):
                k=count[0];count[0]+=1;r=matmul(a,b);return r+err if k==cut else r
            assert correct(A,B,counted)==truth and count[0]<=359
            if cut is None:assert count[0]==338
            worst=max(worst,count[0]);tests+=1
    print(json.dumps({'arbitrary_ring_reference':True,'noncommuting_Z6_runs':tests,'observed_max_products':worst,'clean_products':338},indent=2))
