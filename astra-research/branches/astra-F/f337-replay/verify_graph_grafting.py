from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import defaultdict,deque
from contextlib import redirect_stdout
import io,sys,json
sys.dont_write_bytecode=True
B=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(B/'f333-replay'))
with redirect_stdout(io.StringIO()):
    from check_multiway_graph_depth_tapes import combine,solve,inv,rk,ei,zeros,tr,sq

def nz(items):
    return {i:x for i,x in items if x}

def dot(x,y):
    return sum(a*y.get(i,0) for i,a in x.items())

def checksq(x): return sum(a*a for a in x.values())

def ascomp(x, offset, k):
    a,b,E=x
    ids=list(range(offset,offset+a+b))
    return dict(a=a,b=b,E=E,rows=ids[:a],cols=ids[a:],ek=list(range(k,k+len(E))),e=len(E)+1-a-b,
                spec=(a,b,E,()))

def treelines(c,s):
    A,B,E=c['rows'],c['cols'],c['E']; dims=A+B
    dd={}
    for k,(a,b) in zip(c['ek'],E):
        u,v=A[a],B[b]; S={v}
        while True:
            new=S|{A[i] for i,j in E if (A[i],B[j])!=(u,v) and B[j] in S}|{B[j] for i,j in E if (A[i],B[j])!=(u,v) and A[i] in S}
            if new==S:break
            S=new
        assert [int(B[j] in S)-int(A[i] in S)for i,j in E]==[int((i,j)==(a,b))for i,j in E]
        dd[k]=S
    out=[]
    for j in dims:
        w={j:Q(1)};z={j:Q(1)}
        for a,b in E:
            u,v=A[a],B[b]
            if j==v:w[u]=1/s
            if j==u:z[v]=-1/s
        if j in A:
            w={i:x/s for i,x in w.items()}; z={i:s*x for i,x in z.items()}
        out.append(({0:Q(1),**{k:s for k,S in dd.items()if j in S}},w,z,1,0))
    return out

def bundle(node, satellites):
    act=[x for x in satellites if x['E']]
    pads=[x for x in satellites if not x['E']]
    a,b,E,_=node['spec']
    X=combine((a,b,E,tuple(x['spec']for x in act)))
    rid=sum((x['rows']for x in [node]+act),[])
    cid=sum((x['cols']for x in [node]+act),[])
    pad=sum((x['rows']+x['cols']for x in pads),[])
    assert all(len(x['rows']+x['cols'])==1 for x in pads)
    ids=rid+pad+[None]+cid
    assert len(X['T'])==len(ids)
    U=tr([u for u,v in X['T']]);Vt=tr([v for u,v in X['T']]);V=tr(Vt)
    a1=len(ids)-len(cid)
    for z in solve(Vt)[1]:
        if rk(U+[z])>len(U):U.append(z)
    assert len(U)==a1
    W=U+[solve(Vt,ei(len(cid),j))[0]for j in range(len(cid))]
    Wi=inv(W); assert [q[a1:]for q in Wi]==V
    H=int(bool(act))
    where={z:j for j,z in enumerate(X['labels'])}
    co=[]
    ekeys=sum((x['ek']for x in [node]+act),[])
    for k,(i,j,h,wp) in zip(ekeys,X['slices']):
        co.append((k,h,{where[(tag,j0)]:x for tag,j0,x in wp if x}))
    assert set(ekeys)=={z[0]for z in co}
    return dict(ids=ids,rid=rid,cid=cid,pad=pad,W=W,Wi=Wi,H=H,co=co,
                rdepth=[h for _,h in X['rows']],cdepth=[h for _,h in X['cols']])

def graft(G,host,s):
    co,w,z,g,depth=host
    H=G['H']; gn=g+2*H+2; tau=s**gn; delta=s**(g+H+1)
    scales=[s**h/tau for h in G['rdepth']]+[s**(H+1)/tau]*len(G['pad'])+[delta/tau]+[s**(-h)for h in G['cdepth']]
    assert len(scales)==len(G['ids'])
    nn=len(scales); ans=[]; hostcoord=G['ids'].index(None)
    assert all(i not in G['ids'] for i in set(w)|set(z))
    for j in range(nn):
        oo=nz((i,G['W'][k][j]*scales[k])for k,i in enumerate(G['ids'])if i is not None)
        zz=nz((i,G['Wi'][j][k]/scales[k])for k,i in enumerate(G['ids'])if i is not None)
        oo.update(nz((i,x*G['W'][hostcoord][j]*scales[hostcoord])for i,x in w.items()))
        zz.update(nz((i,x*G['Wi'][j][hostcoord]/scales[hostcoord])for i,x in z.items()))
        left=co.copy()
        for k,h,f in G['co']:
            assert k not in left
            c=tau*s**(-2*h)*f.get(j,0)
            if c:left[k]=c
        ans.append((left,oo,zz,gn,depth+1))
    for i,(_,a0,b0,_,_) in enumerate(ans):
        for j,(_,a1,b1,_,_) in enumerate(ans):
            assert dot(b0,a1)==int(i==j)
    return ans

def check(label,comps,scales):
    D=sum(a+b for a,b,E in comps);p=sum(len(E)for a,b,E in comps)
    N=max(D,p+1)
    parts=[];coidx=1;off=0;target={}
    for zz in comps+[(1,0,())]*(N-D):
        c=ascomp(zz,off,coidx); parts.append(c)
        for k,(a,b) in zip(c['ek'],c['E']):
            target[k,c['rows'][a],c['cols'][b]]=1
        off+=c['a']+c['b'];coidx+=len(c['E'])
    assert off==N and coidx==p+1
    tree=[c for c in parts if not c['e']]
    cyclic=[c for c in parts if c['e']]
    start=0;bs=[]
    for node in cyclic:
        end=start+node['e']-1
        bs.append(bundle(node,tree[start:end]));start=end
    roots=tree[start:]
    assert len(roots)==N-p
    L=sum(len(x['rows']+x['cols'])for x in roots)
    Iplus={(0,i,i):1 for i in range(D)}
    assert len(target)==p
    target.update(Iplus)
    dmax=0
    while L*(5**dmax-1)//4<len(cyclic):dmax+=1
    res=[]
    for s in scales:
        tape={};queue=deque();serial=0
        def put(arr):
            nonlocal serial
            for z in arr:
                tape[serial]=z;queue.append(serial);serial+=1
        for c in roots:put(treelines(c,s))
        for G in bs:
            j=queue.popleft()
            put(graft(G,tape.pop(j),s))
        assert len(tape)==N
        pairs=0;bill=defaultdict(Q);maxamp2=Q();localcap=1
        for i,(_,w,z,g,depth) in tape.items():
            assert depth<=dmax
            assert checksq(w)*s**(2*g) < (N+1)**6
            assert checksq(z) < (N+1)**6
            left=tape[i][0]
            assert left[0]==1
            assert all(abs(q/s)<(N+1)**4 for k,q in left.items()if k)
            for j,(_,w1,z1,_,_) in tape.items():
                assert dot(z,w1)==int(i==j);pairs+=1
            wr=nz((a,x)for a,x in w.items()if a<D)
            zr=nz((b,y)for b,y in z.items()if b<D)
            maxamp2=max(maxamp2,checksq(wr)*checksq(zr)*checksq(left))
            localcap=max(localcap,g)
            for k,q in left.items():
                for a,x in wr.items():
                    for b,y in zr.items():
                        bill[k,a,b]+=q*x*y
        err=Q()
        for ix in bill.keys()|target.keys():
            d=bill.get(ix,0)-target.get(ix,0)
            if ix[0]==0:assert d==0
            err+=d*d
        Bcap=1+(4 if any(G['H'] for G in bs)else 2)*dmax
        assert localcap<=Bcap
        assert err < (N+1)**8*s*s and maxamp2*s**(2*localcap)<(N+1)**12
        res.append(dict(label=label,D=D,p=p,count=N,root_lines=L,cyclic_nodes=len(cyclic),
                        active_satellites=sum(G['H'] for G in bs),tree_depth=max(x[4]for x in tape.values()),
                        amp_exp=localcap,allowed_amp_exp=Bcap,scale=str(s),
                        biorthogonality=pairs,coefficients=(p+1)*D*D,
                        nonzero_union=len(bill.keys()|target.keys()),
                        error2_over_s2=float(err/(s*s)),amp2_s_scaled=float(maxamp2*s**(2*localcap))))
    return res

def C(a,b):return (a,b,tuple(product(range(a),range(b))))
T1=C(1,1);T2=C(2,1);T3=C(1,3)
I=(1,0,())
fixtures=[
    ('large-unit-chain', [T1]+[C(2,2)]*15),
    ('mixed-satellite', [T1,I,T2,T3,C(2,3),C(2,3),C(2,2),C(2,2)]),
    ('late-active-satellite', [T1,I,C(2,2),C(2,3)]+[C(2,2)]*5),
    ('many-roots', [T1,T2,T3,I,C(2,2),C(2,2),C(2,2)]),
    ('virtual-isolates', [T2,C(3,3),C(2,3),C(2,2)]),
    ('only-forest', [T2,T3,I]),
]
res=sum((check(name,comps,(Q(1,8),Q(1,64)))for name,comps in fixtures),[])
answer=dict(status='PASS',cases=res,total_coefficients=sum(x['coefficients']for x in res),
            checked_nonzero_union=sum(x['nonzero_union']for x in res),
            biorthogonality=sum(x['biorthogonality']for x in res))
Path(__file__).with_name('result.json').write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({k:v for k,v in answer.items()if k!='cases'},sort_keys=True))
