"""Small bounded two-coset exact tensor synthesis, opposite factors unconstrained."""
import argparse,collections,itertools,json,random,time
from pathlib import Path
import z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--charts',type=int,default=18)
p.add_argument('--pairs',type=int,default=40);p.add_argument('--offset',type=int,default=0);p.add_argument('--tries',type=int,default=30)
a=p.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a997_widthsix_cross_orbit_one_direction.py').read_text();exec(s[s.index("F=json.load"):s.index('def search(')])
def ub(T,Y,rng):
    # A spanning-subset basis with branch-specific independent order.
    N=list(T);rng.shuffle(N);E=Bag();S=[]
    for t in N:
        if E.add(t[0],1<<len(S)):S.append(t)
    S1=[]
    used=XOR([])
    for y in Y:
        j=E.coord(y)
        if j is None:return None
        used|=j
    return [t for i,t in enumerate(S)if used>>i&1]
def xor_many(A):
    if not A:return z3.BoolVal(False)
    while len(A)>1:A=[z3.Xor(*A[j:j+2])if j+1<len(A)else A[j]for j in range(0,len(A),2)]
    return A[0]
def synth(pool,U,row,col,ax,cap=19):
    T=Bag();N=len(pool);K=[]
    for i,(x,u,v)in enumerate(pool):
        z=T.coord(x)
        if z is None:T.add(x,1<<i)
        else:K.append(z^(1<<i))
    Y=[T.coord(x)for x in U]
    assert None not in Y
    # If all selected dyads must span U, a common base set may choose
    # different combination coefficients on each output slice.
    S=z3.Solver();g=[z3.Bool('sel'+str(i))for i in range(N)]
    S.add(z3.PbLe([(y,1)for y in g],cap))
    for j,y in enumerate(Y):
        u=[z3.Bool(f'c{j}_{i}')for i in range(len(K))]
        for i in range(N):
            t=xor_many([b for b,k in zip(u,K)if k>>i&1])
            S.add(z3.Or(g[i],t if y>>i&1 else z3.Not(t)))
    remain=deadline-time.monotonic();S.set(timeout=min(650,max(30,int(remain*1000))))
    r=S.check()
    if r!=z3.sat:return str(r),None
    H=S.model();P=[t for i,t in enumerate(pool)if z3.is_true(H.eval(g[i],model_completion=True))]
    T0=make(P,U,ax,row,col,0);assert T0 is not None
    return 'sat',T0
def search(j,ax,F0,archive):
    row,col=[q for q in range(3)if q!=ax];b=F0['dims'][col]
    def dyad(u,v):return XOR(v<<(b*t)for t in support(u))
    base=[(dyad(t[row],t[col]),t[row],t[col])for t in F0['atoms']]
    U=[XOR(z[0]for z,t in zip(base,F0['atoms'])if t[ax]>>i&1)for i in range(F0['dims'][ax])]
    E=Bag()
    for x,u,v in base:E.add(x,1<<len(E.R))
    assert len(E.R)==20
    D=collections.defaultdict(dict)
    for T in [F0['atoms'],*archive]:
        for t in T:
            u,v=t[row],t[col]
            if u and v:
                x=dyad(u,v);r=E.mod(x)
                D[r][x]=(x,u,v)
    native=list(D.pop(0).values());Q=sorted(D,key=lambda q:(-len(D[q]),q))
    seen=set();S=[];C=collections.Counter()
    for q,r in itertools.combinations(Q[:min(len(Q),150)],2):
        J=tuple(sorted((q,r,q^r)))
        if J in seen:continue
        seen.add(J)
        parts=[len(D.get(k,{}))for k in J]
        if sum(int(z>0)for z in parts)<2 or sum(parts)<4:continue
        S.append((-sum(parts),-min(parts),J))
    S.sort()
    for _,_,J in S[:a.pairs]:
        if time.monotonic()>deadline:break
        pool=native+list(itertools.chain(*[D.get(k,{}).values()for k in J]));C['pools']+=1
        for _ in range(a.tries):
            U0=ub(pool,U,rng)
            if U0 is not None and len(U0)<=19:return make(U0,U,ax,row,col,0),dict(C)
        st,T0=synth(pool,U,row,col,ax);C[st]+=1
        if T0 is not None:return T0,dict(C)
    return None,dict(C)
out=[]
for j,ax in [(j,k)for j in range(len(F))for k in range(3)][a.offset:a.offset+a.charts]:
    if time.monotonic()>deadline:break
    T0,R=search(j,ax,F[j],W[j]);out.append(dict(packet=j,axis=ax,**R))
    print(j,ax,R,flush=True)
    if T0 is not None:
        with Path('FMM-A998-widthsix-candidate.log').open('x')as file:
            print('CANDIDATE',j,ax,len(T0),file=file)
            for t in T0:print(*t,file=file)
        print('CANDIDATE',j,ax,len(T0),flush=True);break
with Path(f'FMM-A998-widthsix-two-coset-synthesis-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x.get('pools',0)for x in out),flush=True)
