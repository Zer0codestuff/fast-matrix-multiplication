"""Finite two-cube tree repair with either shared-arc or reversed-cycle inputs."""
import itertools,time,json,sys
from pathlib import Path
from e12_cube_steiner import canon,targets

def bits(k):
    while k:
        v=k&-k;k-=v;yield v.bit_length()-1

def problem(mode):
    p=[0,4,4] if mode=='shared' else [4,4,4]
    def lift(x,p):
        return canon(tuple((u+(k if u>0 else -k)) if u else u for u,k in zip(x,p)))
    dec=targets(0);which=dec+[lift(x,p) for x in dec]
    A=sorted({canon(x) for x in itertools.product(*(range(-4-h,5+h) for h in p))})
    I={x:i for i,x in enumerate(A)};S={I[q] for q in A if sum(bool(t) for t in q)<=1};S0=sum(1<<i for i in S)
    G=[];L0=[]
    for i,x in enumerate(A):
        K={I[canon(x[:j]+(t,)+x[j+1:])] for j in range(3) for t in range(-4-p[j],5+p[j]) if t!=x[j]}-{i}
        G.append(sum(1<<k for k in K));L0.append(K)
    base=json.loads(Path('E12-STEINER-ONE-ARC.json').read_text())
    def relabel(x,h,s):
        x=x[h:]+x[:h]
        return canon(tuple((1 if q>0 else -1)*(abs(q) if not s else 5-abs(q)) if q else q for q in x))
    B=[]
    for e in base:
        D={tuple(x) for u,v,w in e['edges'] for x in (u,v)}
        for h,s in itertools.product(range(3),range(2)):
            Z={relabel(x,h,s) for x in D};assert set(dec)<=Z;B.append(Z)
    B=list({frozenset(x) for x in B});base2=[{I[q] for q in X if sum(bool(v) for v in q)>=2} for X in B]
    base3=[{I[lift(q,p)] for q in X if sum(bool(v) for v in q)>=2} for X in B]
    return A,I,G,L0,S0,which,base2,base3

def run(mode='shared',size=2,limit=60):
    A,I,G,L0,S0,T,L,R=problem(mode);N=len(A);T0={I[x] for x in T};TM=sum(1<<i for i in T0);root=I[(0,0,0)]
    U=(1<<N)-1;R0=1<<root;assert len(T0)==16
    Base=sorted({frozenset(a|b) for a,b in itertools.product(L,R)},key=lambda q:tuple(sorted(q)))
    print('mode',mode,'templates',len(Base),'states',N,'repair',size,flush=True)
    tested=0;t=time.monotonic();result=dict(mode=mode,repair=size,variants=len(Base),states=N)
    def connected(q):
        unseen=q;C=[]
        while unseen:
            h=unseen&-unseen;P=0;r=h
            while r:
                P|=r;unseen&=~r;mask=0
                for i in bits(r):mask|=G[i]
                r=mask&unseen
            C.append(P)
        return C
    def potential(C,allow):
        Q=[]
        for c in C:
            h=0
            for i in bits(c):h|=G[i]
            Q.append(h&allow)
        return Q
    def export(a,old):
        a|=S0;CC=connected(a);C=next(q for q in CC if q&R0);assert TM&C==TM
        Q=[root];seen={root};trace=[]
        for j in Q:
            for i in sorted(L0[j]):
                if not (a>>i)&1 or i in seen:continue
                seen.add(i);Q.append(i);trace.append((j,i))
        parents={x:y for y,x in trace};save=set(T0);q=list(T0)
        for i in q:
            if i in parents and parents[i] not in save:save.add(parents[i]);q.append(parents[i])
        g=sum(1 for i in save if not ((S0>>i)&1))
        if g<30:result.update(status='exact-repair',paid=g,terminals=T,old_paid=len(old),edges=[(A[j],A[i]) for i,j in sorted(parents.items()) if i in save])
        return g<30
    def two(q,required,dic):
        groups={};which=0
        for x in dic:which|=x
        for i in bits(which):
            mask=sum(1<<j for j,k in enumerate(dic) if (k>>i)&1)
            groups[mask]=groups.get(mask,0)|(1<<i)
        for k,Lb in sorted(groups.items(),key=lambda x:-x[0].bit_count()):
            for j,Rb in groups.items():
                if (k|j)&required!=required:continue
                p=w=-1
                if k&j:
                    if k==j and Lb.bit_count()==1:continue
                    p=(Lb&-Lb).bit_length()-1;rr=Rb&~(1<<p)
                    if rr:w=(rr&-rr).bit_length()-1
                else:
                    for i in bits(Lb):
                        hits=G[i]&Rb
                        if hits:p=i;w=(hits&-hits).bit_length()-1;break
                if p>=0 and w>=0:return q|(1<<p)|(1<<w)
        return None
    for v,B in enumerate(Base):
        if time.monotonic()-t>limit:break
        assert len(B)==30 and T0<=set(B);H=sorted(set(B)-T0);b0=sum(1<<i for i in B)
        for combo in itertools.combinations(H,size):
            tested+=1
            q=S0|b0
            for i in combo:q&=~(1<<i)
            components=connected(q)
            required=sum(1<<i for i,c in enumerate(components) if c&(R0|TM))
            if required.bit_count()==1 and export(q,B):break
            allow=U&~q;dic=potential(components,allow);Q=allow
            for p in bits(required):Q&=dic[p]
            if Q and export(q|(Q&-Q),B):break
            if size>2:
                got=two(q,required,dic)
                if got and export(got,B):break
        if 'paid' in result:break
        if v%25==0:print('variant',v,'repairs',tested,round(time.monotonic()-t,1),flush=True)
    if 'paid' not in result:result['status']='bounded-no-witness' if time.monotonic()-t>limit else 'exhausted-neighborhood-no-witness'
    result.update(tested=tested,elapsed=time.monotonic()-t)
    Path(f'E12-TWO-CUBE-REPAIR-{mode}-{size}.json').write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items() if k not in ('edges','terminals')},flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'shared',int(sys.argv[2]) if len(sys.argv)>2 else 2,int(sys.argv[3]) if len(sys.argv)>3 else 60)
