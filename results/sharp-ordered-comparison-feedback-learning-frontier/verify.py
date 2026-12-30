import itertools as it
import functools as ft
import json
from fractions import Fraction as F
from math import comb

count = {}
def tick(key, n=1):
    count[key]=count.get(key,0)+n

def game(nx,K,full=True):
    H=list(it.product(range(K),repeat=nx))
    N=(1<<len(H))-1
    cut=[[(sum(1<<j for j,h in enumerate(H) if h[x]>=c)) for c in range(K+1)] for x in range(nx)]
    @ft.lru_cache(None)
    def D(V):
        if not V:return -1
        z=0
        for row in cut:
            for C in row:
                A=V&C;B=V^A
                if A and B:z=max(z,1+min(D(A),D(B)))
        return z
    @ft.lru_cache(None)
    def L(V):
        if not V:return -1
        best=0
        for x in range(nx):
            rs=[]
            for y in range(K):
                A=V&cut[x][y]&~cut[x][y+1]
                if A:rs.append(L(A) if A!=V else 0)
            if len(rs)>1:best=max(best,1+sorted(rs)[-2])
        return best
    @ft.lru_cache(None)
    def minimax(V,T):
        if not T or not V:return 0
        best=0
        for x in range(nx):
            res=[]
            for a in range(K):
                lower=V&~cut[x][a];equal=V&cut[x][a]&~cut[x][a+1];upper=V&cut[x][a+1]
                vals=[b+minimax(W,T-1) for b,W in zip((1,0,1),(lower,equal,upper)) if W]
                res.append(max(vals))
            best=max(best,min(res))
        return best
    def soa(V,C):return int(D(V&C)>=D(V&~C))
    def choose(V,x):
        p=[soa(V,C) for C in cut[x]]
        assert p[0]==1 and p[-1]==0
        a=next(j for j in range(K) if p[j] and not p[j+1])
        return a
    masks=list(range(1,N+1)) if full else [N]+[(j*104729+j*j*173+1)&N for j in range(1,1501)]
    for V in set(masks)-{0}:
        d,Dv=L(V),D(V)
        assert d<=Dv
        assert (1<<Dv)<=sum(comb(Dv,j)*K**j for j in range(min(Dv,d)+1))
        tick('dimension_and_path_count',2)
        for t in range(Dv+2):
            assert minimax(V,t)==min(Dv,t)
            tick('actual_comparison_game_values')
        for x in range(nx):
            a=choose(V,x)
            for W in (V&~cut[x][a],V&cut[x][a+1]):
                if W:
                    assert D(W)<Dv
                    tick('physical_SOA_wrong_branch')
            for C in cut[x]:
                s=soa(V,C)
                for b in (0,1):
                    good=V&(C if b else ~C);bad=V^good
                    ratio=(F(0) if not good else F(4)**(D(good)-Dv))+(F(0) if not bad else F(4)**(D(bad)-Dv-1))
                    assert ratio<=(F(17,16) if b==s else F(1,2))
                    tick('exact_rank_weight_ratios')

    if nx<=2:
        masks2=sorted(set([1,N,N//3,N//5,N^1,N^(1<<(len(H)//2))]))
        for V in masks2:
            if not V:continue
            base=D(V)
            def pot(state):return sum(F(4)**(D(W)-e) for W,e in state)
            def visit(state,seq,m,old):
                if len(seq)==4:
                    r=min(sum(H[j][x]!=y for x,y in seq) for j in range(len(H)) if V>>j&1)
                    assert pot(state)>=F(4)**(-r)
                    assert F(4)**(-r)<=F(4)**base*F(25,32)**m
                    tick('complete_corrupted_sequences',2)
                    return
                for x in range(nx):
                    pred=[]
                    for C in cut[x]:
                        w0=w1=F(0)
                        for W,e in state:
                            w=F(4)**(D(W)-e)
                            if soa(W,C):w1+=w
                            else:w0+=w
                        pred.append(int(w1>=w0))
                    a=next(j for j in range(K) if pred[j] and not pred[j+1])
                    # In a gap with no original candidate both split patterns are equal;
                    # therefore the descent necessarily chooses a physical candidate.
                    assert V&cut[x][a]&~cut[x][a+1]
                    for y in range(-1,K+1):
                        if y==a:visit(state,seq+[(x,y)],m,old)
                        else:
                            b=int(y>a);C=cut[x][a+b]
                            assert pred[a+b]!=b
                            nxt=[]
                            for W,e in state:
                                A=W&(C if b else ~C);B=W^A
                                if A:nxt.append((A,e))
                                if B:nxt.append((B,e+1))
                            p=pot(nxt)
                            assert p<=F(25,32)*old
                            tick('physical_corrupted_mistakes')
                            visit(nxt,seq+[(x,y)],m+1,p)
            visit([(V,0)],[],0,F(4)**base)

    def construct(V,depth,prefix,seed,nodes,witness):
        if depth==0:
            members=[i for i in range(len(H)) if V>>i&1]
            witness[prefix]=H[members[(seed+sum(prefix)*17)%len(members)]]
            return
        opts=[]
        for x in range(nx):
            for c,C in enumerate(cut[x]):
                A=V&C;B=V^A
                if D(A)>=depth-1 and D(B)>=depth-1:opts.append((x,c,B,A))
        x,c,B,A=opts[(seed+sum(prefix)*11+len(prefix)*13)%len(opts)]
        nodes[prefix]=(x,c)
        construct(B,depth-1,prefix+(0,),seed,nodes,witness)
        construct(A,depth-1,prefix+(1,),seed,nodes,witness)
    for h in range(1,min(6,D(N))+1):
        for seed in range(12):
            nodes={};witness={}
            construct(N,h,(),seed,nodes,witness)
            for tape in range(16):
                def action(x,history,t):
                    b=tape+11*x+7*t
                    for j,s in enumerate(history):b=(b*37+(s+1)*19+j) % 1009
                    return b%K
                seen=set()
                for path,lab in witness.items():
                    hist=[];flags=[];wrong=[]
                    for t,b in enumerate(path):
                        x,c=nodes[path[:t]];a=action(x,hist,t)
                        y=lab[x];s=(y>a)-(y<a)
                        assert int(y>=c)==b
                        hist.append(s);flags.append(int(s!=0))
                        if s:wrong.append((s,b))
                    code=(tuple(flags),tuple(wrong))
                    assert code not in seen;seen.add(code)
                    rec=[];hist=[];j=0
                    for t,z in enumerate(flags):
                        x,c=nodes[tuple(rec)];a=action(x,hist,t)
                        if not z:s=0;b=int(a>=c)
                        else:s,b=wrong[j];j+=1
                        rec.append(b);hist.append(s)
                    assert tuple(rec)==path
                    tick('literal_causal_path_codes')
                for k in range(h+1):
                    assert sum(sum(c[0])<=k for c in seen)<=sum(comb(h,j)*4**j for j in range(k+1))
                    tick('actual_code_ball_counts')

for args in ((1,2,True),(1,3,True),(2,2,True),(2,3,True),(3,2,True),(2,4,False)):
    game(*args)
assert 8**6<7**7
tick('integer_entropy_guard')
for d in range(1,15):
    for K in range(2,35):
        assert d*(K.bit_length()-1)>=d
        tick('product_class_guards')
print(json.dumps(dict(sorted(count.items()),total=sum(count.values())),sort_keys=True,indent=2))
