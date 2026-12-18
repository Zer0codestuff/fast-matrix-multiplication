"""Find rationally proportional signals by fingerprints; certify every rewrite exactly."""
from collections import defaultdict
from functools import cache
from fractions import Fraction as F
import heapq,random
from e12_circuit import Tape

P=(1<<61)-1
@cache
def mod(q):
    q=F(q)
    if q.denominator%P==0:raise ValueError(q)
    return (q.numerator*pow(q.denominator,-1,P))%P

def zero(T,start):
    A=defaultdict(F);H=[]
    def add(i,v):
        j=abs(i)
        if j==0 or not v:return
        if j not in A:heapq.heappush(H,-j)
        A[j]+=v if i>0 else -v
    for i,v in start:add(i,v)
    while H:
        i=-heapq.heappop(H);v=A.pop(i)
        if not v:continue
        if i<=T.n:return False
        k,a,b=T.code[i]
        if k=='A':add(a,v);add(b,v)
        else:add(a,b*v)
    return True

def merge(T,outs,only_equal=False):
    live,initial=T.live(outs)
    g=random.Random(63181);nf=3
    F0=[(0,)*nf]+[tuple(g.randrange(1,P) for _ in range(nf)) for i in range(T.n)]
    V=[F(0)]+[F(g.randrange(-100000,100001)) for i in range(T.n)]
    def val(i):return V[i] if i>=0 else -V[-i]
    def fp(i):return F0[i] if i>=0 else tuple(-f for f in F0[-i])
    out=Tape(T.n);node={0:out.zero};ratio={0:F(0)};where={};stats=dict(equal=0,proportion=0,zero=0,collision=0)
    for i in range(1,len(T.code)):
        if i>T.n:
            k,a,b=T.code[i]
            if k=='A':
                V.append(val(a)+val(b));F0.append(tuple((p+q)%P for p,q in zip(fp(a),fp(b))))
            else:
                V.append(val(a)*b);F0.append(tuple(p*mod(b)%P for p in fp(a)))
        if i not in live:continue
        f=F0[i];x=next((x for x in f if x),0)
        if not x and not V[i] and zero(T,[(i,F(1))]):
            node[i]=out.zero;ratio[i]=F(0);stats['zero']+=1;continue
        if only_equal:
            key=min(f,tuple((-v)%P for v in f))
        else:
            q=pow(x,-1,P) if x else 1;key=tuple((q*v)%P for v in f)
        done=False
        if V[i]:
            for j in where.get(key,()):
                if not V[j]:continue
                q=V[i]/V[j]
                if only_equal and abs(q)!=1:continue
                if zero(T,[(i,F(1)),(j,-q)]):
                    node[i]=node[j];ratio[i]=q*ratio[j]
                    stats['equal' if abs(q)==1 else 'proportion']+=1;done=True;break
                else:stats['collision']+=1
        if done:continue
        where.setdefault(key,[]).append(i);ratio[i]=F(1)
        if i<=T.n:node[i]=out.atom(i-1);continue
        def v(j):return node[abs(j)]*(ratio[abs(j)] if j>=0 else -ratio[-j])
        k,a,b=T.code[i];node[i]=v(a)+v(b) if k=='A' else v(a)*b
    newouts=[(node[abs(i)]*(1 if i>0 else -1)).x for i in outs];assert all(newouts)
    return out,newouts,[ratio[abs(i)] for i in outs],stats
