"""Certified pair merges after admissible finite-field specialization of E20/C26/C27."""
from collections import defaultdict,Counter
from fractions import Fraction as F
import heapq,math,json,random,sys
from pathlib import Path
from e12_circuit import circuit,N
from evaluate_mod_fmm import clone,ModTape,live

def evalfp(T,p,nf=13,seed=692618):
    g=random.Random(seed);Z=[(0,)*nf]+[tuple(g.randrange(p) for _ in range(nf)) for i in range(T.n)]
    def f(i):return Z[i] if i>=0 else tuple(-q for q in Z[-i])
    for k,i,j in T.code[T.n+1:]:
        if k=='A':Z.append(tuple((a+b)%p for a,b in zip(f(i),f(j),strict=True)))
        else:Z.append(tuple((u*j)%p for u in f(i)))
    return Z

def modzero(T,rec,p):
    A={};H=[]
    def add(i,q):
        if not i or not q:return
        j=abs(i);v=q if i>0 else -q
        if j not in A:A[j]=v;heapq.heappush(H,-j)
        else:A[j]+=v
    for i,q in rec:add(i,q)
    while H:
        i=-heapq.heappop(H);q=A.pop(i)%p
        if not q:continue
        if i<=T.n:return False
        k,a,b=T.code[i]
        if k=='A':add(a,q);add(b,q)
        else:add(a,b*q)
    return True

def forms(T,ids,p,seed):
    F=evalfp(T,p,seed=seed);by=defaultdict(list);refs=[];res={};match=0;bad=0;zeros=0
    for i in sorted(set(map(abs,ids))):
        if not i:res[i]=(0,0);continue
        f=F[i];u=next((x for x in f if x),0)
        if not u and modzero(T,[(i,1)],p):res[i]=(0,0);zeros+=1;continue
        q=pow(u,-1,p) if u else 1;key=tuple(x*q%p for x in f)
        done=False
        for j,v in by[key]:
            if not u or not v:continue
            k=(u*pow(v,-1,p))%p
            if modzero(T,[(i,1),(j,-k)],p):res[i]=(j,k);match+=1;done=True;break
            else:bad+=1
        if not done:by[key].append((i,u));res[i]=(i,1)
    return res,dict(signals=len(res),equal_lines=match,distinct= len(res)-match-zeros,verified_nulls=zeros,fingerprint_rejects=bad)

def normalize(T,S,p,seed):
    R=[];stats=[]
    for i,t in enumerate(T):
        a,b=forms(t,[x[i+1] for x in S],p,seed+i);R.append(a);stats.append(b)
    Q=[]
    for w,*v in S:
        A=[]
        for i,j in enumerate(v):
            k,h=R[i][abs(j)];A.append(k);w=(w*h if j>=0 else -w*h)%p
        if w and all(A):Q.append((w,*A))
    return Q,stats

def pass_side(T,S,p,side):
    J=[i for i in range(3) if i!=side]
    H=defaultdict(list)
    for w,*q in S:H[tuple(q[j] for j in J)].append((w,q[side]))
    out=[];gain=0;n=len(S)
    for a,z in H.items():
        w=[0]*3
        for j,v in zip(J,a):w[j]=v
        if len(z)==1:
            k,w[side]=z[0];out.append((k,*w));continue
        h=sum(N(T[side],i)*q for q,i in z)
        if h.x:w[side]=h.x;out.append((1,*w))
    return out,n-len(out),sum(len(s)>1 for s in H.values())

def run(d=13,v='e20',p=5):
    assert p>3 and all(p%q for q in range(2,math.isqrt(p)+1)) and d%p not in ({0,1,2,4} if v=='homogeneous' else {0,1,2})
    if v=='e20':shape,T,out,W,*_=circuit(d,variant=v)
    else:
        from c26_circuit import compile
        shape,T,out,W,*_=compile(d,v,integral=True)
    U,O=zip(*(clone(t,o,p) for t,o in zip(T,out,strict=True)),strict=True)
    def mod(q):q=F(q);return (q.numerator*pow(q.denominator,-1,p))%p
    S=list(zip(map(mod,W),*O));r0=len(S);iters=[]
    for h in range(6):
        prev=len(S);S,profiles=normalize(U,S,p,71103+h)
        K=[]
        for i in range(3):
            S,g,n=pass_side(U,S,p,i);K.append([g,n])
        a=dict(round=h,before=prev,after=len(S),modes=K,line_profiles=profiles)
        iters.append(a);print(d,v,p,a,flush=True)
        if len(S)==prev:break
    z0,*R=zip(*S);g=random.Random(631337+d+p);a,b,c=shape
    W1=[];A,B,C=U
    # Build the output transposition over the merged physical coefficients.
    T3=ModTape(len(S),p);J=[T3.zero]*len(C.code)
    for i,(v,w) in enumerate(zip(R[2],z0,strict=True)):
        J[abs(v)]=J[abs(v)]+T3.atom(i)*(w if v>0 else -w)
    def put(i,x):
        j=abs(i);J[j]+=x if i>0 else -x
    for j in range(len(C.code)-1,C.n,-1):
        k,v,w=C.code[j];q=J[j]
        if not q.x:continue
        if k=='A':put(v,q);put(w,q)
        else:put(v,w*q)
    O3=[v.x for v in J[1:1+C.n]]
    for _ in range(3):
        x=[g.randrange(p) for i in range(a*b)];y=[g.randrange(p) for i in range(b*c)]
        L=A.evaluate(x,R[0]);Q=B.evaluate(y,R[1]);M=T3.evaluate([u*v%p for u,v in zip(L,Q,strict=True)],O3)
        E=[sum(x[i*b+j]*y[j*c+k] for j in range(b))%p for k in range(c) for i in range(a)]
        assert M==E
    cnt=[dict(A=r['A'],S=r['S']) for _,r in (live(t,o) for t,o in [(A,R[0]),(B,R[1]),(T3,O3)])]
    D=dict(d=d,variant=v,prime=p,rank_upper_before=r0,rank_upper_after=len(S),rank_reduction=r0-len(S),
           exact_pair_transports=iters,output_entries_checked=3*a*c,linear=sum(sum(q.values()) for q in cnt),counts=cnt)
    D['variant']=sys.argv[2] if len(sys.argv)>2 else 'e20'
    Path(f'FMM-FIELD-PAIR-d{d}-{D["variant"]}-p{p}.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items() if k!='exact_pair_transports'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
