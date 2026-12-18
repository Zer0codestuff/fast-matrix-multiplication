"""Certify expanded native basis upper rank by recovering each new modular relation exactly."""
from fmm_a164_D13_native_bridge_kernel import *
from math import isqrt
class Pivot:
 def __init__(self,p):self.p=p;self.H={};self.B=[]
 def add(self,P):
    p=self.p;v={j:k%p for j,k in P if k%p};U={}
    while v:
        h=min(v);g=v[h];W=self.H.get(h)
        if W is None:
            j=len(self.B);self.B.append(dict(P));s=pow(g,-1,p)
            self.H[h]=({k:c*s%p for k,c in v.items()}, {**{k:-c*s%p for k,c in U.items()},j:s})
            return j,None
        X,V=W
        for k,c in X.items():
            z=(v.get(k,0)-g*c)%p
            if z:v[k]=z
            elif k in v:del v[k]
        for k,c in V.items():
            z=(U.get(k,0)+g*c)%p
            if z:U[k]=z
            elif k in U:del U[k]
    return None,U

def recon(a,p):
    r0,r1=p,a;t0,t1=0,1;b=isqrt(p//2)
    while r1>b:
        q=r0//r1;r0,r1=r1,r0-q*r1;t0,t1=t1,t0-q*t1
    if not t1 or abs(t1)>b or math.gcd(r1,t1)!=1:return None
    if (r1-t1*a)%p:return None
    return F(r1,t1)

def check(P,R,B):
    V={i:F(-u) for i,u in P}
    for i,w in R.items():
        for j,c in B[i].items():V[j]=V.get(j,0)+w*c
    return not any(V.values())

def main():
    import argparse,signal
    p=argparse.ArgumentParser();p.add_argument('d13',type=Path);p.add_argument('ref',type=Path);p.add_argument('out',type=Path);p.add_argument('--native',nargs='+',type=Path,required=True);p.add_argument('--inserted',nargs='+',type=Path,required=True);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
    def interrupted(*args):raise TimeoutError()
    signal.signal(signal.SIGALRM,interrupted);signal.alarm(a.seconds)
    sh,T=data(a.d13);U=[primitive_triple(t) for t in T];L=[w for w,q in U];old=set(L);ref=json.loads(a.ref.read_bytes())
    assert len(set(L))==len(L) and ref['kernel_dimension']==2
    Q=set()
    for f in a.native:
        h,V=srcdata(f);assert h==sh;Q.update(primitive_triple(t)[0] for t in V)
    N=sorted(Q);assert len(N)==ref['native_directions'] and not old.intersection(Q)
    P0=[];M=Pivot(1000000007);cert=[];orders=[];counts=Counter();new=[]
    def pairs(v):return list(sp((v,1),sh))
    def fit(R,P):
        p=M.p
        for f in (lambda w:F(w if w<=p//2 else w-p),lambda w:recon(w,p)):
            Z={i:f(w) for i,w in R.items()}
            if all(x is not None for x in Z.values()) and check(P,Z,M.B):return Z
        return None
    def emit():
        with a.out.open('x') as q:json.dump(dict(shape=sh,prime=M.p,result=orders,approximate=False,native_base=N,
            bridge_input=str(a.ref),extra_columns=new,verified_sparse_full_triple_relations=cert,pivot_labels=P0),q,indent=2);q.write('\n')
    try:
        for i,v in enumerate(N):
            j,R=M.add(pairs(v))
            if j is not None:P0.append([0,i])
        assert len(M.B)==ref['native_basis_rank']
        # Full exact native seed rank is in A162; reverify the actual isolated D13 relation.
        t={}
        for i,c in ref['independent_native_weights']:
            for k,v in pairs(N[i]):t[k]=t.get(k,0)+c*v
        for i,c in ref['independent_d13_weights']:
            for k,v in pairs(L[i]):t[k]=t.get(k,0)+c*v
        assert all(v==0 for v in t.values())
        for f in a.inserted:
            Z=json.loads(f.read_bytes());n0=0
            for r in Z['results']:
                for w,c,x in r.get('inserted',[]):
                    v=tuple(tuple(map(int,u)) for u in w)
                    if v in Q:continue
                    Q.add(v);i=len(new);new.append(v);S=pairs(v);j,R=M.add(S)
                    if j is not None:P0.append([1,i]);counts['independent']+=1;continue
                    q=fit(R,S)
                    if q is None:counts['unresolved']+=1;continue
                    counts['verified_exact_relations']+=1
                    cert.append([i,[[j,v.numerator,v.denominator] for j,v in sorted(q.items())]])
            # Independently add the same D13 columns to a temporary copy of the exact native basis.
            Y=Pivot(M.p);Y.B=list(M.B);Y.H=dict(M.H);rank0=len(Y.B)
            ind=[]
            for i,t in enumerate(L):
                j,R=Y.add(pairs(t))
                if j is not None:ind.append(i)
            row=dict(source=str(f),directions=len(Q),native_mod_rank=rank0,
                native_exact_rank_interval=[rank0,rank0+counts['unresolved']],D13_mod_quotient_rank=len(ind),
                D13_exact_quotient_nullity_interval=[2,len(L)-len(ind)+counts['unresolved']],counts=dict(counts),D13_pivot_indices=ind)
            assert row['D13_exact_quotient_nullity_interval'][1]>=2
            orders.append(row);print({k:v for k,v in row.items() if not isinstance(v,list)},row['D13_exact_quotient_nullity_interval'],flush=True)
    except TimeoutError:
        orders.append(dict(incomplete=True,reason='CPU cap; conclusions only from completed sources above'))
    finally:emit()
if __name__=='__main__':
    import math
    main()
