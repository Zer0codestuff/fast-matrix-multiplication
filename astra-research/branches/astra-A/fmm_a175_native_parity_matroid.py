"""Min odd scalar support in catalog modulo 2; keeps full native proxy, arbitrary old weights."""
from fmm_a158_native_pool_parity_quotient import *
from fmm_a162_rational_rescaling_pool import primitive_triple
from itertools import product
import random

def indices(x):
    while x:
        h=x&-x;x^=h;yield h.bit_length()-1

def gray(u,V,deadline):
    q=u;c=q.bit_count();b=q
    for z in range(1,1<<len(V)):
        if z%8192==0 and time.monotonic()>deadline:return None,b
        q^=V[(z&-z).bit_length()-1]
        w=q.bit_count()
        if w<c:c=w;b=q
    return c,b

def kernel(C):
    X={};G=[];rows=[];parents=list(range(len(C)));size=[1]*len(C)
    def root(i):
        while i!=parents[i]:parents[i]=parents[parents[i]];i=parents[i]
        return i
    for i,q in enumerate(C):
        s=1<<i
        while q:
            h=(q&-q).bit_length()-1
            w=X.get(h)
            if w is None:X[h]=(q,s);break
            q^=w[0];s^=w[1]
        else:
            G.append(s);A=list(indices(s));p=root(A[0])
            for k in A[1:]:
                k=root(k)
                if k==p:continue
                if size[k]>size[p]:p,k=k,p
                parents[k]=p;size[p]+=size[k]
    H=defaultdict(list);K=defaultdict(list)
    for i in range(len(C)):H[root(i)].append(i)
    for t in G:K[root((t&-t).bit_length()-1)].append(t)
    return len(X),[(H[i],K[i]) for i in H]

def groups(C,baseline,deadline):
    r,B=kernel(C);out=[]
    for I,G in sorted(B,key=lambda q:(len(q[1]),len(q[0])),reverse=True):
        V=sum(1<<j for j in I);u=V&baseline
        e=Counter();E={j:0 for j in I}
        for h,s in enumerate(G):
            for j in indices(s):E[j]|=1<<h
        for j,g in E.items():e[g,bool(u>>j&1)]+=1
        lb=e[0,True];W=[]
        for t in sorted(set(g for g,s in e)-{0}):
            a,b=e[t,False],e[t,True];lb+=min(a,b)
            if a!=b:W.append((t,int(b>a),abs(a-b)))
        chosen=[];known=None
        if len(G)<=22 and time.monotonic()<deadline:
            known,s=gray(u,G,deadline);chosen=list(indices(s))
        row=dict(columns=len(I),nullity=len(G),anchor_ones=u.bit_count(),raw_complement_lower_bound=lb,objective_masks=len(W),exact_minimum=known,best_support=chosen)
        if known is None:row.update(directions=I,anchor=list(indices(u)),basis=[list(indices(z)) for z in G],remaining_weighted_masks=[[hex(g),v,w] for g,v,w in W])
        out.append(row)
    return r,out

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('--native',nargs='+',type=Path,required=True);p.add_argument('--inserted',nargs='*',type=Path,default=[]);p.add_argument('--seconds',type=int,default=45);a=p.parse_args();d=time.monotonic()+a.seconds
    Q=set();R=[];anchor=[];C=[];D={}
    for f in a.native:
        h,T=srcdata(f)
        if not anchor:sh=h;anchor=[primitive_triple(t)[0] for t in T]
        assert sh==h;Q.update(primitive_triple(t)[0] for t in T)
    O=[];X=set();N={};b=0
    for w in anchor:
        z=bcol((w,1),sh)
        if z not in N:N[z]=len(C);C.append(z);O.append(w)
        b^=1<<N[z]
    T=0
    for j in indices(b):T^=C[j]
    target=0
    m,n,q=sh
    for i,j,k in product(*map(range,sh)):target|=1<<((i*n+j)*n*q*q*m+(j*q+k)*q*m+k*m+i)
    assert T==target
    print('anchor',len(anchor),b.bit_count(),flush=True)
    for f in [None]+a.inserted:
        if f:
            for r in json.loads(f.read_bytes())['results']:
                for w,s,c in r.get('inserted',[]):Q.add(tuple(tuple(map(int,v)) for v in w))
        for w in sorted(Q-X):
            z=bcol((w,1),sh)
            if z not in N:N[z]=len(C);C.append(z);O.append(w)
        X|=Q
        r,Y=groups(C,b,d)
        Z=dict(last_source=f and str(f),primitive_columns=len(Q),binary_columns=len(C),rank=r,num_components=len(Y),
              parity_lower_bound=sum(s['raw_complement_lower_bound'] if s['exact_minimum'] is None else s['exact_minimum'] for s in Y),
              components=Y)
        R.append(Z);print({**{k:v for k,v in Z.items() if k!='components'},'largest':[{k:v for k,v in z.items() if not isinstance(v,list)} for z in Y[:8]]},flush=True)
    with a.out.open('x') as q:json.dump(dict(format=sh,anchor_rank=len(anchor),column_directions=O,binary_matroid_components=R,
        scope='Relaxation to minimum number of odd scalar products in explicitly specified native catalog; duplicate binary columns merged, which can only lower this minimum for integral exact rank.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
