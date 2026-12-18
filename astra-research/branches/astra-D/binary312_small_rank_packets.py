"""Small A209 packets with a relation in all factors and exact low-dimensional replacement tests."""
from binary312_all_pair_segre import *
from math import comb
from time import monotonic
from itertools import combinations
def circuits(T,ax,include_five=False):
    n=len(T);D=defaultdict(list);J=defaultdict(list);C=set()
    for i,t in enumerate(T):J[t[ax]].append(i)
    for L in J.values():
        for i,j in combinations(L,2):C.add((1<<i)|(1<<j))
    for i,j in combinations(range(n),2):
        u=T[i][ax]^T[j][ax]
        if u:D[u].append((i,j))
    for u,L in D.items():
        for i,j in L:
            if u in J:
                for k in J[u]:
                    if k>j:C.add((1<<i)|(1<<j)|(1<<k))
        for (i,j),(k,l) in combinations(L,2):
            if k<=j:continue
            if T[i][ax] not in {T[k][ax],T[l][ax]}:
                C.add((1<<i)|(1<<j)|(1<<k)|(1<<l))
    if include_five:
        X=[t[ax]for t in T]
        for i,j,k in combinations(range(n),3):
            a,b,c=X[i],X[j],X[k]
            if a==b or a==c or b==c:continue
            for u,v in D.get(a^b^c,()):
                if u<=k or X[u]in (a,b,c) or X[v]in (a,b,c):continue
                C.add((1<<i)|(1<<j)|(1<<k)|(1<<u)|(1<<v))
    return sorted(C,key=lambda q:(q.bit_count(),q))
def pairs_coverage(C,w):
    order=sorted(range(3),key=lambda j:len(C[j]))
    A,B,E=[C[h]for h in order]
    Q=defaultdict(list)
    for y in B:
        for i in bits(y):Q[i].append(y)
    P=set()
    for u in A:
        k=u.bit_count()
        terms=(B if k<=w-2 else {y for j in bits(u)for y in Q[j]})
        for v in terms:
            z=u|v
            if z.bit_count()>w:continue
            P.add(z)
    Q=defaultdict(list)
    for y in E:
        for i in bits(y):Q[i].append(y)
    out=set()
    for u in sorted(P,key=int.bit_count,reverse=True):
        k=u.bit_count()
        terms=(E if k<=w-2 else {y for j in bits(u)for y in Q[j]})
        for v in terms:
            z=u|v
            if z.bit_count()>w:continue
            out.add(z)
    return out,order,len(P)
def marg(T,a):
    return [Linear(t[i]for t in T)for i in range(3)]
def rankeq(T,h): 
    a,b=(h+1)%3,(h+2)%3
    q=defaultdict(int)
    for t in T:
        for i in bits(t[h]):q[i]^=outer(t[a],t[b],D[b])
    R=list(Linear(q.values()).p.values())
    rows=[]
    for z in span(R):
        if not z:continue
        L=decode(z,D[b])
        if L is not None:rows.append((z,L))
    K=[];P=Linear()
    for z,L in rows:
        if P.push(z):K.append((z,L))
    if len(K)!=len(R):return len(K),None
    import binary312_pair_dep as Dep
    F=Dep.Quotient([x[0]for x in K]);w=[0]*len(K)
    for i,z in q.items():
        r,c=F.reduce(z);assert not r
        for j in bits(c):w[j]|=1<<i
    Y=[]
    for j,(z,(v,u))in enumerate(K):
        Z=[0,0,0];Z[h]=w[j];Z[a],Z[b]=v,u;Y.append(tuple(Z))
    assert len(Y)==len(R) and exact(Y)==exact(T)
    return len(K),Y

def run(opt):
    T=load_all()[0];assert exact(T)==target
    C=[circuits(T,h)for h in range(3)]
    print('circuits',[(h,sorted(Counter(x.bit_count()for x in V).items()))for h,V in enumerate(C)],flush=True)
    U,order,n2=pairs_coverage(C,opt.width)
    if opt.complete5:
        assert opt.width==5
        for q in list(U):
            if q.bit_count()==4:
                U.update(q|1<<j for j in range(len(T))if not q>>j&1)
        for h in range(3):
            F=circuits(T,h,True);K5=[z for z in F if z.bit_count()==5]
            print('five circuits',h,len(K5),flush=True)
            for z in K5:
                V=[T[j]for j in bits(z)]
                if all(len(Linear(x[i]for x in V).p)<=4 for i in range(3)):U.add(z)
    print('covered packets',len(U),'after2',n2,'order',order,'length',sorted(Counter(x.bit_count()for x in U).items()),flush=True)
    ambiguous=[];hits=[];classes=Counter();checked=[]
    for q in sorted(U,key=lambda x:(x.bit_count(),x)):
        K=list(bits(q));P=[T[i]for i in K];R=[len(W.p)for W in marg(P,K)];n=len(K);r=max(R)
        if r==n:continue
        classes[n,*R]+=1
        sanity=[]
        for h in range(3):
            if R[h]==r:
                s,Y=rankequate(P,h)
                if Y:
                    F=reduce([t for i,t in enumerate(T)if i not in K]+Y)
                    assert len(F)<313 and exact(F)==target
                    hits.append(dict(removed=K,new=Y,scheme=sorted(F),shape=R,rank=len(F)))
                    print('FOUND:',K,R,len(F),flush=True)
                    if opt.stop:break
                else:sanity.append((h,s))
        if hits and opt.stop:break
        if n-r>=2:
            ambiguous.append(dict(removed=K,shape=R,rankeq=sanity))
        if len(checked)<100:checked.append(dict(removed=K,shape=R,rankeq=sanity))
    print('done ambiguous',len(ambiguous),'hits',len(hits),flush=True)
    opt.output.write_text(json.dumps(dict(width=opt.width,circuits=[sorted(Counter(x.bit_count()for x in V).items())for V in C],candidate_packets=len(U),classes=[[*k,v]for k,v in sorted(classes.items())],samples=checked,ambiguous=ambiguous,wins=hits),indent=2))
rankequate=rankeq
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('--width',type=int,default=5);p.add_argument('--complete5',action='store_true');p.add_argument('--stop',action='store_true');run(p.parse_args())
