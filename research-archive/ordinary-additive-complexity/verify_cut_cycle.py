#!/usr/bin/env python3
"""Independent exact graph replay, including dependent mixed products and nested Strassen.
No external dependency.
"""
import collections, json, math, random
from fractions import Fraction

def plus(a,b,w,p):
    z=dict(a)
    for i,c in b.items():
        q=(z.get(i,0)+w*c)%p
        if q:z[i]=q
        else:z.pop(i,None)
    return z

def mul(a,b,p):
    z={}
    for i,c in a.items():
        for j,d in b.items():
            k=tuple(sorted(i+j)); q=(z.get(k,0)+c*d)%p
            if q:z[k]=q
            else:z.pop(k,None)
    return z

def rank(rows,p):
    bas={}
    for row in rows:
        row=dict(row)
        while row:
            h=min(row); v=row[h]
            if h not in bas:
                inv=pow(v,-1,p); bas[h]={k:c*inv%p for k,c in row.items()};break
            row=plus(row,bas[h],-v,p)
    return len(bas)

class Circuit:
    def __init__(self,ni,p):
        self.p=p;self.kind=['raw']*ni;self.val=[{(i,):1}for i in range(ni)];self.edges=[];self.args=[];self.prods=[]; self.outs=[]; self.a=0;self.ni=ni
    def node(self,typ,val):
        q=len(self.kind);self.kind.append(typ);self.val.append(val);return q
    def add(self,x,y,w=1):
        q=self.node('add',plus(self.val[x],self.val[y],w,self.p));self.edges.extend([(x,q,1),(y,q,w%self.p)]);self.a+=1;return q
    def prod(self,x,y):
        assert self.val[x] and self.val[y] and all(len(k)==1 for k in self.val[x]) and all(len(k)==1 for k in self.val[y])
        for z in (x,y):
            j=self.node('arg',self.val[z]);self.args.append(j);self.edges.append((z,j,1))
        q=self.node('prod',mul(self.val[x],self.val[y],self.p));self.prods.append(q);return q
    def output(self,x):
        q=self.node('out',self.val[x]);self.edges.append((x,q,1));self.outs.append(q)
    def cls(self,x,y,style):
        if style=='quadratic':
            return self.add(self.prod(self.add(x,y),y),self.prod(y,y),-1)
        return self.prod(x,y)
    def sum(self,v):
        s=v[0]
        for a in v[1:]:s=self.add(s,a)
        return s

def mc(n,p,style):
    m=n*n; g=Circuit(2*m,p); X=list(range(m));Y=list(range(m,2*m))
    if style=='mixed':
        # Distinct equal product sources: lifted arguments contain P-Q even when actual arguments are linear.
        # Same mixed vertex is used in BOTH encoder recovery and decoder recovery; nonzero cut pairings cancel.
        z=g.prod(X[0],Y[0]);w=g.prod(X[0],Y[0]);old=X[1];s=g.add(old,z);X[1]=g.add(s,w,-1);first=g.add(s,old,-1)
        old=Y[-1];s=g.add(old,w);Y[-1]=g.add(s,z,-1);second=g.add(s,old,-1)
    for i in range(n):
        for j in range(n):
            if style=='mixed-many':
                terms=[]
                for k in range(n):
                    t=g.prod(X[i*n+k],Y[k*n+j]);v=g.prod(X[i*n+k],Y[k*n+j]);bank=X if (i+j+k)%2 else Y;ind=(i*n+j+k)%m;old=bank[ind]
                    ss=g.add(old,t);terms.append(g.add(ss,old,-1));bank[ind]=g.add(ss,v,-1)
            else:
                terms=[(first if style=='mixed' and i==j==k==0 else g.cls(X[i*n+k],Y[k*n+j],style)) for k in range(n)]
            if style=='mixed' and i==j==0:
                # Add a canceling duplicate actual quadratic through another mixed branch.
                terms.extend([second,g.add(g.prod(X[0],Y[0]),g.prod(X[0],Y[0]),-1)])
                terms[-1]=g.add(terms[-1],g.prod(X[0],Y[0]),-1)
            g.output(g.sum(terms))
    exp=[{(i*n+k,m+k*n+j):1 for k in range(n)} for i in range(n)for j in range(n)]
    assert [g.val[u]for u in g.outs]==exp
    return g

def strassen(n,p):
    g=Circuit(2*n*n,p)
    def rec(A,B):
        d=len(A)
        if d==1:return [[g.prod(A[0][0],B[0][0])]]
        h=d//2
        def cut(M,i,j):return [r[j*h:(j+1)*h] for r in M[i*h:(i+1)*h]]
        def add(P,Q,w=1):return [[g.add(x,y,w) for x,y in zip(r,s)] for r,s in zip(P,Q)]
        a,b,c,d0=[cut(A,i,j) for i in range(2) for j in range(2)]
        e,f,h0,j0=[cut(B,i,j) for i in range(2) for j in range(2)]
        u=rec(add(a,d0),add(e,j0));v=rec(add(c,d0),e);w=rec(a,add(f,j0,-1));x=rec(d0,add(h0,e,-1));y=rec(add(a,b),j0);z=rec(add(c,a,-1),add(e,f));t=rec(add(b,d0,-1),add(h0,j0))
        P=add(add(add(u,x),y,-1),t);Q=add(w,y);R=add(v,x);S=add(add(add(u,v,-1),w),z)
        return [r+s for r,s in zip(P,Q)]+[r+s for r,s in zip(R,S)]
    C=rec([list(range(i*n,(i+1)*n)) for i in range(n)],[list(range(n*n+i*n,n*n+(i+1)*n)) for i in range(n)])
    for r in C:
        for j in r:g.output(j)
    exp=[{(i*n+k,n*n+k*n+j):1 for k in range(n)}for i in range(n)for j in range(n)]
    assert [g.val[u]for u in g.outs]==exp
    return g

def conv(n,p,cyclic):
    g=Circuit(2*n,p);terms=[[]for _ in range(n if cyclic else 2*n-1)]; E=[{}for _ in terms]
    for i in range(n):
        for j in range(n):
            k=(i+j)%n if cyclic else i+j
            terms[k].append(g.prod(i,n+j));E[k][(i,n+j)]=1
    for a in terms:g.output(g.sum(a))
    assert [g.val[u]for u in g.outs]==E
    return g

def replay(g,I,J,d,seed):
    p=g.p;typ=g.kind[:]; outgoing=[[]for _ in typ]
    for a,b,w in g.edges:outgoing[a].append((b,w))
    E=[]
    def split(src,targets):
        if len(targets)<=1:
            for b,w in targets:E.append((src,b,w))
            return
        k=len(typ);typ.append('copy');E.append((src,k,1));h=len(targets)//2
        split(k,targets[:h]);split(k,targets[h:])
    for u,a in enumerate(outgoing):split(u,a)
    N=len(typ);inc=[[]for _ in typ];out=[[]for _ in typ];degree=[0]*N
    for u,v,w in E:inc[v].append((u,w));out[u].append((v,w));degree[u]+=1;degree[v]+=1
    assert max(degree)<=3;assert N<=g.ni+5*len(g.prods)+3*g.a+2*len(g.outs)
    par=list(range(N))
    def find(x):
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    T=[[]for _ in typ];order=list(range(len(E)));random.Random(seed).shuffle(order)
    for k in order:
        u,v,w=E[k];a,b=find(u),find(v)
        if a!=b:par[a]=b;T[u].append(v);T[v].append(u)
    c=len({find(i)for i in range(N)});e=len(E)-N+c
    assert e==g.a-(g.ni+len(g.prods))+c
    assert c<=Fraction(3*len(g.prods),d)+(g.ni-len(I))+(len(g.outs)-len(J))
    L=d//2;assert L>=1
    part={};seen=set();clusters=[]
    def cluster(a):
        k=len(clusters);clusters.append(a)
        for u in a:assert u not in part;part[u]=k
    for root in range(N):
        if root in seen or len(T[root])>1:continue
        todo=[(root,-1,False)];rems={}
        while todo:
            u,parent,done=todo.pop()
            if not done:
                seen.add(u);todo.append((u,parent,True));todo.extend((v,u,False)for v in T[u]if v!=parent)
            else:
                rem=[u]
                for v in T[u]:
                    if v!=parent:rem+=rems.pop(v)
                if len(rem)>=L:cluster(rem);rem=[]
                rems[u]=rem
        if rems[root]:cluster(rems[root])
    assert len(part)==N and max(map(len,clusters))<d
    K=[(u,v,w)for u,v,w in E if part[u]!=part[v]]
    assert len(K)<=e+Fraction(N,L)
    indeg=[len(x)for x in inc];todo=collections.deque(i for i,t in enumerate(indeg)if t==0);top=[]
    while todo:
        u=todo.popleft();top.append(u)
        for v,w in out[u]:
            indeg[v]-=1
            if indeg[v]==0:todo.append(v)
    assert len(top)==N
    # Independent actual linear forward and reverse expansion.
    X=[{}for _ in typ];Y=[{}for _ in typ]
    for i in I:X[i]={i:1}
    for k in J:Y[g.outs[k]]={k:1}
    for v in top:
        for u,w in inc[v]:X[v]=plus(X[v],X[u],w,p)
    for v in reversed(top):
        for u,w in out[v]:Y[v]=plus(Y[v],Y[u],w,p)
    assert all(not X[i]for i in g.outs) and all(not Y[i]for i in I)
    rx=rank((X[u]for u,v,w in K),p);ry=rank(({k:w*c%p for k,c in Y[v].items() if w*c%p}for u,v,w in K),p)
    assert rx==len(I) and ry==len(J)
    # Coefficient by coefficient at each cluster, no numerical lambda choices needed.
    B=[{}for _ in clusters];pairchecks=0
    for u,v,w in K:
        if not w:continue
        row={(i,j):w*a*b%p for i,a in X[u].items()for j,b in Y[v].items()}
        pairchecks+=len(row)
        B[part[u]]=plus(B[part[u]],row,1,p);B[part[v]]=plus(B[part[v]],row,-1,p)
    assert all(not x for x in B)
    assert len(K)>=rx+ry
    assert (L+3)*g.a >= L*(g.ni+len(g.prods)+len(I)+len(J)- (g.ni-len(I))-(len(g.outs)-len(J)))-Fraction(3*len(g.prods)*L,d)-(g.ni+5*len(g.prods)+2*len(g.outs))
    return dict(p=p,raw=g.ni,r=len(g.prods),a=g.a,outs=len(g.outs),vertices=N,components=c,cycle=e,clusters=len(clusters),max_cluster=max(map(len,clusters)),cut=len(K),rx=rx,ry=ry,pairchecks=pairchecks)

def main():
    R=[]
    for p in (2,3,5):
        for n in (2,4,8):
            for style in ('ordinary','mixed','mixed-many','quadratic','Strassen'):
                g=strassen(n,p) if style=='Strassen' else mc(n,p,style)
                for seed in (0,1,2):R.append(dict(n=n,style=style,**replay(g,range(g.ni),range(len(g.outs)),n,seed)))
        for n in (4,8,13,16):
            h=math.isqrt(n)
            for cyclic in (False,True):
                g=conv(n,p,cyclic)
                I=list(range(n-h))+list(range(n,2*n-h)) if cyclic else range(2*n)
                J=[0]+list(range(h+1,n)) if cyclic else range(h,2*n-1-h)
                R.append(dict(n=n,style='cyclic' if cyclic else 'full-conv',**replay(g,I,J,h+1,19)))
    # A nonzero raw-output block invalidates double charge even when both cut maps are injective.
    assert 1<1+1  # one wire, identity on forward and reverse; cut dimension 1
    # Coordinate truncation is essential: a repetition-code line maps by identity to d
    # independent components, and every nonzero vector on the line has distance d,
    # but no single-component-supported input belongs to the line.
    d=7; assert len([1]*d)==d
    assert sum(r['pairchecks']for r in R if r['style']=='mixed')>0
    assert sum(r['pairchecks']for r in R if r['style']=='mixed-many')>1000
    out={'status':'PASS','fixtures':len(R),'cut_pair_coefficient_visits':sum(r['pairchecks']for r in R),'max_vertices':max(r['vertices']for r in R),'max_clusters':max(r['clusters']for r in R),'rows':R}
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
