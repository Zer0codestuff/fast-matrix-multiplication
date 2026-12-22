"""Exact signed-wire, addition/subtraction-only linear DAGs."""
from collections import defaultdict
from pathlib import Path
import subprocess

class Tape:
    def __init__(self,n,hashing=True):
        self.n=n; self.gates=[]; self.hashing=hashing; self.intern={}; self.scale={}
    def add(self,a,b):
        if not a:return b
        if not b:return a
        if a==-b:return 0
        if abs(a)>abs(b):a,b=b,a
        sign=-1 if a<0 else 1
        a*=sign;b*=sign
        if self.hashing and (a,b) in self.intern:return sign*self.intern[a,b]
        w=self.n+len(self.gates)+1
        self.gates.append((a,b));self.intern[a,b]=w
        assert abs(a)<w and abs(b)<w
        return sign*w
    def times(self,a,n):
        if n<0:return -self.times(a,-n)
        if not n or not a:return 0
        if n==1:return a
        if a<0:return -self.times(-a,n)
        if (a,n) not in self.scale:
            if n==15:
                z=self.add(self.times(a,16),-a)
            elif n%2==0:
                x=self.times(a,n//2);z=self.add(x,x)
            else:
                z=self.add(self.times(a,n-1),a)
            self.scale[a,n]=z
        return self.scale[a,n]
    def summed(self,terms):
        q=sorted((x for x in terms if x),key=lambda x:(abs(x),x<0))
        v=0
        for x in q:v=self.add(v,x)
        return v
    def prune(self,out):
        needed=set(map(abs,out));g=[]
        for j,(a,b) in reversed(tuple(enumerate(self.gates,self.n+1))):
            if j in needed:
                needed.update((abs(a),abs(b)));g.append((j,a,b))
        key={j:j for j in range(1,self.n+1)}
        for j,a,b in reversed(g):key[j]=self.n+len(key)-self.n+1
        def conv(w):return (1 if w>0 else -1)*key[abs(w)] if w else 0
        return dict(inputs=self.n,gates=[(conv(a),conv(b)) for _,a,b in reversed(g)],outputs=[conv(x) for x in out])

def eval_tape(t,x,add=lambda a,b:a+b,sub=lambda a,b:a-b):
    v=[None]+list(x)
    zero=sub(v[1],v[1])
    v[0]=zero
    def r(i):
        if i>=0:return v[i]
        return sub(zero,v[-i])
    for a,b in t['gates']:v.append(add(r(a),r(b)))
    return [r(i) for i in t['outputs']]

def validate(t,rows):
    n=t['inputs']
    v=[{}]+[{i:1} for i in range(n)]
    def lin(a,b):
        q={}
        for w in (a,b):
            s=1 if w>0 else -1
            for i,c in v[abs(w)].items():q[i]=q.get(i,0)+s*c
        return {i:c for i,c in q.items() if c}
    for a,b in t['gates']:
        assert 0<abs(a)<len(v) and 0<abs(b)<len(v)
        v.append(lin(a,b))
    got=[lin(w,0) for w in t['outputs']]
    assert got==rows
    return True

def transpose_rows(rows,n):
    res=[{} for _ in range(n)]
    for j,r in enumerate(rows):
        for i,c in r.items():res[i][j]=c
    return res

def reverse(t):
    n=t['inputs']
    o=t['outputs']
    T=Tape(len(o));pool=defaultdict(list)
    for j,w in enumerate(o,1):
        if w:pool[abs(w)].append(j if w>0 else -j)
    for j,(a,b) in reversed(tuple(enumerate(t['gates'],n+1))):
        x=T.summed(pool[j])
        for w in (a,b):
            if x:pool[abs(w)].append(x if w>0 else -x)
    return T.prune([T.summed(pool[j]) for j in range(1,n+1)])

def multiply_tapes(a,b):
    # Evaluate a, then b. Retain their common signed wire identities.
    p=Tape(a['inputs'])
    def graft(t,inp):
        index=[0]+list(inp)
        def x(w):return index[abs(w)]*(1 if w>=0 else -1)
        for u,v in t['gates']:index.append(p.add(x(u),x(v)))
        return [x(w) for w in t['outputs']]
    out=graft(a,list(range(1,a['inputs']+1)))
    out=graft(b,out)
    return p.prune(out)

def cse(rows,n,mode=2,weight=2,order=None,normalize=1,binary=None):
    if order is None:order=list(range(n))
    ix={w:j for j,w in enumerate(order)}
    raw=[];uniq={};out=[]
    for r in rows:
        a=sorted((ix[i],c) for i,c in r.items() if c)
        if not a:
            out.append((None,0));continue
        c=-1 if a[0][1]<0 else 1
        if normalize==2:
            from math import gcd
            c*=gcd(*(v for _,v in a))
        a=tuple((i,k//c) for i,k in a)
        if a not in uniq:
            uniq[a]=len(raw);raw.append(a)
        out.append((uniq[a],c))
    exe=binary or Path(__file__).with_name('shared_pairs.run')
    l=[f'{n} {len(raw)} {mode} -1 {weight}']
    l.extend(str(len(r))+' '+ ' '.join(f'{a} {b}' for a,b in r) for r in raw)
    x=subprocess.run([str(exe)],input='\n'.join(l)+'\n',capture_output=True,text=True,check=True)
    rr=x.stdout.splitlines();L,nrows,_=map(int,rr[0].split());assert nrows==len(raw)
    T=Tape(n);ref=[i+1 for i in order]
    for line in rr[1:1+L]:
        a,b,u,v=map(int,line.split());ref.append(T.add(T.times(ref[a],u),T.times(ref[b],v)))
    results=[]
    for line in rr[1+L:]:
        data=list(map(int,line.split()));assert len(data)==1+2*data[0]
        results.append(T.summed(T.times(ref[a],b) for a,b in zip(data[1::2],data[2::2])))
    t=T.prune([0 if j is None else T.times(results[j],c) for j,c in out])
    validate(t,rows)
    return t

def best_linear(rows,n,search=None):
    if search is None:search=[(1,1,1),(2,1,1),(2,2,1),(2,4,1),(2,2,2),(2,4,2)]
    best=None; bestinfo=None
    for rev in (False,True):
        maps,ins=(transpose_rows(rows,n),len(rows)) if rev else (rows,n)
        for mode,weight,norm in search:
            t=cse(maps,ins,mode,weight,normalize=norm)
            if rev:t=reverse(t);validate(t,rows)
            if best is None or len(t['gates'])<len(best['gates']):
                best=t;bestinfo=dict(transpose=rev,mode=mode,weight=weight,normalize=norm)
    return best,bestinfo
