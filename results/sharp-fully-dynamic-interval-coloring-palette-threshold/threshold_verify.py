"""Actual mutable AVL event and proper-family support trees; exact tests."""
import collections,itertools,json,math,random
C=collections.Counter();R=random.Random(904722)
def ck(x,key):
    assert x,key
    C[key]+=1
def height(n):return n.h if n else 0
def count(n):return n.sz if n else 0
def combine(a,b):
    return (a[0]+b[0],max(a[1],a[0]+b[1]))
class Node:
    def __init__(self,key,val,data=None):
        self.key=key;self.val=val;self.data=data
        self.l=self.r=None;self.h=1;self.sz=1
        self.mn=self.mx=key;self.lazy=0
        self.minimum=val;self.sum=val;self.pref=max(0,val)
def summary(n):
    return (n.sum,n.pref) if n else (0,0)
def apply(n,d):
    if n: n.val+=d;n.minimum+=d;n.lazy+=d
def push(n):
    if n and n.lazy:
        apply(n.l,n.lazy);apply(n.r,n.lazy);n.lazy=0
def pull(n,event):
    n.h=1+max(height(n.l),height(n.r));n.sz=1+count(n.l)+count(n.r)
    n.mn=n.l.mn if n.l else n.key;n.mx=n.r.mx if n.r else n.key
    if event:
        n.sum,n.pref=combine(combine(summary(n.l),(n.val,max(0,n.val))),summary(n.r))
    else:
        assert n.lazy==0
        n.minimum=min([n.val]+([n.l.minimum] if n.l else [])+([n.r.minimum] if n.r else []))
    return n
def rotL(n,e):
    push(n);b=n.r;push(b)
    n.r=b.l;b.l=pull(n,e);return pull(b,e)
def rotR(n,e):
    push(n);b=n.l;push(b)
    n.l=b.r;b.r=pull(n,e);return pull(b,e)
def balance(n,e):
    if not n:return n
    push(n);pull(n,e)
    if height(n.l)>height(n.r)+1:
        if height(n.l.r)>height(n.l.l):n.l=rotL(n.l,e)
        return rotR(n,e)
    if height(n.r)>height(n.l)+1:
        if height(n.r.l)>height(n.r.r):n.r=rotR(n.r,e)
        return rotL(n,e)
    return n
def put(n,key,val,data,e):
    if n is None:return Node(key,val,data)
    push(n)
    if key<n.key:n.l=put(n.l,key,val,data,e)
    elif key>n.key:n.r=put(n.r,key,val,data,e)
    else:n.val=val;n.data=data
    return balance(n,e)
def popmin(n,e):
    push(n)
    if n.l is None:return n,n.r
    a,n.l=popmin(n.l,e);return a,balance(n,e)
def erase(n,key,e):
    assert n;push(n)
    if key<n.key:n.l=erase(n.l,key,e)
    elif key>n.key:n.r=erase(n.r,key,e)
    else:
        if not n.l:return n.r
        if not n.r:return n.l
        a,tail=popmin(n.r,e)
        a.l=n.l;a.r=tail;return balance(a,e)
    return balance(n,e)
def find(n,key):
    while n:
        push(n)
        if key==n.key:return n
        n=n.l if key<n.key else n.r
    return None
def bound(n,key,field,first,strict):
    ans=None
    while n:
        x=n.key if field==0 else n.data[1]
        ok=(x>key if strict else x>=key) if first else (x<key if strict else x<=key)
        if ok:ans=n;n=n.l if first else n.r
        else:n=n.r if first else n.l
    return ans
def range_nodes(n,a,b,res):
    if not n or n.mx<a or b<n.mn:return
    push(n)
    range_nodes(n.l,a,b,res)
    if a<=n.key<=b:res.append((n.key,n.val,n.data))
    range_nodes(n.r,a,b,res)
def all_nodes(n):
    res=[]
    if n:range_nodes(n,n.mn,n.mx,res)
    return res
def add_range(n,a,b,d):
    if not n or n.mx<a or b<n.mn:return n
    if a<=n.mn and n.mx<=b:
        apply(n,d);C["actual_lazy_subtrees"]+=1;C["lazy_covered_records"]+=n.sz
        return n
    push(n)
    n.l=add_range(n.l,a,b,d);n.r=add_range(n.r,a,b,d)
    if a<=n.key<=b:n.val+=d
    return pull(n,False)
def prefix(n,x):
    s=0
    while n:
        if n.key<=x:
            s+=summary(n.l)[0]+n.val;n=n.r
        else:n=n.l
    return s
def events_open(n,a,b):
    if not n or n.mx<=a or n.mn>=b:return (0,0)
    if a<n.mn and n.mx<b:return summary(n)
    s=events_open(n.l,a,b)
    if a<n.key<b:s=combine(s,(n.val,max(0,n.val)))
    return combine(s,events_open(n.r,a,b))
def min_record(n):
    if not n:return None
    target=n.minimum
    while n:
        push(n)
        if n.l and n.l.minimum==target:n=n.l
        elif n.val==target:return n
        else:n=n.r
    assert False
def check_avl(n,e,lo=None,hi=None):
    if not n:return (0,0,0,0,10**9)
    push(n)
    ck((lo is None or lo<n.key) and (hi is None or n.key<hi),"avl_key_order")
    hl,sl,vl,ml,zl=check_avl(n.l,e,lo,n.key)
    hr,sr,vr,mr,zr=check_avl(n.r,e,n.key,hi)
    ck(n.h==1+max(hl,hr) and abs(hl-hr)<=1,"avl_height_balance")
    ck(n.sz==1+sl+sr,"avl_size")
    ck(n.mn==(n.l.mn if n.l else n.key) and n.mx==(n.r.mx if n.r else n.key),"avl_key_extreme")
    if e:
        v,m=combine(combine((vl,ml),(n.val,max(0,n.val))),(vr,mr))
        ck((n.sum,n.pref)==(v,m),"event_sum_maxprefix")
        return n.h,n.sz,v,m,0
    z=min(zl,zr,n.val);ck(n.minimum==z,"support_lazy_min")
    return n.h,n.sz,0,0,z
class Dyn:
    def __init__(self,k):
        self.k=k;self.E=[None]*(k+1);self.P=[None]*(k+1);self.live={}
        self.next=0;self.insertions=0;self.debits=0;self.moves=collections.Counter()
    def maxD(self,r,a,b):
        if not r:return 0
        n=self.E[r];return prefix(n,a)+events_open(n,a,b)[1]
    def delta(self,r,x,d):
        n=find(self.E[r],x);v=(n.val if n else 0)+d
        if v:self.E[r]=put(self.E[r],x,v,None,True)
        elif n:self.E[r]=erase(self.E[r],x,True)
    def report(self,lev,low_end,high_start,strictstart=True):
        n=self.P[lev]
        x=bound(n,low_end,1,True,True)
        y=bound(n,high_start,0,False,strictstart)
        out=[]
        if x and y and x.key<=y.key:range_nodes(n,x.key,y.key,out)
        return out
    def update_prefix(self,r,a,b,d):
        self.delta(r,a,d);self.delta(r,b,-d);C["prefix_range_updates"]+=1
        j=r+1
        if j>self.k:return
        n=self.P[j]
        # fully contained = starts >=a and ends <=b
        x=bound(n,a,0,True,False);y=bound(n,b,1,False,False)
        if x and y and x.key<=y.key:self.P[j]=add_range(n,x.key,y.key,d)
        # partial left/right strict crossers. End/start order both monotone.
        partial={}
        for t in (a,b):
            for key,_,data in self.report(j,t,t):
                if data[0]<t<data[1]:partial[key]=data
        ck(len(partial)<=4,"at_most_four_partial_intervals")
        for key,(l,h,i) in partial.items():
            ck(not(a<=l and h<=b) and max(a,l)<min(b,h),"literal_partial_class")
            self.P[j]=put(self.P[j],key,self.maxD(r,l,h),(l,h,i),False)
            C["partial_support_recomputations"]+=1
    def color(self,j,a,b):
        neigh=self.report(j,a,b)
        ck(len(neigh)<=2,"actual_target_neighbors")
        used={self.live[i][3] for _,_,(_,_,i) in neigh}
        # single level1, 3 colors per upper level.
        opts=[1] if j==1 else list(range(3*j-4,3*j-1))
        z=next(c for c in opts if c not in used)
        return z
    def insert(self,a,b):
        self.next+=1;i=self.next;self.insertions+=1
        l=1+max(r for r in range(self.k) if self.maxD(r,a,b)==r)
        z=self.color(l,a,b)
        for r in range(l,self.k+1):self.update_prefix(r,a,b,1)
        self.live[i]=(a,b,l,z)
        self.P[l]=put(self.P[l],a,self.maxD(l-1,a,b),(a,b,i),False)
        self.audit(True)
        return i
    def delete(self,i):
        before={x:v[3] for x,v in self.live.items()}
        a,b,j,z=self.live.pop(i);self.P[j]=erase(self.P[j],a,False)
        for r in range(j,self.k+1):self.update_prefix(r,a,b,-1)
        changed=set();self.audit(False)
        while True:
            bad=[j for j in range(1,self.k+1) if self.P[j] and self.P[j].minimum<j-1]
            if not bad:break
            j=min(bad);v=min_record(self.P[j]);a,b,i=v.data
            l=1+max(r for r in range(j-1) if self.maxD(r,a,b)==r)
            ck(l<j,"strict_demotion")
            old=self.live[i];self.P[j]=erase(self.P[j],a,False)
            c=self.color(l,a,b)
            for r in range(l,j):self.update_prefix(r,a,b,1)
            self.P[l]=put(self.P[l],a,self.maxD(l-1,a,b),(a,b,i),False)
            self.live[i]=(a,b,l,c);self.moves[i]+=1;self.debits+=1;changed.add(i)
            ck(self.moves[i]<self.k,"lifetime_move_cap")
            ck(old[3]!=c,"actual_displayed_recolor")
            self.audit(False)
        ck(sum(self.live[x][3]!=before[x] for x in self.live)<=len(changed),"literal_actual_recourse")
        ck(self.debits<=(self.k-1)*self.insertions,"amortized_move_ledger")
        self.audit(True)
    def audit(self,stable):
        # Exhaustive independent checks (not part of update runtime).
        data=list(self.live.items())
        coords=sorted({x for _,v in data for x in v[:2]})
        for r in range(1,self.k+1):
            check_avl(self.E[r],True);check_avl(self.P[r],False)
            for x in coords:
                d=sum(a<=x<b and j<=r for _,(a,b,j,c) in data)
                ck(prefix(self.E[r],x)==d and d<=r,"literal_prefix_depth")
            expected=sorted((a,b,i,c) for i,(a,b,j,c) in data if j==r)
            have=all_nodes(self.P[r])
            ck(len(expected)==len(have),"literal_level_size")
            for x,y in zip(expected,have):
                a,b,i,c=x;key,S,e=y
                ck((key,e)==(a,(a,b,i)),"literal_support_records")
                support=max(sum(l<=p<h and j<r for _,(l,h,j,__) in data) for p in coords if a<=p<b)
                ck(S==support==self.maxD(r-1,a,b),"literal_support_value")
                ck(S<=r-1 and (not stable or S==r-1),"prefix_support_invariant")
            for x,y in zip(expected,expected[1:]):
                ck(x[0]<y[0] and x[1]<y[1],"strict_proper_level_order")
            for a,b,i,c in expected:
                deg=sum(max(a,l)<min(b,h) for l,h,j,z in expected if i!=j)
                ck(deg<=2,"actual_level_degree")
        for i,(a,b,j,c) in data:
            # color palette IDs: level 1 uses 1, level 2 uses 2,3,4, etc.
            for x,(l,h,z,w) in data:
                if x>i and max(a,l)<min(b,h):ck(c!=w,"literal_proper_display")
        if stable and data:
            chi=max(sum(a<=p<b for _,(a,b,j,c) in data) for p in coords)
            ck(max(v[3] for _,v in data)<=3*chi-2,"instantaneous_palette_cap")
def legal(live,a,b,k):
    return max(sum(v[0]<=x<v[1] for v in live.values())+(a<=x<b) for x in {a,b}|{t for v in live.values() for t in v[:2]})<=k
def random_tapes():
    for _ in range(90):
        k=R.randint(2,7);D=Dyn(k)
        for t in range(75):
            if D.live and (len(D.live)>25 or R.random()<0.42):
                D.delete(R.choice(list(D.live)))
            else:
                for att in range(40):
                    a=R.randrange(31);b=a+R.randint(1,31-a)
                    if legal(D.live,a,b,k):D.insert(a,b);break
        ck(D.debits<=(k-1)*D.insertions,"full_tape_move_budget")
def high_degree():
    # Long level-1 blocker followed by many short level-2 intervals:
    # deleting it makes every child unsupported in one lazy range update.
    for k in (2,3,4,6):
        D=Dyn(k);main=D.insert(0,2000)
        if k>=3:other=[D.insert(0,2000) for _ in range(k-2)]
        else:other=[]
        children=[D.insert(4*i+1,4*i+2) for i in range(80)]
        D.delete(main)
        ck(D.debits>=len(children),"mass_demotion_sequence")
        for i in reversed(other):D.delete(i)
        ck(all(D.live[i][2]==1 for i in children),"all_short_children_level_one")
        for i in children[::3]:D.delete(i)
random_tapes();high_degree()
print(json.dumps({"checks_and_literal_counters":sum(C.values()),"counters":dict(sorted(C.items()))},sort_keys=True,indent=2))

