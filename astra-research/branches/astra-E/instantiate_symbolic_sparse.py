"""Stream E12+partial symbolic schemes, specializing one term orbit at a time."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
import gzip,json,sys
from math import gcd,lcm,prod
from pathlib import Path
from time import perf_counter
from sympy import sympify
import five_cut_symbolic as z
from five_cut_symbolic import K,decode,co,init,row_options,vs,eval_at
from five_cut_symbolic_relations import State,as_tuple
from five_cut_transport import labels,symbolic,get_seed,cut_recipe
from orbit_dependency_transport import active_order
from six_cut_partial_symbolic import PartialCut,ix
from partial_chain_symbolic import terminal_coords
HERE=z.HERE


def rational(q):return F(int(q.numerator),int(q.denominator))


class ConcreteState(State):
    def __init__(self,stage):super().__init__();self.stage=stage
    def c(self,j,T,U,V):
        Q=co(self.stage,j,T,U,V)
        for k,P,C in self.mods:
            if k!=j:continue
            H=C.get(T)
            if H:Q=Q-H*self.c_earlier(k,P,U,V,P)
        return Q
    def c_earlier(self,j,T,U,V,pivot):
        Q=co(self.stage,j,T,U,V)
        for k,P,C in self.mods:
            if P==pivot:break
            if k==j and T in C:Q=Q-C[T]*self.c_earlier(j,P,U,V,P)
        return Q


def boundary(k):return ('boundary',(2,),k)


def expressions(c,vanishes):
    src=[({14:-1,16:-1},{16:1,14:-2},{14:1}),({15:1},{15:1,23:-1},{15:1}),
         ({15:1,23:1},{23:1,0:1},{15:1})]
    if not vanishes:src.append(({15:1,23:1,0:1},{0:1},{0:1}))
    def factory(t):
        return lambda j,unused,u,v:sum((c(j,boundary(k),u,v)*r for k,r in t[j].items()),F(0))
    return list(map(factory,src))


def marked_key(T,anchor):
    z,U,r=T
    def repr(V):
        d={}
        return tuple('X' if i<0 else 'L' if i==5 else 'f'+str(i) if i<5 else 'f5' if i==anchor else 'v'+str(d.setdefault(i,len(d))) for i in V)
    W=min(repr(U[k:]+U[:k]) for k in range(3)) if z=='triangle_cube' else repr(U)
    return z,tuple(-1 if i=='X' else 5 if i=='L' else 6 if i=='f5' else int(i[1]) if i[0]=='f' else 7+int(i[1:]) for i in W),r


class NoOrdinaryCut(z.Cut):
    """At m=0 the E11 fill specializes to its fixed-fixed principal block."""
    def __init__(self,i,seed):
        self.h=i;self.g=i-1;self.coord,mode=z.DELETIONS[i-1];self.row=(mode=='row');self.y=0 if self.row else 2
        self.p=[decode(q) for q in sorted(seed) if 'v0' not in q[1]]
        self.fixed=list(product(range(2),z.fixed));assert len(self.p)==len(self.fixed)==12
        self.UI=z.inverse([[self.kappa(p,q) for q in self.fixed] for p in self.p])
    @lru_cache(None)
    def fill(self,u,v):return z.mv(self.UI,[co(self.g,self.y,p,u,v) for p in self.p])
    def transform(self,j,T,u,v):
        assert u[1]<6 and v[1]<6 and all(q<6 for q in T[1])
        w=co(self.g,j,T,u,v)
        if j==self.y:w-=z.dot([self.kappa(T,q) for q in self.fixed],self.fill(u,v))
        return w


def setup(d,variant):
    z.m=F(d-6);z.zero=F(0);z.one=F(1);z.t=z.m+4
    z.raw=lru_cache(360000)(z.raw.__wrapped__)
    if d==6:
        U,_=get_seed()
        for i,Q in enumerate(U,1):z.cuts.append(NoOrdinaryCut(i,Q));print('fixed-only cut',i,flush=True)
    else:init(5)
    d0=None;C=[];stage=5;h=set()
    if variant in ('a0','a2','a0-c17','a2-e12-c17','a2-final','a2-final2'):
        o=json.load(open(HERE/'six-cut-partial-scout-d9.json'));i=0 if variant.startswith('a0') else 4;C=[o['results'][i]];d0=o['d']
    elif variant in ('chain7','chain8'):
        o=json.load(open(HERE/f'partial-chain-d9-from0-stage{variant[-1]}.json'));C=o['prior']+[o['results'][0]];d0=o['d']
    elif variant not in ('e11','e12','e12-c17'):raise ValueError(variant)
    D=json.load(open(HERE/'five-cut-death-seed.json'))['stages'];h.update(decode(as_tuple(t)) for a in D for t,_,_ in a)
    extra=[set() for _ in range(3)]
    for q in C:
        stage+=1;G=PartialCut(q,d0,stage);z.cuts.append(G);extra[q['cut'][0]].add(ix(q['original'],d0))
        h.update(decode(as_tuple(t)) for t,_,_ in q['death_seed'])
    S=ConcreteState(stage)
    if 'e12' in variant or variant.startswith('a2-final'):
        data=json.load(open(HERE/'five-cut-symbolic-relations.json'))
        for item in data:
            if 'merge' in item:
                G,H=as_tuple(item['merge']);c=rational(eval_at(K.from_expr(sympify(item['coeff'])),d-6));h.add(G);S.mods.append((1,G,{H:c}))
            else:
                j=item['factor'];P=as_tuple(item['pivot']);q={as_tuple(k):rational(eval_at(K.from_expr(sympify(v)),d-6)) for k,v in item['relation']};S.mods.append((j,P,q))
                R=json.load(open(HERE/'five-cut-relations-m9.json'))['relations'][item['stage']]
                h.update(decode(as_tuple(t)) for t in R['drop_symbols'])
    marks=[]
    if variant.startswith('a2-final'):
        Q=json.load(open(HERE/'partial-a2-merge-certificate-e12.json'))
        for r in Q['steps']:
            assert r['valid'];L,R=as_tuple(r['src']),as_tuple(r['dst']);j=r['factor'];w=rational(eval_at(K.from_expr(sympify(r['ratio'])),d-6))
            S.mods.append((j,R,{L:-w}));h.add(R)
            if r['both_cancel']:h.add(L)
        q=json.load(open(HERE/'fixed-global-symbolic-relation-from-D.json'));P=as_tuple(q['pivot'])
        W={as_tuple(k):rational(eval_at(K.from_expr(sympify(v)),d-6)) for k,v in q['relation']};assert W[P]==1;S.mods.append((1,P,W));h.add(P)
        for r in json.load(open(HERE/'marked-symbolic-relations.json')):
            v=as_tuple(r['pivot']);assert v[:2]==('boundary',(6,))
            W={as_tuple(k):rational(eval_at(K.from_expr(sympify(q)),d-6)) for k,q in r['relation']};assert W[v]==1
            marks.append((v[2],W));h.add(v)
    def c(k,T,u,v):
        w=S.c(k,T,u,v)
        if marks and k==1:
            for a in vs(*T[1]):
                d0=marked_key(T,a)
                for slot,W in marks:
                    if d0 in W:w-=W[d0]*S.c(1,('boundary',(a,),slot),u,v)
        return w
    fresh=[]
    if variant.endswith('c17') or variant.startswith('a2-final'):
        vanished=variant in ('a2-e12-c17','a2-final','a2-final2');assert (boundary(0) in h)==vanished
        h.update(boundary(k) for k in (0,14,15,16,23));fresh=expressions(c,vanished)
    if variant=='a2-final2':
        q=json.load(open(HERE/'dense-global-pivot-symbolic-relation.json'));assert as_tuple(q['pivot'])==('C17',(),1)
        V={as_tuple(k):rational(eval_at(K.from_expr(sympify(v)),d-6)) for k,v in q['relation']};base_c=c;Z=list(fresh)
        def root(u,v):return Z[1](1,boundary(0),u,v)
        def c(k,T,u,v):
            b=base_c(k,T,u,v)
            if k==1 and T in V:b-=V[T]*root(u,v)
            return b
        def fresh_factory(i):
            return lambda k,T,u,v:Z[i](k,T,u,v)-(V.get(('C17',(),i),F(0))*root(u,v) if k==1 else 0)
        assert V[('C17',(),1)]==1;fresh=[fresh_factory(i) for i in (0,2)]
    return c,h,extra,fresh


def coordinates(d,S):
    def vtx(t):return 5 if t==d-1 else t if t<5 else t+1
    return [tuple((a,vtx(i)) for a,i in (divmod(x,d) for x in range(2*d))
                  if (a,vtx(i)) in row_options(k,5) and (a,vtx(i)) not in S[k] or 5<=i<d-1) for k in range(3)]


def form(c,tag,j,R,S):
    b=(j+1)%3;out=[];w=1;D={};fixed=set(vs(*tag[1]));p=max(fixed,default=5)+1
    for u,v in (terminal_coords(tag,j,S) if z.m else product(R[j],R[b])):
        q=c(j,tag,u,v)
        if not q:continue
        D[u,v]=q;w=lcm(w,q.denominator)
    for u in R[j]:
        a=(u[0],p) if u[1]>=6 and u[1] not in fixed else u
        for v in R[b]:
            vb=v[1]
            if vb>=6 and vb not in fixed:
                b0=(v[0],p+1 if a[1]==p and vb!=u[1] else p)
            else:b0=v
            q=D.get((a,b0))
            if q:out.append((u,v,int(q*w)))
    if not out:return F(0),[]
    k=gcd(*(a for _,_,a in out));return F(k,w),[(u,v,v0//k) for u,v,v0 in out]


def native(roles,alias,side,f):
    def v(a):return a if a[1]<6 else (a[0],alias[a[1]])
    b=(side+1)%3;out=[(roles[side][v(a)]*len(roles[b])+roles[b][v(c)],k) for a,c,k in f];out.sort()
    return [len(out),*(h for r in out for h in r)]


def run(d,variant):
    if d<6:raise ValueError('d must be at least 6.')
    t0=perf_counter();f,dead,delta,rawnew=setup(d,variant);R=coordinates(d,delta);shape=tuple(map(len,R));rI=[{q:i for i,q in enumerate(L)} for L in R]
    L=labels(d);tags=[symbolic(q,d) for q in L];G=Counter(tags);prep={};count=0
    for i,(tag,n) in enumerate(sorted(G.items()),1):
        T=decode(tag)
        if T in dead:continue
        A=[form(f,T,j,R,delta) for j in range(3)]
        w=prod(x for x,_ in A);prep[tag]=(w,tuple(v for _,v in A))
        if w:count+=n
        if i%100==0:print('prepared',i,len(G),'count',count,'secs',round(perf_counter()-t0,1),z.raw.cache_info(),flush=True)
    fresh=[]
    for ff in rawnew:
        A=[form(ff,boundary(0),j,R,delta) for j in range(3)];w=prod(x for x,_ in A);assert w
        fresh.append((w,tuple(v for _,v in A)));count+=1
    base='x'.join(map(str,shape))+f'_m{count}_Q_orbit_native_{variant}'
    with open(HERE/(base+'.txt.gz'),'wb') as file,gzip.GzipFile(filename='',mode='wb',fileobj=file,mtime=0,compresslevel=5) as out:
        out.write((' '.join(map(str,('FMMQ1',*shape,count)))+'\n').encode());n=0
        A=set(range(6,d))
        for orig,tag in zip(L,tags):
            if tag not in prep:continue
            w,forms=prep[tag]
            if not w:continue
            used=[k+1 for k in active_order(orig,d)];a={i:v for i,v in enumerate(used,6)}
            a.update(zip(range(6+len(used),d),sorted(A-set(used))))
            nums=[w.numerator,w.denominator]
            for k,frm in enumerate(forms):nums.extend(native(rI,a,k,frm))
            out.write((' '.join(map(str,nums))+'\n').encode('ascii'));n+=1
        alias={q:q for q in A}
        for w,forms in fresh:
            nums=[w.numerator,w.denominator]
            for k,frm in enumerate(forms):nums.extend(native(rI,alias,k,frm))
            out.write((' '.join(map(str,nums))+'\n').encode('ascii'));n+=1
        assert n==count
    (HERE/(base+'.json')).write_text(json.dumps(dict(d=d,variant=variant,shape=shape,rank=count,distinct_term_orbits=len(prep),seconds=round(perf_counter()-t0,3)),indent=2))
    print('wrote',base,flush=True)

if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else 'e12')
