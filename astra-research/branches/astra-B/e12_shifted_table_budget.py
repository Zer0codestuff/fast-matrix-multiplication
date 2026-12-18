"""Absorb all degree-2/3 E12 updates into shifted LITA tables over Q(m)."""
from collections import defaultdict,deque,Counter
from pathlib import Path
import sys,json,time
E=Path('../astra-E').resolve();sys.path.insert(0,str(E))
import five_cut_symbolic as z
from sympy import sympify
from e12_parametric_cost import budget,crossover

K=z.K;t=z.t;m=z.m

def as_key(x):return x[0],tuple(x[1]),x[2]
def R(q):return K.from_expr(sympify(q))
def magnitude(q):return min(str(q),str(-q))
def norm(q):return str(q)

def lagrange(kind,V,b,side):
 i,j,k=V;a,c=(2,1) if b==0 else (1,2)
 if kind=='triangle_cube':return [(b,i,j,1),(b,j,k,1),(b,k,i,1)]
 if side==0:return [(a,j,k,1),(c,k,i,1),(b,i,j,-1)]
 if side==1:return [(a,i,j,1),(c,j,k,1),(b,k,i,-1)]
 assert side==2;return [(a,k,i,1),(c,i,j,1),(b,j,k,-1)]

def gauge(kind,V,b,side):
 if side!=0:return K.one
 if kind in ('triangle','triangle_cube'):return (1 if b==0 else -1)*(-t if -1 in V else K.one)
 if kind=='edge':return K.one
 if kind=='boundary':
    if b>=24:return t*(t+1)*(1 if b==24 else -1)
    return (-t,-t,-t,-t,-t,t,2*t,2*t)[b//3]
 if kind=='center':
    if b<6:return -t
    s=(-1,-1,1,1)[b-6];u=(-1,1,-1,1)[b-6]
    return -s*u*t**3/8
 raise ValueError(kind)

def cover(edges):
 # A minimum vertex cover of the finite bipartite graph of eligible shift tables.
 L=sorted(edges);P={};Q={}
 def dfs(a,seen):
    for b in sorted(edges[a]):
        if b in seen:continue
        seen.add(b)
        if b not in Q or dfs(Q[b],seen):P[a]=b;Q[b]=a;return True
    return False
 for a in L:dfs(a,set())
 A=set(a for a in L if a not in P);B=set();todo=deque(A)
 while todo:
    a=todo.popleft()
    for b in edges[a]:
        if P.get(a)==b or b in B:continue
        B.add(b)
        if b in Q and Q[b] not in A:A.add(Q[b]);todo.append(Q[b])
 out=(set(L)-A)|B
 assert len(out)==len(P)==len(Q) and all(a in out or b in out for a,row in edges.items() for b in row)
 return out

def run():
 data=json.loads((E/'five-cut-symbolic-relations.json').read_text());coef={x['factor']:{as_key(v):R(s) for v,s in x['relation']} for x in data if 'relation' in x};assert set(coef)=={0,2}
 tags=[z.decode(q) for q in z.alltype()];shifts={};all_lens={};hist={};cc={};proof=[];count=0
 for side,Q in sorted(coef.items()):
    degrees=Counter();edges=defaultdict(set);used0=set();V={}
    for (kind,V0,b),q in Q.items():
       d=len(z.vs(*V0));degrees[d]+=1
       if d<=1:
          c=q/gauge(kind,V0,b,side)
          if c and c not in (K.one,-K.one):used0.add(magnitude(c))
    for kind,V0,b in tags:
       if kind not in ('triangle','triangle_cube') or len(z.vs(*V0))!=2:continue
       assert len(V0)==3;src=lagrange(kind,V0,b,side);delta=-Q.get((kind,V0,b),K.zero)/gauge(kind,V0,b,side)
       take=[(y,e) for y,u,v,e in src if u>=6 and v>=6];assert len(take)==1
       y,e=take[0];bulk=K.one/3*(1 if y in (0,3) else -1)*e if side==0 else K.zero
       need=delta-bulk
       if not need:continue
       cand=[]
       for y,u,v,e in src:
          if (u>=6)==(v>=6):continue
          orient=1 if u>=6 else 0;f=v if orient else u;d0=need/e
          key=(orient,f,y,norm(d0));cand.append(key);V[key]=d0
       cand.sort();assert len(cand)==2 and cand[0][0]==0 and cand[1][0]==1
       edges[cand[0]].add(cand[1]);count+=1
    table=cover(edges)
    for x in table:
       q=V[x]
       if q not in (K.one,-K.one):used0.add(magnitude(q))
    # Pivot multiples in the global ordinary-edge g variants and in the phase-0
    # column constants / H restoration. No changed gauge on ordinary edges.
    if side==0:
        v0=[K.one/3,K.one*7/6,(m-1)/3]
        expected={2:R('-3'),4:K.one,7:R('-3'),11:K.one}
        expect_cub={('triangle',0):K.one,('triangle',3):-K.one,('triangle_cube',0):-K.one,('triangle_cube',3):K.one}
        assert {(kind,b):s for (kind,l,b),s in Q.items() if len(z.vs(*l))==3}==expect_cub
    else:
        v0=[K.one/2];expected={0:K.one,8:K.one};assert not any(k==3 and v for k,v in degrees.items())
    assert {b:q for (kind,l,b),q in Q.items() if kind=='edge' and len(z.vs(*l))==2}==expected
    for s in v0:
        if s not in (K.one,-K.one):used0.add(magnitude(s))
    shifts[side]=sorted(table);cc[side]=len(used0);all_lens[side]=len(table);hist[side]=dict(degrees)
    proof.append(dict(side=side,need_edge_count=sum(map(len,edges.values())),eligible_pair_list=[(i,j) for i in sorted(edges) for j in sorted(edges[i])],cover=sorted(table),
                      magnitude_signatures=sorted(used0),degrees=dict(degrees)))
 k=sum(all_lens.values());S=sum(cc.values());examples=[]
 assert hist[0]=={0:148,1:138,2:36,3:4} and hist[2]=={0:227,1:104,2:10}
 # |G|=shared table count; all five fills exploit exact sparse Q(m) support.
 def B(d):
    q=budget(d);m=d-6
    old=q['linear_upper_bound']-5*q['fill_cost_each']+(37*m+550)
    new=old-q['relation_updates']-q['relation_scales']+(k+248)*m+380+S
    assert new==7*q['rank']+106*d*d+(682+k)*d+S-6*k-485
    return new
 for d in (13,25,40,67,100):examples.append(dict(d=d,rank=budget(d)['rank'],linear=B(d)))
 def gap(d,b):
    n=2*d;p=n;mi=n-5;return (mi*n*p-budget(d)['rank'])*(2*b-1)-(B(d)-mi*p*(n-1))
 cross={}
 for b in (2,3,4,5):
    d=next(i for i in range(13,1000) if gap(i,b)>0);v=[gap(d+i,b) for i in range(4)];q=[v[i+1]-v[i] for i in range(3)];w=[q[i+1]-q[i] for i in range(2)];assert q[0]>0 and w[0]>0 and w[1]>w[0];
    cross[b]=dict(d_min=d,positive_margin=v[0],previous=None if d==13 else gap(d-1,b))
 out=dict(dimension_pair_orbits_examined=count,shifted_table_count_by_phase=all_lens,scale_cache_count_by_phase=cc,
       total_table_count=k,total_cached_scales=S,proof=proof,examples=examples,crossover=cross,polynomial_coefficients_after_7r=[106,682+k,S-6*k-485])
 Path('E12-SHIFTED-TABLE-BUDGET.json').write_text(json.dumps(out,indent=2)+'\n');print({q:x for q,x in out.items() if q!='proof'},flush=True)
if __name__=='__main__':run()
