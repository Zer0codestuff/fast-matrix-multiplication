#!/usr/bin/env python3
"""Exact replica/support replay of D765 §§1–3 for D(a,b): a=b or a+b=1."""
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json

groups={}
V={'X':{},'Y':{}}
owner={}
E={}
def vertex(side,key,group,*labels):
    assert key not in owner
    owner[key]=group
    V[side][key]=set(labels)
    return key
def addv(side,key,label):
    assert label not in V[side][key]
    V[side][key].add(label)
def eq(r,c,group,*terms):
    assert (r,c) not in E
    assert all(x is None or x in V['X'][r] for _,x,y in terms)
    assert all(y is None or y in V['Y'][c] for _,x,y in terms)
    E[r,c]=(group,list(terms))
def value(A,r,c,terms):
    return sum(k*(A[r][x] if x is not None else 1)*(A[c][y] if y is not None else 1) for k,x,y in terms)

for p in range(3):
    sc=vertex('Y',('sel',p),p,'lam')
    for i in range(3):
        m=vertex('X',('M',p,i),p,'x','a')
        eq(m,sc,p,(1,'a','lam'),(-i-1,'a',None))
        for j in range(5):
            rd=vertex('Y',('read',p,i,j),p,'v','u')
            eq(m,rd,p,(1,'x',None),(-1,None,'v'),(-1,'a','u'))

def circuit(group,U,W,own):
    z=[]
    for p,i,j in (U,W):
        k=vertex('Y',('relay',group,p,i,j),p,'g','q')
        eq(('M',p,i),k,p,(1,None,'g'),(-1,'a','q'))
        z.append(k)
    a=vertex('X',('a',group),own,'v'); b=vertex('X',('b',group),own,'v')
    f=vertex('X',('f',group),own,'left','right')
    t=vertex('Y',('t',group),own,'left','right')
    A=('read',)+U;B=('read',)+W
    R={
      (a,A):[(1,'v',None),(-1,None,'v')],(b,B):[(1,'v',None),(-1,None,'v')],
      (a,t):[(1,'v',None),(-1,None,'left')],(b,t):[(1,'v',None),(-1,None,'right')],
      (f,A):[(1,'left',None),(-1,None,'v')],(f,B):[(1,'right',None),(-1,None,'v')],
      (f,t):[(1,'left','left'),(1,'left','right'),(-1,'right','left'),(-1,'right','right'),(-1,'left',None),(1,'right',None)]}
    for l,k in enumerate(z):
        for r in (a,b,f):
            x,w=('a',l),('rr',l)
            addv('X',r,x);addv('X',r,w)
            eq(r,k,own,(1,x,None),(-1,w,'g'))
    for (r,c),terms in R.items():
        mods=[]
        for l in range(2):
            field=('z',r,l)
            addv('Y',c,field)
            mods.append((-1,('a',l),field))
        eq(r,c,own,*(terms+mods))
    groups[group]={'sockets':(U,W),'relays':z,'rows':(a,b,f),'privateY':t,'ungated':R,'own':own}
for p in range(3):
    for i,j in combinations(range(3),2):
        c=('in',p,i,j);circuit(c,(p,i,0),(p,j,0),p)
for p,q in combinations(range(3),2):
    for i in range(3):
        for j in range(5):
            c=('cross',p,q,i,j);circuit(c,(p,i,j),(q,i,j),c)

def empty():return {n:{k:Q(0) for k in labels} for W in V.values() for n,labels in W.items()}

def dock(states):
    A=empty()
    for (p,i),v in states.items():
        A['M',p,i]['x']=v
        for j in range(5):A['read',p,i,j]['v']=v
    for G in groups.values():
        u,w=(states[s[:2]] for s in G['sockets'])
        a,b,f=G['rows']; c=G['privateY']
        A[a]['v']=u; A[b]['v']=w
        A[f].update(left=u,right=w); A[c].update(left=u,right=w)
    return A

def walk(old,next,p,i):
    A=deepcopy(old); M=('M',p,i); sel=('sel',p)
    incident=[(G,G['sockets'].index(found)) for G in groups.values() if (found:=next0((t for t in G['sockets'] if t[:2]==(p,i)),None)) is not None]
    # The physical stage order, including selector refresh.
    out=[deepcopy(A)]
    def snap():out.append(deepcopy(A))
    A[sel]['lam']=i+1;snap()
    A[M]['a']=1;snap()
    for G,l in incident:A[G['relays'][l]].update(g=1,q=1)
    snap()
    for G,l in incident:
        for r in G['rows']:A[r]['a',l]=A[r]['rr',l]=1
    snap()
    for j in range(5):
        rt=('read',p,i,j);A[rt]['v']=next[rt]['v']; A[rt]['u']=A[M]['x']-A[rt]['v']
    for G,l in incident:
        c=G['privateY'];A[c].update(left=next[c]['left'],right=next[c]['right'])
        for (r,c),terms in G['ungated'].items():A[c]['z',r,l]=value(A,r,c,terms)
    snap()
    for G,l in incident:
        for r in G['rows']:A[r]=deepcopy(next[r])
    snap()
    for G,l in incident:
        A[G['relays'][l]].update(g=0,q=0)
        for r,c in G['ungated']:A[c]['z',r,l]=0
    snap()
    A[M]=deepcopy(next[M]);snap()
    for j in range(5):A['read',p,i,j]['u']=0
    A[sel]['lam']=0;snap()
    assert A==next
    return out
next0=next

# Actual compiler: use sparse position-by-position multiplication, and no
# abstraction of rank support through the intended gate dependency graph.
XS,YS={r:{} for r in V['X']},{c:{} for c in V['Y']}
home={};d=0
for side,S in (('X',XS),('Y',YS)):
    for n,fields in V[side].items():
        for label in sorted(fields,key=str):
            home[n,label]=d; S[n][d]=(n,label,1); d+=1
for i,((r,c),(g,terms)) in enumerate(E.items()):
    for j,(k,x,y) in enumerate(terms):
        if x is None:
            XS[r][d]=Q(k)
        else:
            XS[r][d]=(r,x,1)
            h=('hx',i,j);owner[h]=g;YS[h]={d:Q(1),home[r,x]:Q(-1)}
        if y is None:
            YS[c][d]=Q(k if x is not None else 1)
        else:
            sc=k if x is not None else 1
            YS[c][d]=(c,y,sc)
            h=('hy',i,j);owner[h]=g;XS[h]={d:Q(1),home[c,y]:Q(-sc)}
        d+=1
def index(S):
    T=defaultdict(list)
    for n,row in S.items():
        for h,v in row.items():T[h].append((n,v))
    return T
XI,YI=index(XS),index(YS)
def cval(v,A):
    if not isinstance(v,tuple):return v
    return A[v[0]][v[1]]*v[2]
def mult(A):
    out=defaultdict(Q)
    for h in XI.keys()&YI.keys():
        xx=[(r,k) for r,v in XI[h] if (k:=cval(v,A))]
        yy=[(c,k) for c,v in YI[h] if (k:=cval(v,A))]
        for r,x in xx:
            for c,y in yy:out[r,c]+=x*y
    return {k:x for k,x in out.items() if x}
ZERO={(p,i):Q(0) for p in range(3) for i in range(3)}
wanted=mult(dock(ZERO))
def res(A):
    z=mult(A)
    return {k:v for k in z.keys()|wanted.keys() if (v:=z.get(k,0)-wanted.get(k,0))}
def rank(Z):
    rows=defaultdict(dict)
    for (r,c),v in Z.items():rows[r][c]=Q(v)
    piv={}
    for u in rows.values():
        while u:
            k=min(u,key=str)
            if k not in piv:
                piv[k]={i:a/u[k] for i,a in u.items()};break
            x=u[k]
            for i,a in piv[k].items():
                u[i]=u.get(i,0)-x*a
                if u[i]==0:del u[i]
    return len(piv)

# Static potential supports (including fixed nonzero terms) excluded when their
# constant is explicitly set by the compiler's target. Keep a cell whenever at
# least one product contribution depends on a star.
possible={(r,c) for h in XI.keys()&YI.keys() for r,x in XI[h] for c,y in YI[h] if isinstance(x,tuple) or isinstance(y,tuple)}
bad_internal=[(r,c) for r,c in possible if isinstance(owner[r],int) and isinstance(owner[c],int) and owner[r]!=owner[c]]
assert not bad_internal,bad_internal
crosssets={}
for g,G in groups.items():
    if g[0]!='cross':continue
    outer={c for r,c in possible if owner[r]==g}
    allow={c for c in YS if owner[c]==g} | set(G['relays']) | {('read',)+s for s in G['sockets']}
    assert outer<=allow,(g,outer-allow)
    fam=g[1:4]
    prior=crosssets.setdefault(fam,set())
    assert not (prior&outer), (g,prior&outer)
    prior.update(outer)

checks=edges=0
for x,y in [(Q(0),Q(1)),(Q(17,32),Q(15,32))]:
    states={k:x for k in ZERO};a=dock(states)
    for p,i in ZERO:
        states[p,i]=y
        b=dock(states);old=None
        for A in walk(a,b,p,i):
            assert not res(A),(p,i,res(A))
            assert all(value(A,r,c,ts)==0 for (r,c),(_,ts) in E.items())
            if old is not None:
                assert all(old[r]==A[r] for r in XS if r in old) or all(old[c]==A[c] for c in YS if c in old)
                edges+=1
            old=A;checks+=1
        a=b

fake={k:(Q(2) if k[0]==1 else Q(0)) for k in ZERO}
Z=res(dock(fake))
assert not any(owner[r]==owner[c] and isinstance(owner[r],int) for r,c in Z)
fam=(0,1,0);only={(r,c):v for (r,c),v in Z.items() if isinstance(owner[r],tuple) and owner[r][1:4]==fam}
assert rank(only)==5
perturb=dock(ZERO)
for p in (0,1):
    perturb['M',p,0]['a']=1
Z=res(perturb)
assert rank(Z)==2
a,b=dock(ZERO),dock({k:Q(1) for k in ZERO})
block={(home[('read',0,0,i),'v'],j):cval(YS['read',0,0,j].get(home[('read',0,0,i),'v'],0),b)-cval(YS['read',0,0,j].get(home[('read',0,0,i),'v'],0),a) for i in range(5) for j in range(5)}
assert rank({k:v for k,v in block.items() if v})==5
out={'circuits':len(groups),'cross_families_independent_5_supports':len(crosssets),'bipartite_equations':len(E),
     'latent':d,'outer_matrix_dimensions':[len(XS),len(YS)],'actual_positive_stage_witnesses':checks,'shared_side_edges':edges,
     'false_exact_cross_labels_restricted_rank':rank(only),'two_dirty_copies_rank':rank(Z),'frozen_reader_diagonal_rank':5,
     'scope':'Exact XY and support replay on illustrative relation, not the general source theorem.'}
Path('audit-D765-replicated-chart.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
