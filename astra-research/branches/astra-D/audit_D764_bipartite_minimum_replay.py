#!/usr/bin/env python3
"""Independent exact sparse replay of the D764 compiler on D(x,y): x-y in {-1,0,1}."""
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as Q
import hashlib, json
from pathlib import Path

V = {'X': {}, 'Y': {}}
EQ = {}
def vertex(side, name, labels=()):
    assert name not in V['X'] and name not in V['Y']
    V[side][name] = set(labels)
    return name

def ref(side, name, label):
    V[side][name].add(label)
    return (name, label)

def eq(r,c,*terms):
    assert (r,c) not in EQ
    assert all(x is None or x in V['X'][r] for _,x,y in terms)
    assert all(y is None or y in V['Y'][c] for _,x,y in terms)
    EQ[r,c]=list(terms)

def tie(r,c,x,y):
    eq(r,c,(1,x,None),(-1,None,y))

mx=vertex('X','Mx',['x','alpha']); my=vertex('Y','My',['y','beta'])
vx=vertex('Y','VX',['v','u']); wy=vertex('X','WY',['w','t'])
eq(mx,my,(1,'alpha','beta'))
eq(mx,vx,(1,'x',None),(-1,None,'v'),(-1,'alpha','u'))
eq(wy,my,(1,None,'y'),(-1,'w',None),(-1,'t','beta'))
master_edges=set(EQ)

values=('v','w','d','minus','plus','pair')
for wire in values: vertex('X','wire_'+wire,['v'])
tie('wire_v',vx,'v','v')
bridge=vertex('Y','reader_y_bridge',['v'])
tie(wy,bridge,'w','v'); tie('wire_w',bridge,'v','v')
copies = {}
def input_x(r, slot, wire):
    ref('X',r,slot); copies[r,slot]=wire
    c=vertex('Y','tieY_'+r+'_'+slot,['v']); copies[c,'v']=wire
    tie(r,c,slot,'v'); tie('wire_'+wire,c,'v','v')
def input_y(c, slot, wire):
    ref('Y',c,slot); copies[c,slot]=wire
    r=vertex('X','tieX_'+c+'_'+slot,['v']); copies[r,'v']=wire
    bridge=vertex('Y','tieYZ_'+c+'_'+slot,['v']); copies[bridge,'v']=wire
    tie(r,c,'v',slot); tie(r,bridge,'v','v'); tie('wire_'+wire,bridge,'v','v')

def gate(name, xslots, yslots, terms):
    r=vertex('X','GX_'+name); c=vertex('Y','GY_'+name)
    for k,w in xslots.items(): input_x(r,k,w)
    for k,w in yslots.items(): input_y(c,k,w)
    eq(r,c,*terms)

gate('d',{'a':'v','b':'w','o':'d'},{},[(1,'a',None),(-1,'b',None),(-1,'o',None)])
gate('m',{'a':'d','o':'minus'},{},[(1,'a',None),(-1,'o',None),(-1,None,None)])
gate('p',{'a':'d','o':'plus'},{},[(1,'a',None),(-1,'o',None),(1,None,None)])
gate('pair',{'a':'minus','o':'pair'},{'b':'plus'},[(1,'a','b'),(-1,'o',None)])
gate('last',{'a':'pair'},{'b':'d'},[(1,'a','b')])
P={k:list(t) for k,t in EQ.items() if k not in master_edges}

gy=vertex('Y','G',['g','p']); hx=vertex('X','H',['h','q'])
eq(mx,gy,(1,None,'g'),(-1,'alpha','p'))
eq(hx,my,(1,'h',None),(-1,'q','beta'))
OR=[r for r in V['X'] if r not in (mx,hx)]
OC=[c for c in V['Y'] if c not in (my,gy)]
for r in OR:
    ref('X',r,'_a');ref('X',r,'_r')
    eq(r,gy,(1,'_a',None),(-1,'_r','g'))
for c in OC:
    ref('Y',c,'_b');ref('Y',c,'_s')
    eq(hx,c,(1,None,'_b'),(-1,'h','_s'))
for r,c in P:
    z=ref('Y',c,'in_'+r)[1]
    zp=ref('X',r,'in_'+c)[1]
    EQ[r,c]+=[(-1,'_a',z),(-1,zp,'_b')]

def dock(x,y):
    A={name:{k:Q(0) for k in keys} for side in V.values() for name,keys in side.items()}
    for n,k,a in ((mx,'x',x),(my,'y',y),(vx,'v',x),(wy,'w',y)): A[n][k]=Q(a)
    d=x-y
    w={'v':x,'w':y,'d':d,'minus':d-1,'plus':d+1,'pair':d*d-1}
    for wire,a in w.items(): A['wire_'+wire]['v']=Q(a)
    A['reader_y_bridge']['v']=Q(y)
    for (n,k),wire in copies.items():A[n][k]=Q(w[wire])
    return A

def errors(A,eqs=EQ):
    return {f'{r},{c}':z for (r,c),ts in eqs.items() if (z:=sum(k*(A[r][x] if x is not None else 1)*(A[c][y] if y is not None else 1) for k,x,y in ts))}

def walk(start,end,side):
    A=deepcopy(start); out=[deepcopy(A)]
    def snap(): out.append(deepcopy(A))
    if side=='X':
        A[mx]['alpha']=1; snap()
        A[gy].update(g=1,p=1); snap()
        for r in OR:A[r].update(_a=1,_r=1)
        snap()
        for c in OC:A[c]=deepcopy(end[c])
        A[vx]['u']=A[mx]['x']-A[vx]['v']
        for (r,c),ts in P.items():
            A[c]['in_'+r]=sum(k*(A[r][x] if x is not None else 1)*(A[c][y] if y is not None else 1) for k,x,y in ts)
        snap()
        for r in OR:A[r]=deepcopy(end[r])
        snap()
        A[gy].update(g=0,p=0)
        for r,c in P:A[c]['in_'+r]=0
        snap()
        A[mx]=deepcopy(end[mx]); snap()
        A[vx]['u']=0; snap()
    else:
        A[my]['beta']=1; snap()
        A[hx].update(h=1,q=1); snap()
        for c in OC:A[c].update(_b=1,_s=1)
        snap()
        for r in OR:A[r]=deepcopy(end[r])
        A[wy]['t']=A[my]['y']-A[wy]['w']
        for (r,c),ts in P.items():
            A[r]['in_'+c]=sum(k*(A[r][x] if x is not None else 1)*(A[c][y] if y is not None else 1) for k,x,y in ts)
        snap()
        for c in OC:A[c]=deepcopy(end[c])
        snap()
        A[hx].update(h=0,q=0)
        for r,c in P:A[r]['in_'+c]=0
        snap()
        A[my]=deepcopy(end[my]); snap()
        A[wy]['t']=0; snap()
    assert A==end
    return out

# Compile separate ordinary incidence to one pinned sparse X Y product, without
# using the proof's formulas to compute actual combined products.
XS,YS = {k:{} for k in V['X']},{k:{} for k in V['Y']}
homes={}; star_count=0; d=0
for side,S in (('X',XS),('Y',YS)):
    for n,labels in V[side].items():
        for k in sorted(labels):
            homes[n,k]=d; S[n][d]=(n,k)
            d+=1; star_count+=1
target={}
for i,((r,c),ts) in enumerate(EQ.items()):
    for j,(k,x,y) in enumerate(ts):
        XS[r][d]=Q(k) if x is None else (r,x)
        YS[c][d]=Q(k) if x is not None and y is None else (Q(1) if y is None else (c,y))
        # If both variables occur and k!=1, introduce Y scaled copy instead.
        if x is not None:
            YS[f'TIE_X_{i}_{j}']={d:Q(1), homes[r,x]:Q(-1)}
            star_count+=1
        if y is not None:
            # Tuple with a local coefficient still represents a physical star.
            scale=Q(k) if x is not None else Q(1)
            YS[c][d]=(c,y,scale)
            XS[f'TIE_Y_{i}_{j}']={d:Q(1),homes[c,y]:-scale}
            star_count+=1
        d+=1
def value(v,A):
    if not isinstance(v,tuple):return v
    return A[v[0]][v[1]]*(v[2] if len(v)==3 else 1)
def matrix(S,A):
    return {r:{k:v for k,t in ts.items() if (v:=value(t,A))} for r,ts in S.items()}
for r,a in XS.items():
    for c,b in YS.items():
        # Only helper/helper pairs have nonzero prescribed constants.
        if r not in V['X'] and c not in V['Y']:
            z=sum(a[h]*b.get(h,0) for h in a)
            if z:target[r,c]=z
R={n:i+d for i,n in enumerate(XS)}
C={n:i+d for i,n in enumerate(YS)}
stars=[(R[n],h,t) for n,row in XS.items() for h,t in row.items() if isinstance(t,tuple)]
stars.extend((h,C[n],t) for n,col in YS.items() for h,t in col.items() if isinstance(t,tuple))
star_sites={(a,b) for a,b,t in stars}
assert len(stars)==len(star_sites)==star_count

want={(i,i,0):Q(1) for i in range(d)}
for n,row in XS.items():
    for h,t in row.items():
        if not isinstance(t,tuple) and t:want[R[n],h,0]=t
for n,col in YS.items():
    for h,t in col.items():
        if not isinstance(t,tuple) and t:want[h,C[n],0]=t
for (r,c),t in target.items(): want[R[r],C[c],0]=t
for i,(a,b,_) in enumerate(stars,1):want[a,b,i]=Q(1)

def check(A):
    assert not errors(A), errors(A)
    X,Y=matrix(XS,A),matrix(YS,A)
    prod={(r,c):v for r,a in X.items() for c,b in Y.items() if (v:=sum(a[h]*b.get(h,0) for h in a))}
    assert prod==target
    uu=[{i:Q(1)} for i in range(d)]; vv=[{i:Q(1)} for i in range(d)]
    for n,row in X.items():
        for h,t in row.items():uu[h][R[n]]=t
    for n,col in Y.items():
        for h,t in col.items():vv[h][C[n]]=t
    got=defaultdict(Q)
    for u,v in zip(uu,vv):
        for i,k in u.items():
            for j,l in v.items():got[i,j,0]+=k*l
    for s,(i,j,t) in enumerate(stars,1):
        got[i,j,0]-=value(t,A); got[i,j,s]+=1
    assert {k:v for k,v in got.items() if v}==want
    return X,Y

count=0; edges=0
for x,y in [(0,1),(Q(4,7),Q(-3,7)),(-13,-12),(100,99),(Q(8,3),Q(8,3))]:
    for s,a,b in [('X',dock(x,x),dock(y,x)),('Y',dock(y,x),dock(y,y))]:
        W=walk(a,b,s)
        prior=None
        for A in W:
            new=check(A); count+=1
            if prior is not None:
                assert prior[0]==new[0] or prior[1]==new[1]
                edges+=1
            prior=new
W=walk(dock(0,0),dock(1,0),'X')
bad=deepcopy(W[5]); bad[mx]['x']=1
assert set(errors(bad))=={'Mx,VX'}
bad=deepcopy(W[3]);bad[gy].update(g=0,p=0)
assert len(errors(bad))==len(OR)
assert errors(dock(2,0),P)
report={'exact_states_replayed':count,'shared_side_edges_including_noops':edges,
        'ordinary_equations':len(EQ),'latent':d,'stars':star_count,
        'ambient_dimensions':[len(R)+d,len(C)+d,star_count+1],
        'optimal_products':d+star_count,'fixed_tensor_nonzeros':len(want),
        'adversarial_guards':['premature master refresh rejected','premature relay close rejected','difference two rejected'],
        'scope':'Exact chart/compiler and canonical tensor replay on a toy circuit; not independent audit of general source or D754 theorem.'}
Path('audit-D764-bipartite-minimum.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
