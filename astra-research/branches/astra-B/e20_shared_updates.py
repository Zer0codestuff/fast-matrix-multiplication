"""E19/E20 degree-two updates absorbed into one-index triangle and edge tables."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
from e12_circuit import E,canonical,expr

def key(T):return T[0],tuple(T[1]),T[2]
def marked(T,d,anchor):
 k,V,r=T
 def code(V):
    names={}
    return tuple('X' if i==d else 'L' if i==d-1 else 'f'+str(i) if i<5 else 'f5' if i==anchor else 'v'+str(names.setdefault(i,len(names))) for i in V)
 q=min(code(V[i:]+V[:i]) for i in range(3)) if k=='triangle_cube' else code(V)
 return k,tuple(-1 if i=='X' else 5 if i=='L' else 6 if i=='f5' else int(i[1]) if i[0]=='f' else 7+int(i[1]) for i in q),r

def data(d):
 m=d-6
 def one(r):return key(r['pivot']),{key(t):expr(v,m) for t,v in r['relation']}
 fixed=one(json.loads((E/'fixed-global-symbolic-relation-from-D.json').read_text()))
 marks=[one(r) for r in json.loads((E/'marked-symbolic-relations.json').read_text())]
 dense=one(json.loads((E/'dense-global-pivot-symbolic-relation.json').read_text()))
 return fixed,marks,dense

class Global:
 def __init__(self,d,S,f,marks,dense,FP,MP,DP):
    self.d=d;self.S=S;self.f=f;self.marks=marks;self.dense=dense;self.FP=FP;self.MP=MP;self.DP=DP
    self.k=dense[('edge',(6,7),6)]
    self.cover=[{tuple(e) for e in p['cover']} for p in json.loads(Path('E20-SHARED-UPDATE-BUDGET.json').read_text())['tables']]
 @cache
 def row(self,b,j):
    if b==3:return self.S.row(b,j)-self.MP[0,j]
    assert b==0
    return self.S.row(b,j)+self.MP[1,j]+self.k*self.DP
 @cache
 def ys(self,p,u,v,L):
    q=self.S.y(p,u,v)
    for k,i,c in L:
        q=q+c*(self.DP if k==2 else self.FP if k==3 else self.MP[k,i])
    return q
 def low(self,T,value):
    q=canonical(T,self.d)
    if q in self.f:value=value-self.f[q]*self.FP
    if q in self.dense:value=value-self.dense[q]*self.DP
    for a in T[1]:
        if not self.S.ord(a):continue
        qr=marked(T,self.d,a)
        for k,it in enumerate(self.marks):
            if qr in it:value=value-it[qr]*self.MP[k,a]
    return value
 def one(self,T,base):
    k,V,b=T;S=self.S;d=self.d
    q=canonical(T,d);delta=self.dense.get(q,F(0));f0=self.f.get(q,F(0))
    marker=next(i for i in V if S.ord(i));mark=marked(T,d,marker)
    M=[(pi,r0[mark]) for pi,r0 in enumerate(self.marks) if mark in r0]
    if not M and not delta and not f0:return base()
    i,j,l=V;assert k in ('triangle','triangle_cube')
    a,c=(2,1) if b==0 else (1,2)
    if k=='triangle_cube':J=[(b,i,j,1),(b,j,l,1),(b,l,i,1)]
    else:J=[(a,i,j,1),(c,j,l,1),(b,l,i,-1)]
    L=[[],[],[]]
    if delta or f0:
        q=next(ix for ix,(b,u,v,e) in enumerate(J) if u!=marker and v!=marker);s=J[q][-1]
        if delta:L[q].append((2,-1,-delta/s))
        if f0:L[q].append((3,-1,-f0/s))
    for p,r0 in M:
        found=None
        for ix,(b,u,v,e) in enumerate(J):
            if (u==marker)==(v==marker):continue
            orient=int(u==marker);f=v if orient else u
            z=(orient,canonical(('z',(f,),0),d)[1][0],b,-r0/e)
            if z in self.cover[p]:found=(ix,-r0/e);break
        assert found is not None,(T,p,M,self.cover[p])
        L[found[0]].append((p,marker,found[1]))
    out=[e*(self.ys(b,u,v,tuple(sorted(L[ix]))) if L[ix] else S.y(b,u,v)) for ix,(b,u,v,e) in enumerate(J)]
    return out[0]+out[1]+out[2]

 def two(self,T,base):
    k,V,b=T;S=self.S;d=self.d
    q=canonical(T,d);delta=self.dense.get(q,F(0))
    M=[]
    for a in V:
        if not S.ord(a):continue
        qr=marked(T,d,a)
        M.extend((p,a,Q[qr]) for p,Q in enumerate(self.marks) if qr in Q)
    if not M and not delta:return base()
    if k=='edge':
        i,j=V
        if b==1:
           assert M==[(0,j,-1)] and not delta
           return 2*S.y(3,j,i)+S.Hoffset(3,i,False)-self.row(3,j)
        assert b==6 and M==[(1,j,1)] and delta==self.k
        return 2*S.y(0,j,i)+S.Hoffset(0,i,False)-self.row(0,j)
    i,j,l=V;assert k in ('triangle','triangle_cube')
    a,c=(2,1) if b==0 else (1,2)
    if k=='triangle_cube':J=[(b,i,j,1),(b,j,l,1),(b,l,i,1)]
    else:J=[(a,i,j,1),(c,j,l,1),(b,l,i,-1)]
    pos={}
    for ix,(b,u,v,e) in enumerate(J):
        if S.ord(u)!=S.ord(v):pos[u if S.ord(u) else v]=ix
    L=[[],[],[]]
    if delta:
        ix=next(v for v in pos.values() if not S.ord(J[v][1]));L[ix].append((2,-1,-delta/J[ix][-1]))
    for p,a,v in M:
        ix=pos[a];L[ix].append((p,a,-v/J[ix][-1]))
    out=[e*(self.ys(b,u,v,tuple(sorted(L[ix]))) if L[ix] else S.y(b,u,v)) for ix,(b,u,v,e) in enumerate(J)]
    return out[0]+out[1]+out[2]
