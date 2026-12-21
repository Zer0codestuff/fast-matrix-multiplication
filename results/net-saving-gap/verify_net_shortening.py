#!/usr/bin/env python3
"""Exact observer-row, ordinary shear, merge, and optional plus reactivation checks."""
from itertools import product
import hashlib
import json
from pathlib import Path
import sys

for parent in Path(__file__).resolve().parents:
    for name in ('bounded-peak-flip-graph','bounded-slack-review'):
        sibling=parent/name
        if (sibling/'verify_robust_core.py').is_file():
            sys.path.insert(0,str(sibling))
from verify_robust_core import Core, EDGES, START, expand, legal, lin, rank


class Observed(Core):
    def __init__(self,L,p,g,target):
        assert L%g==0
        super().__init__(L,p)
        self.g,self.target=g,target
        a,b,c=self.shape
        self.observers=list(range(a,a+g))
        self.shape=a+g,b,c
        self.observe={}
        for e,j in self.replicas:
            k,l=self.edge_k[e,j]
            row=self.observers[j%g]
            col=self.edge_cols[e,j]
            self.observe[e,j]=row
            self.base[row,k,0]=1
            if target[e]:self.base[row,col,0]=1
            for bcol in self.tests[k]:
                q=(row,bcol,0)
                m=(self.base.get(q,0)+1)%p
                if m:self.base[q]=m
                else:self.base.pop(q,None)

    def lift0(self,out,W):
        tape=super().lift(out,W,True)
        for e,j in self.replicas:
            k,l=self.edge_k[e,j]
            a,b,c=tape[k]
            assert self.observe[e,j] not in a
            tape[k]=({**a,self.observe[e,j]:1},b,c)
        return tape

    def lift(self,out,W,allow_defect=False):
        tape=self.lift0(out,W)
        ds={a:{} for a in self.observers}
        for e,j in self.replicas:
            k,l=self.edge_k[e,j]
            delta=(self.target[e]-out[k])%self.p
            if delta:ds[self.observe[e,j]][self.edge_cols[e,j]]=delta
        for row,D in ds.items():tape.append(({row:1},D,{0:1}))
        if not allow_defect:
            assert expand(tape,self.p)==self.base
        return tape

    def defect(self,out,W):
        tail=lin(expand(self.lift0(out,W),self.p),self.base,-1,self.p)
        cols=set(self.edge_cols.values())
        R={}
        for (a,b,c),v in tail.items():
            assert a in self.observers and b in cols and c==0,(a,b,c,v)
            R.setdefault(a,{})[b]=v
        assert sum(len(x) for x in R.values())==len(set().union(*(set(x) for x in R.values())))
        return rank(R.values(),self.p)

    def prescribed_rank(self,tape):
        free=set(self.marks)
        cols=self.shape[1]
        vectors=[]
        for a,b,c in tape:
            v={x*cols+y:i*j%self.p for (x,i),(y,j) in product(a.items(),b.items()) if (x,y) not in free}
            if v:vectors.append(v)
        return rank(vectors,self.p),len(vectors)

    def orient(self,tape,out,W,e,j,history):
        k,l=self.edge_k[e,j]
        col,row=self.edge_cols[e,j],self.observe[e,j]
        for r,(_,E,_,K,h) in self.tuples.items():
            chosen=set((k,l))&W[r]
            if not chosen:continue
            assert e in E
            g,=chosen
            new=next(k0 for k0 in K if not out[k0] and k0!=g) if h is None else int(h!=g)
            self.switch(tape,out,W,r,new,history)
        u,v=self.pos[k,col],self.pos[l,col]
        observer=self.R+len(self.marks)+self.observers.index(row)
        delta=1-2*out[k]
        p=self.p
        self.shear(tape,k,l,2,0,-1,history)
        self.shear(tape,u,v,1,0,-1,history)
        if tape[observer][1]:
            self.shear(tape,k,observer,2,0,-1,history)
            self.shear(tape,k,u,0,1,delta,history)
        else:
            A,B,C=tape[k]; U,d,V=tape[u]
            P=lin(A,U,-1,p)
            assert P=={row:1} and C=={0:1} and d=={col:1}
            r1=(U,lin(B,d,delta,p),C)
            r2=(U,d,lin(V,C,-delta,p))
            r3=(P,B,C)
            assert all(r1+r2+r3)
            assert expand((r1,r2,r3),p)==expand((tape[k],tape[u]),p)
            tape[k],tape[u],tape[observer]=r1,r2,r3
            history.append(('plus',k,u,observer,delta))
        if tape[k][1]==tape[observer][1]:
            A,B,C=tape[k];P,D,E=tape[observer]
            assert C==E=={0:1} and P=={row:1}
            new=(lin(A,P,1,p),B,C)
            assert all(new) and expand((new,),p)==expand((tape[k],tape[observer]),p)
            tape[k],tape[observer]=new,(P,{},E)
            history.append(('merge',k,observer))
        else:
            self.shear(tape,k,observer,2,0,1,history)
        self.shear(tape,u,v,1,0,1,history)
        self.shear(tape,k,l,2,0,1,history)
        out[k],out[l]=1-out[k],1-out[l]
        assert tape==self.lift(out,W)
        peak=sum(bool(a and b and c) for a,b,c in tape)
        defect=self.defect(out,W)
        assert peak==self.R+len(self.marks)+defect
        return defect


def run(L,p,g):
    target=list(START)
    for e in (4,8):target[e]^=1
    assert legal(START) and legal(target)
    c=Observed(L,p,g,target)
    out=[u for b in START for j in range(L) for u in (b,1-b)]
    W=c.canonical(out)
    tape=c.lift(out,W)
    assert c.prescribed_rank(tape)==(c.R+g,c.R+g) and c.defect(out,W)==g
    history=[]
    attained=[]
    for e in (4,8,8,8):
        for j in range(L):
            attained.append(c.orient(tape,out,W,e,j,history))
    assert attained[L*2-1]==0 and attained[-1]==0
    assert c.prescribed_rank(tape)==(c.R,c.R)
    plus=sum(e[0]=='plus' for e in history)
    merge=sum(e[0]=='merge' for e in history)
    assert plus==g and merge==2*g
    assert expand(tape,p)==c.base
    outd=dict(replication=L,field=p,observers=g,initial_correction_count=g,final_savings=g,
              brent_positions=c.shape[0]*c.shape[1]*c.shape[2],shape=c.shape,
              exact_elementary_pair_moves=len(history)-plus-merge,
              exact_plus=plus,exact_merge=merge,observer_ranks=attained,
              history_sha256=hashlib.sha256(repr(history).encode()).hexdigest())
    print(json.dumps(outd,sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    for L,p,g in ((2,2,1),(2,2,2),(2,3,2),(2,5,2)):
        run(L,p,g)
