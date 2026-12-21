#!/usr/bin/env python3
"""Sparse, exact arbitrary-characteristic replica/mask and local move verification."""
import hashlib
from itertools import product
import json

EDGES = [(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)]
WEIGHTS = [1]*4+[2]*5
START = (0,1,0,0,0,0,1,0,0)


def lin(a,b,c,p):
    z = a.copy()
    for j,x in b.items():
        y = (z.get(j,0)+c*x)%p
        if y: z[j]=y
        else: z.pop(j,None)
    return z


def expand(tape,p):
    z={}
    for a,b,c in tape:
        for (i,x),(j,y),(k,w) in product(a.items(),b.items(),c.items()):
            key=(i,j,k)
            value=(z.get(key,0)+x*y*w)%p
            if value: z[key]=value
            else: z.pop(key,None)
    return z


def rank(rows,p):
    piv={}
    for row in rows:
        a=row.copy()
        while a:
            k=min(a)
            if k not in piv:
                inv=pow(a[k],-1,p)
                piv[k]={j:t*inv%p for j,t in a.items()}
                break
            a=lin(a,piv[k],-a[k],p)
    return len(piv)


class Core:
    def __init__(self,L,p):
        self.L,self.p=L,p
        self.R=2*len(EDGES)*L
        R=self.R
        self.replicas=list(product(range(len(EDGES)),range(L)))
        self.edge_rows={r:R+j for j,r in enumerate(self.replicas)}
        self.edge_cols=dict(self.edge_rows)
        self.edge_k={}
        self.at=[[] for _ in range(6)]
        for t,(e,j) in enumerate(self.replicas):
            i,k=EDGES[e]
            self.edge_k[e,j]=(2*t,2*t+1)
            for v,u in ((i,2*t),(k,2*t+1)):
                self.edge_k[v,e,j]=u
                if j==0:self.at[v].append(e)
        for e0 in self.at: assert len(e0)==3
        self.tuples={}
        self.tests={k:{} for k in range(R)}
        self.w_masks={}
        marks=set()
        a=R+len(self.replicas)
        b=a
        own={}
        self.by_row={}
        self.mask_coord={}
        for v,E in enumerate(self.at):
            for J in product(range(L),repeat=3):
                K=tuple(self.edge_k[v,e,j] for e,j in zip(E,J))
                heavy=[k for k,e in zip(K,E) if WEIGHTS[e]==2]
                assert len(heavy) in (1,3)
                h=heavy[0] if len(heavy)==1 else None
                td=(K,) if h is None else tuple((h,k) for k in K if k!=h)
                self.tuples[a]=(v,E,J,K,h)
                self.by_row[a]=[]
                for k in K:
                    marks.add((a,k))
                for kset in td:
                    own[b]=(a,kset)
                    for k in kset:self.tests[k][b]=1
                    b+=1
                a+=1
        for row,(_,_,_,K,_) in self.tuples.items():
            K=set(K)
            for bcol,(ownrow,kset) in own.items():
                if ownrow!=row and K.intersection(kset): marks.add((row,bcol))
            self.by_row[row]=sorted(c for r,c in marks if r==row)
        for pair,ks in ((x,self.edge_k[x]) for x in self.replicas):
            for k in ks: marks.add((k,self.edge_cols[pair]))
        self.marks=sorted(marks)
        self.pos={q:R+i for i,q in enumerate(self.marks)}
        self.shape=(a,b,1+len(self.marks))
        self.own=own
        self.base={(k,k,0):1 for k in range(R)}
        for bcol,(a0,_) in own.items():self.base[a0,bcol,0]=1
        for pair in self.replicas:
            row=self.edge_rows[pair]
            self.base[row,self.edge_cols[pair],0]=1
            for k in self.edge_k[pair]:
                self.base[row,k,0]=1
                for col in self.tests[k]:
                    self.base[k,col,0]=1
                    key=(row,col,0)
                    t=(self.base.get(key,0)+1)%p
                    if t: self.base[key]=t
                    else: self.base.pop(key,None)
        for j,(a0,b0) in enumerate(self.marks,1):self.base[a0,b0,j]=1

    def canonical(self,out):
        W={}
        for row,(_,_,_,K,h) in self.tuples.items():
            if h is None: W[row]={next(k for k in K if out[k]==0)}
            elif out[h]==0: W[row]={h}
            else:
                W[row]=set(K)-{h}
                assert all(out[k]==0 for k in W[row])
        return W

    def lift(self,out,W,allow_defect=False):
        R,p=self.R,self.p
        A=[{k:1} for k in range(R)]
        B=[{k:1,**self.tests[k]} for k in range(R)]
        for pair in self.replicas:
            for k in self.edge_k[pair]:
                A[k][self.edge_rows[pair]]=1
                if out[k]:B[k][self.edge_cols[pair]]=out[k]
        for row,ks in W.items():
            for k in ks:A[k][row]=1
        tape=[(A[k],B[k],{0:1}) for k in range(R)]
        M=expand(tape,p)
        for j,(row,col) in enumerate(self.marks,1):
            c={j:1}
            t=M.get((row,col,0),0)
            if t:c[0]=-t%p
            tape.append(({row:1},{col:1},c))
        if not allow_defect:
            assert expand(tape,p)==self.base
        return tape

    def check_defect(self,out,W):
        p=self.p
        D=expand(self.lift(out,W,True),p)
        error=lin(D,self.base,-1,p)
        rows={}
        for (a,b,c),v in error.items():
            assert c==0 and a>=self.R and b>=self.R
            rows.setdefault(a,{})[b]=v
        return rank(rows.values(),p)

    def shear(self,tape,i,j,s,t,z,history):
        p=self.p
        a,b=[list(tape[k]) for k in (i,j)]
        assert i!=j and s!=t and a[s]==b[s]
        u=3-s-t
        old=expand((a,b),p)
        a[t]=lin(a[t],b[t],z,p)
        b[u]=lin(b[u],a[u],-z,p)
        assert all(a+b) and expand((a,b),p)==old
        tape[i],tape[j]=tuple(a),tuple(b)
        history.append((i,j,s,t,z))

    def switch(self,tape,out,W,row,new,history):
        K=self.tuples[row][3]
        h=self.tuples[row][4]
        if h is None:
            g,=W[row]
            other=[new]
            delta=-1
        else:
            g=h
            other=[k for k in K if k!=h]
            delta=new-int(h in W[row])
        assert abs(delta)==1 and not out[g] and all(not out[k] for k in other)
        for k in other:self.shear(tape,g,k,2,1,-1,history)
        core_mask=self.pos[row,g]
        target=tape[g][1]
        assert target[g]==1
        collect=[]
        for j,v in sorted(target.items()):
            if j!=g:
                assert j in self.by_row[row]
                k=self.pos[row,j]
                self.shear(tape,core_mask,k,0,1,v,history)
                collect.append((j,k,v))
        assert tape[core_mask][1]==target
        self.shear(tape,g,core_mask,1,0,delta,history)
        for _,k,v in reversed(collect):
            self.shear(tape,core_mask,k,0,1,-v,history)
        for k in reversed(other):self.shear(tape,g,k,2,1,1,history)
        W[row]^={g,*other}
        return sum(j>=len(self.replicas)+self.R for j,k,v in collect)

    def eligible(self,out,s):
        ans=[]
        for e in range(len(EDGES)):
            votes=[0,0]
            for j in range(self.L):
                k,l=self.edge_k[e,j]
                if (out[k]+out[l])%self.p!=1:continue
                if out[k]==0: votes[0]+=1
                elif out[l]==0: votes[1]+=1
                else:
                    votes[0]+=1
                    votes[1]+=1
            ans.append([v for v in (0,1) if votes[v]>s])
        return ans

    def rev(self,tape,out,W,e,j,history):
        k,l=self.edge_k[e,j]; col=self.edge_cols[e,j]
        picked=0
        for row,(_,E,_,K,h) in self.tuples.items():
            old=W[row]
            chosen=set((k,l)) & old
            if not chosen:continue
            assert e in E
            g,=chosen
            if h is None:
                new=next(k0 for k0 in K if not out[k0] and k0!=g)
            else:new=int(h!=g)
            picked+=self.switch(tape,out,W,row,new,history)
        u,v=self.pos[k,col],self.pos[l,col]
        delta=1-2*out[k]
        self.shear(tape,k,l,2,0,-1,history)
        self.shear(tape,u,v,1,0,-1,history)
        self.shear(tape,k,u,0,1,delta,history)
        self.shear(tape,u,v,1,0,1,history)
        self.shear(tape,k,l,2,0,1,history)
        out[k],out[l]=1-out[k],1-out[l]
        assert tape==self.lift(out,W)
        return picked


def legal(bits):
    for v in range(6):
        incoming=sum(WEIGHTS[e] for e,(i,j) in enumerate(EDGES)
                     if (v==i and not bits[e]) or (v==j and bits[e]))
        if incoming<2:return False
    return True


def fixture(L,p):
    c=Core(L,p)
    out=[v for b in START for j in range(L) for v in (b,1-b)]
    assert legal(START)
    W=c.canonical(out)
    tape=c.lift(out,W)
    history=[]
    folds=0
    endpoints=[]
    for e in (4,8):
        for j in range(L):
            folds+=c.rev(tape,out,W,e,j,history)
            cube=c.eligible(out,0)
            assert all(legal(bits) for bits in product(*cube))
            endpoints.append(len(history))
    assert folds
    faulty=out.copy()
    # The OR vertex 4 is made illegal at every replica; its own test tails
    # include at least L independent errors, regardless of all other vertices.
    for e in c.at[4]:
        for j in range(L):
            k=c.edge_k[4,e,j]
            faulty[k],faulty[k^1]=1,0
    Wbad={r:(set() if v==4 else list(s)) for r,s in W.items()
          for v in [c.tuples[r][0]]}
    bad=c.check_defect(faulty,Wbad)
    assert bad>=L
    corrupt=out.copy()
    # One invalid replica on an outward-sum diagonal.
    corrupt[0]=corrupt[1]=0
    defect=c.check_defect(corrupt,W)
    assert defect>=1
    return dict(L=L,field=p,shape=c.shape,terms=len(tape),positions=c.shape[0]*c.shape[1]*c.shape[2],
                support=len(c.base),exact_pair_identities=len(history),outer_mask_collector_edits=folds,
                endpoints=endpoints,illegal_OR_defect_rank=bad,broken_replica_defect_rank=defect,
                move_sha256=hashlib.sha256(repr(history).encode()).hexdigest())


if __name__=='__main__':
    for L,p in ((2,2),(2,3),(3,2),(2,5)):
        print(json.dumps(fixture(L,p),sort_keys=True,separators=(',',':')))
