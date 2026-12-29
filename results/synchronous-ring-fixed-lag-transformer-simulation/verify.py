#!/usr/bin/env python3
import json, random, copy, math
from collections import Counter, defaultdict
from fractions import Fraction
C=Counter()
# essential word: active, B0, B1, output flag, nested payload.
def e(a=False,z=False,o=False,out=False,p=0): return (a,z,o,out,p)
class RingMachine:
    def __init__(self,R,K,tracks=1):
        self.R,self.K,self.tracks=R,K,tracks
        self.L=[R**(j+1) for j in range(K)]; self.P=[0]*K
        self.E=[]; self.B=[]; self.M=[]; self.t=0
        self.F=[[False]*tracks for _ in range(K)]
        self.N=[[0]*tracks for _ in range(K)]
        self.flipcounts=Counter(); self.wrapcounts=Counter(); self.History=None
        for j,L in enumerate(self.L):
            S=R**j
            self.M.append([(i==0,i==L-1,i%S==0,i%S==S-1,i==L-S) for i in range(L)])
            self.E.append([[e(False,i==0,i==S*(R//2),False,0) for _ in range(tracks)] for i in range(L)])
            self.B.append([[None]*tracks for _ in range(L)])
    def rd(self,j,h):
        p=self.P[j]; return self.M[j][p],self.E[j][p][h],self.B[j][p][h]
    def token_at_heads(self):
        return tuple(tuple((self.M[j][self.P[j]],self.E[j][self.P[j]][h],self.B[j][self.P[j]][h]) for h in range(self.tracks)) for j in range(self.K))
    def tick(self,ws=()):
        # The largest ring is a multiple of all lengths. Initialize a literal
        # token log with the prepared physical contents of each bank's track.
        if self.History is None:
            assert self.P==[0]*self.K
            W=self.L[-1]
            self.History=[tuple(tuple((self.M[j][t%self.L[j]],self.E[j][t%self.L[j]][h],self.B[j][t%self.L[j]][h]) for h in range(self.tracks)) for j in range(self.K)) for t in range(W)]
        for j in range(self.K):
            record=self.History[-self.L[j]][j]
            for h in range(self.tracks):
                assert record[h]==self.rd(j,h); C['exact_fixed_lag_token_reads']+=1
        for j,h,kind,v in ws:
            (self.E if kind=='e' else self.B)[j][self.P[j]][h]=v
        self.History.append(self.token_at_heads()); self.History.pop(0)
        for j in range(self.K): self.P[j]=(self.P[j]+1)%self.L[j]
        self.t+=1
    def wait(self,j,h,pred):
        for _ in range(self.L[j]):
            if pred(*self.rd(j,h)): return
            self.tick()
        raise AssertionError(('wait',j,h,self.P[j]))
    def scan(self,j,h,visit):
        self.wait(j,h,lambda m,x,y:m[0])
        while True:
            m,x,y=self.rd(j,h); visit(m,x,y); self.tick()
            if m[1]: break
    def full(self,j,h):
        ok=True
        def visit(m,x,y):
            nonlocal ok
            if m[2] and not x[0]: ok=False
        self.scan(j,h,visit); return ok
    def free(self,j,h):
        self.wait(j,h,lambda m,x,y:m[2] and x[1]);
        self.wait(j,h,lambda m,x,y:m[2] and not x[0]);
        if j: assert self.rd(j-1,h)[0][0]; C['physical_start_alignment']+=1
    def room(self,j,h):
        if self.full(j,h):
            assert j+1<self.K; self.flush(j,h)
    def flush(self,j,h):
        self.N[j+1][h]+=1
        self.room(j+1,h)
        last=None
        def visit(m,x,y):
            nonlocal last
            if x[1]: last=True
            if x[2]: last=False
        self.scan(j,h,visit); assert last is not None
        self.free(j+1,h); selected=last; assert self.rd(j,h)[0][0]
        picked=kept=0; waswrap=selected
        while True:
            m,x,_=self.rd(j,h); M,X,_=self.rd(j+1,h)
            if m[2]:
                assert x[0]
                if x[1]: selected=True
                if x[2]: selected=False
                picked+=int(selected); kept+=int(not selected)
                dst=e(selected,x[1],x[2],False,x[4]); src=e(not selected,x[2],x[1],False,x[4])
            else: src=x; dst=x
            up=e(True if M[2] else X[0],X[1],X[2],False,dst)
            self.tick(((j,h,'e',src),(j+1,h,'e',up)))
            C['literal_flush_cells']+=1
            if m[1]: assert M[3]; break
        assert sorted((picked,kept))==[self.R//2,(self.R+1)//2]
        self.F[j][h]=self.F[j+1][h]=True
        self.flipcounts[(j,h)]+=1; self.wrapcounts[(j,h)]+=waswrap
    def push(self,h,val):
        self.N[0][h]+=1; self.room(0,h); self.free(0,h)
        m,x,_=self.rd(0,h); self.tick(((0,h,'e',e(True,x[1],x[2],False,val)),))
        self.F[0][h]=True
    def pop_level(self,j,h):
        self.N[j][h]+=1
        if not self.F[j][h]:
            assert j+1<self.K
            self.pop_level(j+1,h); assert self.F[j][h]
        if j: assert not self.F[j-1][h]
        self.wait(j,h,lambda m,x,y:m[4])
        reg=None
        # physically preload last slot
        while True:
            m,x,_=self.rd(j,h)
            if j: self.tick(((j-1,h,'b',x),))
            else: reg=x; self.tick()
            C['literal_preload_cells']+=1
            if m[3]: break
        assert self.rd(j,h)[0][0] and (not j or self.rd(j-1,h)[0][0])
        removed=0; remain=False
        # actual synchronous swap pass, lower aux is one-slot delay
        while True:
            m,x,_=self.rd(j,h); y=self.rd(j-1,h)[2] if j else reg
            assert y is not None
            z=y
            if m[2]:
                if y[0] and (not x[0] or x[1]):
                    z=e(False,y[1],y[2],True,y[4]); removed+=1
                else: remain|=y[0]
            if j: self.tick(((j,h,'e',z),(j-1,h,'b',x)))
            else: reg=x; self.tick(((j,h,'e',z),))
            C['literal_delay_swap_cells']+=1
            if m[1]: break
        assert removed==1; C['unique_actual_pop']+=1
        self.F[j][h]=remain
        self.wait(j,h,lambda m,x,y:m[2] and x[3])
        if not j:
            m,x,_=self.rd(j,h); val=x[4]; self.tick(((j,h,'e',e(False,x[1],x[2],False,x[4])),)); return val
        assert self.rd(j-1,h)[0][0]; C['physical_start_alignment']+=1
        # export marked raw lower snapshot, lower physical markers remain literal
        while True:
            m,x,_=self.rd(j,h); M,X,Y=self.rd(j-1,h)
            z=e(False,x[1],x[2],False,x[4]) if m[2] else x
            self.tick(((j,h,'e',z),(j-1,h,'e',x[4])))
            C['literal_refill_cells']+=1
            if m[3]: assert M[1]; break
        self.F[j-1][h]=True
    def pop(self,h): return self.pop_level(0,h)
    # Oracle only, physical random access used for verification, never simulator decisions.
    def flatten_bank(self,words,j,expect_half=False):
        S=self.R**j; H=[words[u*S] for u in range(self.R)]
        bs=[u for u,x in enumerate(H) if x[1]]; os=[u for u,x in enumerate(H) if x[2]]
        assert len(bs)==len(os)==1 and (os[0]-bs[0])%self.R in (self.R//2,(self.R+1)//2)
        seq=[(bs[0]+u)%self.R for u in range(self.R)]
        active=[H[u][0] for u in seq]; a=sum(active)
        assert active==[True]*a+[False]*(self.R-a) and not any(x[3] for x in H)
        if expect_half: assert a in (self.R//2,(self.R+1)//2)
        C['raw_snapshot_invariants']+=1
        result=[]
        for u in seq[:a]:
            if j==0: result.append(H[u][4]); continue
            payload=[x[4] for x in words[u*S:(u+1)*S]]
            result+=self.flatten_bank(payload,j-1,True)[0]
        return result,a
    def check(self,ref):
        for h in range(self.tracks):
            ans=[]
            for j in reversed(range(self.K)):
                words=[x[h] for x in self.E[j]]; part,a=self.flatten_bank(words,j)
                assert bool(a)==self.F[j][h]; ans+=part
                if j: assert self.N[j][h] <= self.N[j-1][h]//(self.R//2)+1
            assert ans==ref[h],(ans,ref[h]); C['exact_stack_state']+=1
        assert self.t <= 16*sum(L*sum(n) for L,n in zip(self.L,self.N))+1
    def prepare_payload(self,j,vals):
        # Oracle-side deterministic prepared layout: exactly b active child slots.
        S=self.R**j; b=self.R//2
        assert len(vals)==b**(j+1)
        words=[e(False,i==0,i==b*S,False,0) for i in range(self.R*S)]
        for u in range(b):
            if j==0: words[u]=e(True,u==0,u==b,False,vals[u]); continue
            payload=self.prepare_payload(j-1,vals[u*b**j:(u+1)*b**j])
            for v,w in enumerate(payload): words[u*S+v]=e(v==0 and True,v==0 and u==0,v==0 and u==b,False,w)
        return words
    def prepare(self,h,vals):
        b=self.R//2; i=0
        digs=[]; n=len(vals)
        for j in range(self.K): digs.append(n%b if j<self.K-1 else n); n//=b
        for j in reversed(range(self.K)):
            S=self.R**j; d=digs[j]; assert d<=self.R
            for u in range(d):
                if j==0:
                    old=self.E[j][u][h]; self.E[j][u][h]=e(True,old[1],old[2],False,vals[i]); i+=1
                else:
                    payload=self.prepare_payload(j-1,vals[i:i+b**j]); i+=b**j
                    for v,w in enumerate(payload):
                        old=self.E[j][u*S+v][h]; self.E[j][u*S+v][h]=e(v==0,old[1],old[2],False,w)
            self.F[j][h]=bool(d)
        assert i==len(vals)

def step(M,ref,h,op):
    if op=='P':
        expect=ref[h].pop(); got=M.pop(h); assert got==expect; C['exact_pop_symbol']+=1
    else: M.push(h,op); ref[h].append(op)
    M.check(ref); C['legal_operations']+=1

def exhaustive():
    # All legal sequences of depth 8, both bit values and pop.
    def go(M,ref,depth):
        if not depth:return
        if ref[0]:
            B=copy.deepcopy(M); r=[ref[0][:]]; step(B,r,0,'P'); go(B,r,depth-1)
        if len(ref[0])<8:
            for b in (0,1):
                B=copy.deepcopy(M); r=[ref[0][:]]; step(B,r,0,b); go(B,r,depth-1)
    go(RingMachine(4,2),[[]],8)

def stress():
    rng=random.Random(920269)
    summaries=[]
    for R,K,h in [(4,1,1),(4,2,2),(4,3,3),(4,4,2),(5,2,2),(5,3,1),(6,2,3)]:
        M=RingMachine(R,K,h); ref=[[] for _ in range(h)]; cap=R*(R//2)**(K-1)
        # Push all to deepest reachable bank, then reverse; repeat partial bursts/interleaving.
        for q in range(cap):
            for a in range(h):step(M,ref,a,(q+a)%2)
        for q in range(cap):
            for a in reversed(range(h)):step(M,ref,a,'P')
        for j in range(400):
            a=rng.randrange(h); n=len(ref[a]); op=rng.randrange(2) if not n or (n<cap and rng.randrange(3)) else 'P'
            step(M,ref,a,op)
        for a in range(h):
            while ref[a]:step(M,ref,a,'P')
        summaries.append({'R':R,'K':K,'tracks':h,'ticks':M.t,'operations':sum(M.N[0]),'levels':[sum(x) for x in M.N],'flushes':sum(M.flipcounts.values()),'wrapped_flushes':sum(M.wrapcounts.values())})
    for R,K,h in [(4,2,2),(5,3,2),(6,3,1)]:
        cap=R*(R//2)**(K-1); M=RingMachine(R,K,h); ref=[]
        for a in range(h):
            v=[rng.randrange(2) for _ in range(cap-a)]; ref.append(v); M.prepare(a,v)
        M.check(ref)
        for a in range(h):
            while ref[a]:
                # Time ledger includes prepared upper operations' one-off cost;
                # count only actual ticks and separately verify each nested payload/exact pop.
                expected=ref[a].pop(); assert M.pop(a)==expected; C['prepared_exact_pops']+=1
                for b in range(h):
                    ans=[]
                    for j in reversed(range(K)):
                        part,live=M.flatten_bank([x[b] for x in M.E[j]],j); assert bool(live)==M.F[j][b]; ans+=part
                    assert ans==ref[b]; C['prepared_exact_states']+=1
        C['prepared_exact_bank']+=1
    return summaries

def coded_bursts():
    # Literal arbitrary coded two fixed-delay networks, variable acknowledgement timing,
    # finite control and clock; compare same-record future outputs on every fast pair.
    rng=random.Random(721116)
    hist=Counter()
    for case in range(80):
        L=24+case%11; ds=[1+case%3,L]; m=6+case%2
        # fixed pre-phase state and deterministic transition table independent of fresh bits.
        initial=[[rng.randrange(2) for _ in range(d)] for d in ds]; q0=rng.randrange(4)
        table={}
        for t in range(5):
            for q in range(4):
                for a in range(2):
                    for b in range(2):
                        for op in range(3):
                            table[t,q,a,b,op]=(rng.randrange(4),rng.randrange(2),rng.randrange(2),rng.randrange(5)!=0,rng.randrange(2))
        groups={}; fast=good=0
        for mask in range(1<<m):
            x=[mask>>i&1 for i in range(m)]; ops=x+[2]*m
            qs=[a[:] for a in initial]; q=q0; k=0; out=[]; rec=None
            for t in range(L-1):
                a,b=[qs[j][t%ds[j]] for j in range(2)]
                if k==len(ops):break
                q,u,v,ack,o=table[t%5,q,a,b,ops[k]]
                qs[0][t%ds[0]]=u; qs[1][t%ds[1]]=v
                if ack:
                    if ops[k]==2:out.append(o)
                    k+=1
                    if k==m: rec=(q,tuple(qs[0][(t+1+i)%ds[0]] for i in range(ds[0])),t+1)
            if k!=len(ops):continue
            fast+=1; C['actual_fast_coded_bursts']+=1
            assert rec is not None
            if rec in groups: assert groups[rec]==tuple(out); C['same_record_output_comparisons']+=1
            groups[rec]=tuple(out)
            if out==x[::-1]:good+=1
        assert good<=len(groups)<=4*(1<<ds[0])*L
        hist['cases']+=1; hist['fast']+=fast; hist['correct_fast']+=good
    # Gap and recurrence arithmetic, exact rational samples of admissible hypothetical D.
    for K in range(1,6):
        for s in (16,64,256,1024,4096):
            for j in range(100):
                b=1+rng.randrange(4); q=rng.randrange(5); ds=sorted(rng.randint(1,s) for _ in range(K)); lg=(2+s).bit_length(); M=q+4*lg
                if b*sum(ds)+M<s:continue
                D=Fraction(1); old=0
                for L in ds:
                    m=q+b*old+(L-1).bit_length()+2
                    if m<=s:D=max(D,Fraction(3*L,16*m))
                    old+=L
                for L in ds:
                    if M>=Fraction(s,2):break
                    m=q+(M-q-4*lg)+(L-1).bit_length()+2
                    assert m<=M and m<=s
                    assert L<=Fraction(16,3)*D*m
                    M+=b*L
                assert M>=Fraction(s,2)
                assert Fraction(s,2)<=(1+6*b*D)**K*(q+4*lg)
                C['exact_gap_recurrence_checks']+=1
    return dict(hist)

if __name__=='__main__':
    exhaustive(); z=stress(); r=coded_bursts()
    print(json.dumps({'checks':dict(sorted(C.items())),'total_checks':sum(C.values()),'literal_ring_schedules':z,'coded_burst_summary':r},sort_keys=True,indent=2))
