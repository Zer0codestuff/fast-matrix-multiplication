#!/usr/bin/env python3
"""Exact finite falsification suite. Not proof of the Fourier limit."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from random import Random
import json

Z=F(0); p2=lambda k:F(2)**k
def exponent(x):
    x=abs(x); assert x
    e=x.numerator.bit_length()-x.denominator.bit_length()
    return e-(x<p2(e))
def grid(x,s):
    return s*round(x/s) if s else x
def rn(x,p):
    return grid(x,p2(exponent(x)+1-p)) if x else x

class SLP:
    def __init__(self,n):
        self.n=n; self.g=[]
    def op(self,*arg):
        self.g.append(tuple(arg)); return self.n+len(self.g)-1
    def add(self,i,j): return self.op((1,i),(1,j))
    def sub(self,i,j): return self.op((1,i),(-1,j))
    def mul(self,c,i): return self.op((F(c),i))
    def sum(self,idx):
        k=idx[0]
        for j in idx[1:]: k=self.add(k,j)
        return k
    def rows(self):
        W=[tuple(F(i==j) for j in range(self.n)) for i in range(self.n)]
        for node in self.g:
            W.append(tuple(sum(c*W[i][k] for c,i in node) for k in range(self.n)))
        return W
    def eval(self,x,mode,p=0,spaces=None):
        x=list(x); pre=[]
        for k,node in enumerate(self.g):
            z=sum(c*x[i] for c,i in node); pre.append(z)
            if mode=='round': z=rn(z,p)
            if mode=='grid': z=grid(z,spaces[k])
            x.append(z)
        return x,pre
    def grid_period(self,sp):
        W=self.rows()[self.n:]
        return p2(max([0]+[1+exponent(s)-exponent(p2(-(abs(c).denominator.bit_length()-1)))
                           for s,row in zip(sp,W) if s for c in row if c]))
    def local(self,x,p):
        w,nom=self.eval(x,'exact')
        wa,pr=self.eval(x,'round',p)
        u=p2(-p)
        sp=[p2(exponent(z)+1) if z else Z for z in nom]
        if any(s and (not a or exponent(a)+1!=exponent(s)) for a,s in zip(pr,sp)):
            return
        assert [a/u for a in wa]==self.eval([a/u for a in x],'grid',spaces=sp)[0]
        return w,wa,sp

def layouts():
    a=SLP(4); b=SLP(4)
    d=SLP(7)
    a0=a.sub(a.add(0,3),3); b3=b.sub(b.add(3,0),0)
    ar=[a.add(a0,3),a.add(2,3),a0,3,a.add(a0,1),a.sub(2,a0),a.sub(1,3)]
    br=[b.add(0,b3),0,b.sub(1,b3),b.sub(2,0),b3,b.add(0,1),b.add(2,b3)]
    defect=d.sub(d.sub(d.add(0,6),0),6)  # nominally zero; not identically zero at p bits
    dr=[d.add(d.sum([d.sub(d.add(0,3),4),6]),d.mul(F(3,2),defect)),
        d.add(2,4),d.add(1,3),d.add(d.add(d.sub(0,1),2),5)]
    return a,b,d,ar,br,dr

def independent(rows):
    M=[list(map(F,r)) for r in rows]; k=0
    for j in range(len(M[0])):
        idx=next((i for i in range(k,len(M)) if M[i][j]),None)
        if idx is None: continue
        M[k],M[idx]=M[idx],M[k]; v=M[k][j]; M[k]=[x/v for x in M[k]]
        for i in range(k+1,len(M)):
            z=M[i][j]; M[i]=[x-z*y for x,y in zip(M[i],M[k])]
        k+=1
    return k

def main():
    a,b,d,ar,br,dr=layouts(); A,B,C=a.rows(),b.rows(),d.rows()
    PP=[[x*y for x in A[i] for y in B[j]] for i,j in zip(ar,br)]
    assert independent(PP)==7
    for k,i,j in product(range(4),repeat=3):
        expect=int(i//2==k//2 and j%2==k%2 and i%2==j//2)
        assert expect==sum(C[dr[k]][t]*PP[t][i*4+j] for t in range(7))
    rr=Random(27057); rows={}; novar=0; tie_mutants=0; residue_mutants=0
    for p in (8,12,16,24):
        u=p2(-p); count=0; clipped=0; check_zero=0; changed_pre=0
        for n in range(384):
            def chart():
                return [rr.choice((-1,1))*F(rr.randrange(2**(p-1),2**p),2**(p-1)) for _ in range(4)]
            x,y=chart(),chart()
            aa,bb=a.local(x,p),b.local(y,p)
            if not aa or not bb: clipped+=1; continue
            ae,ap,asg=aa; be,bp,bsg=bb
            q0=[ae[i]*be[j] for i,j in zip(ar,br)]
            exact=[ap[i]*bp[j] for i,j in zip(ar,br)]
            if any(not q or not u0 or exponent(q)!=exponent(u0) for q,u0 in zip(exact,q0)):
                clipped+=1; continue
            P=[rn(q,p) for q in exact]
            de,_=d.eval(q0,'exact')
            dp,pre=d.eval(P,'round',p)
            spe=[p2(exponent(z)+1) if z else Z for z in de[d.n:]]
            if any(s and (not v or exponent(v)+1!=exponent(s)) for s,v in zip(spe,pre)):
                clipped+=1; continue
            S=[p2(exponent(z)+1) for z in exact]
            L=max(d.grid_period(spe),2*max(S))
            for sl,z,w,v,sp in [(a,x,ae,ap,asg),(b,y,be,bp,bsg)]:
                step=sl.grid_period(sp)
                rz=[(j/u)%step for j in z]
                g=sl.eval(rz,'grid',spaces=sp)[0]; g0=sl.eval(rz,'exact')[0]
                assert all((q-r)/u==r0-q0 for q,r,r0,q0 in zip(v,w,g,g0))
                changed_pre+=sum(q!=r for q,r in zip(v,w))
            K=[grid((z/u)%L,s)%L for z,s in zip(exact,S)]
            assert K==[(z/u)%L for z in P]
            rz=[grid((z/u)%L,s)-(z/u)%L for z,s in zip(exact,S)]
            assert rz==[(r-z)/u for r,z in zip(P,exact)]
            w0=d.eval(K,'exact')[0]; wr=d.eval(K,'grid',spaces=spe)[0]
            direct=d.eval(P,'exact')[0]
            for i in dr:
                assert (dp[i]-direct[i])/u==wr[i]-w0[i]
                assert (dp[i]-de[i])/u==(wr[i]-w0[i])+sum(
                    C[i][j]*(rz[j]+(exact[j]-q0[j])/u) for j in range(7))
            check_zero+=sum(z==0 and v!=0 for z,v in zip(de[d.n:],dp[d.n:]))
            count+=1
        rows[p]={'complete':count,'chart_boundary_or_zero_gate_skips':clipped,
                 'nonzero_errors_at_nominal_zero_decoder_nodes':check_zero,'changed_pregate_wires':changed_pre}
    for s in map(F,(1,2,4)):
        L=16; buckets=defaultdict(list)
        for k in range(16*32):
            h=F(2*k+1,64); r=grid(h,s)
            buckets[r%L].append(r-h)
        invariant=None
        for _,list0 in buckets.items():
            arr=sorted(list0)
            if invariant is None: invariant=arr
            assert arr==invariant and sum(arr)==0
        split=defaultdict(list)
        for k in range(16*32):
            h=F(2*k+1,64); r=grid(h,s); split[r].append(r-h)
        residue_mutants+=int(sum(split[0])<0<sum(split[L]))
        h=s/2
        tie_mutants+=int(grid(h+s,s)!=grid(h,s)+s)
        assert grid(h+2*s,s)==grid(h,s)+2*s
        novar+=len(buckets)
    out={"dyadic_product_flattening_rank":7,"exact_Brent":64,"physical_replays":rows,
         "wrapped_uniform_cell_checks":novar,"unwrapped_endpoint_mutants":residue_mutants,
         "RNE_odd_tie_translation_mutants":tie_mutants}
    print(json.dumps(out,indent=2))
if __name__=="__main__": main()
