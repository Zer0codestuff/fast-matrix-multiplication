#!/usr/bin/env python3
"""Projected contracted affine cosets; check all functionals of a bounded family."""
from lift_core import *
from collections import Counter


def basis(rows):
    p={}
    for r in rows:
        while r:
            j=r.bit_length()-1
            if j not in p:p[j]=r;break
            r^=p[j]
    return p


def null_basis(rows,n):
    rows=list(rows);p=basis(rows);v=[]
    for i in range(n):
        if i in p:continue
        q=1<<i
        for j,r in sorted(p.items()):
            if (r&q).bit_count()%2:q^=1<<j
        assert all(not ((q&r).bit_count()%2) for r in rows)
        v.append(q)
    return v


def evals(x,fs):
    return sum(((x&f).bit_count()%2)<<j for j,f in enumerate(fs))


def contract(R,a,mode,s=16):
    A=[0]*s
    order=[mode,(mode+1)%3,(mode+2)%3]
    for t in bits(R):
        pos=(t//(s*s),t//s%s,t%s)
        x,y,z=[pos[i] for i in order]
        if a>>x&1:A[y]^=1<<z
    return A


def projected_view(terms,R,a,mode,s=16):
    w=(mode+1)%3;v=(mode+2)%3
    active=[t for t in terms if (t[mode]&a).bit_count()%2]
    P=null_basis([t[w] for t in active],s);Q=null_basis([t[v] for t in active],s)
    left,right=len(P),len(Q)
    if left*right==0:return None
    mat=contract(R,a,mode,s)
    col=[evals(xor_words(mat[i] for i in bits(p)),Q) for p in P]
    rhs=sum(c<<(j*right) for j,c in enumerate(col))
    gen=[rank1(evals(t[w],P),evals(t[v],Q),1,(left,right,1)) for t in terms]
    K=BinaryQuotient.build(gen,left*right,rhs)
    return dict(P=P,Q=Q,rhs=rhs,gen=gen,dims=(left,right),K=K,active=len(active))


def candidates(terms,mode,cap=14):
    masks=[sum(((a[mode]>>i)&1)<<k for k,a in enumerate(terms)) for i in range(16)]
    hits=[0]*(1<<16)
    for a in range(1,len(hits)):
        l=a&-a;hits[a]=hits[a^l]^masks[l.bit_length()-1]
        b=hits[a].bit_count()
        if b<=cap:yield a,b


def main():
    from sys import argv
    s,terms,T=canonical_library('alphatensor_factorizations_f2.npz');R=residual(terms,s,T)
    rows=[];nn=0;cap=int(argv[1]) if len(argv)>1 else 12
    for mode in range(3):
        for a,b in candidates(terms,mode,cap):
            x=projected_view(terms,R,a,mode);nn+=1
            if x is None or not x['K'].target:continue
            row=(x['dims'],len(x['K'].basis),len(x['K'].free),mode,hex(a),b)
            rows.append(row)
    print('Checked',nn,'obstructed',len(rows))
    print('Examples', sorted(rows,key=lambda a:(min(a[0]),-a[2]))[:70])
    print('histogram',Counter(min(x[0]) for x in rows))

if __name__=='__main__':main()
