#!/usr/bin/env python3
"""Gauge reduction and quadratic span obstruction for mod-8 lifting of a fixed mod-2 skeleton."""
from lift_core import *
from verify_fmm_f01_completion import completed,full_tensors
from find_rank3_completion import system,solve
from matrix_slice_view import basis
import json
from sys import argv


def kernel(columns):
    p={};N=[]
    for i,c in enumerate(columns):
        x,y=c,1<<i
        while x:
            h=x.bit_length()-1
            if h not in p:p[h]=(x,y);break
            u,v=p[h];x^=u;y^=v
        if not x:N.append(y)
    return N


def reduce(p,u):
    """May stop at a free leading bit: enough for membership and extension."""
    while u:
        h=u.bit_length()-1
        if h not in p:break
        u^=p[h]
    return u


def lowwords(a):return sum((x&1)<<j for j,x in enumerate(a))


def gencol(I,l,m,v):return v<<(l*48+m*16)


def gauge(term_masks):
    # Near-identity termwise units; relevant only at the given binary point.
    G=[]
    for l,row in enumerate(term_masks):
        for a,b in [(0,1),(0,2)]:G.append(gencol(None,l,a,row[a])^gencol(None,l,b,row[b]))
    # Shared-index basis changes P = I + 2 E_(r,c), P^{-1} in the next axis.
    for m in range(3):
        nextm=(m+1)%3
        for i in range(4):
            for j in range(4):
                k=0
                for l,f in enumerate(term_masks):
                    for d in range(4):
                        if f[m]>>(4*d+i)&1:k^=gencol(None,l,m,1<<(4*d+j))
                        if f[nextm]>>(4*j+d)&1:k^=gencol(None,l,nextm,1<<(4*i+d))
                G.append(k)
    return G


def decode(v,n):return [tuple((v>>(48*l+16*m))&65535 for m in range(3)) for l in range(n)]


def pair(v,w,terms2,shape):
    k=0
    for a,b,t in zip(v,w,terms2):
        if a==(0,0,0) or b==(0,0,0):continue
        for i,j,z in ((0,1,2),(0,2,1),(1,2,0)):
            if a[i] and b[j]:
                p=[0,0,0];p[i]=a[i];p[j]=b[j];p[z]=t[z];k^=rank1(*p,shape)
            if b[i] and a[j]:
                p=[0,0,0];p[i]=b[i];p[j]=a[j];p[z]=t[z];k^=rank1(*p,shape)
    return k


def mod8_residual(x,T):
    # Compute only mod 8 via sparse support and actual factors in the residue ring.
    y=[0]*4096
    for a,b,c in x:
        A=[(i,u&7) for i,u in enumerate(a) if u&7]
        B=[(j,v&7) for j,v in enumerate(b) if v&7]
        C=[(k,w&7) for k,w in enumerate(c) if w&7]
        for i,u in A:
            for j,v in B:
                for k,w in C:y[256*i+16*j+k]+=u*v*w
    assert all((u-v)%4==0 for u,v in zip(y,T))
    return sum(1<<j for j,(u,v) in enumerate(zip(y,T)) if ((u-v)//4)%2)


def toggle(terms,v):return [[[x+2*((v>>(48*l+16*m+j))&1) for j,x in enumerate(f)] for m,f in enumerate(row)] for l,row in enumerate(terms)]


def solve_family(terms,filebase='at50_displayed',mode='exact'):
    _,T=full_tensors(terms);s=(16,16,16);n=len(terms)
    base=mod8_residual(terms,T);terms2=[tuple(lowwords(f) for f in t) for t in terms]
    J=list(jacobian(terms2,s));Q=BinaryQuotient.build(J,4096,base);K=kernel(J)
    G=gauge(terms2)
    for g in G:assert xor_words(J[i] for i in bits(g))==0
    span=basis(G);gdim=len(span);C=[]
    for v in K:
        r=reduce(span,v)
        if r:span[r.bit_length()-1]=r;C.append(r)
    V=[decode(c,n) for c in C]
    print(f'jac={len(Q.basis)} kernel={len(K)} gauge={gdim} quotient_params={len(C)} mode={mode}',flush=True)
    lin=[Q.project(mod8_residual(toggle(terms,c),T)^base) for c in C]
    ranges=list(lin)
    if mode=='exact':
        for i,v in enumerate(V):
            for j in range(i):
                q=Q.project(pair(v,V[j],terms2,s));ranges.append(q)
                if j==i-1 and i<=8:
                    assert q==Q.project(mod8_residual(toggle(terms,C[i]^C[j]),T)^base)^lin[i]^lin[j]
    elif mode=='local_relax':
        for l,t in enumerate(terms2):
            B=[list(basis(x[l][m] for x in V).values()) for m in range(3)]
            for i,j,k in ((0,1,2),(0,2,1),(1,2,0)):
                for x in B[i]:
                    for y in B[j]:
                        z=[0,0,0];z[i]=x;z[j]=y;z[k]=t[k]
                        ranges.append(Q.project(rank1(*z,s)))
    else:raise ValueError(mode)
    W=BinaryQuotient.build(ranges,len(Q.free),Q.target)
    re={'jac_rank':len(Q.basis),'kernel_dim':len(K),'gauge_dim':gdim,'param_dim':len(C),
        'coefficient_count':len(ranges),'coefficient_rank':len(W.basis),'base_residual_weight':base.bit_count(),
        'mode':mode,'obstructed':bool(W.target),'base_kernel':list(map(hex,C))}
    if W.target:
        k=next(bits(W.target));u=W.lift_dual(1<<k);z=Q.lift_dual(u)
        assert (z&base).bit_count()%2==1
        assert all(not ((z&j).bit_count()%2) for j in J)
        assert all(not ((u&r).bit_count()%2) for r in ranges)
        re.update({'dual_rows':list(bits(z)),'dual_weight':z.bit_count()})
    else:
        sol=solve(system(ranges),Q.target);assert sol is not None
        re['relaxed_monomials_solution_weight']=sol.bit_count()
    Path(filebase+'_mod8_family_'+mode+'.json').write_text(json.dumps(re,indent=2)+'\n')
    print({k:v for k,v in re.items() if not isinstance(v,list)},flush=True)

if __name__=='__main__':
    x=completed()[0];kind=argv[1] if len(argv)>1 else 'exact'
    solve_family(x,mode=kind)
