#!/usr/bin/env python3
# Exact elementary-divisor valuation spine replay; no finite extrapolation.
import random, json, math
from itertools import product

def intrinsic_exponent(d, f, lo,hi):
    return min(f[s]+max(0,d-s) for s in range(lo,hi+1))

def reachable(a,b,f,lo,hi):
    R=set(range(a,b+1)); prev=None
    while prev!=R:
        prev=set(R)
        for d in list(R):
            if d<hi and f[d+1]-f[d]==1:R.add(d+1)
            if d>lo and f[d]-f[d-1]==0:R.add(d-1)
    return R

def residues(src,dst,A,f,p):
    # A[row][col] = exponent and leading nonzero coefficient (or zero)
    L=[];Lp=[];M=[];checks=0
    for e,row in zip(dst,A):
        l=[];lp=[];m=[]
        for d,(nu,c) in zip(src,row):
            assert nu>=max(0,e-d)
            z=nu+f[d]-f[e];assert z>=0
            a=c%p if nu==0 else 0; b=c%p if nu+d-e==0 else 0; v=c%p if z==0 else 0
            if v and e>d:assert all(f[i+1]-f[i]==1 for i in range(d,e))
            if v and e<d:assert all(f[i+1]-f[i]==0 for i in range(e,d))
            l.append(a);lp.append(b);m.append(v);checks+=1
        L.append(l);Lp.append(lp);M.append(m)
    return L,Lp,M,checks

def check_intervals(src,dst,l,lp,m,f,lo,hi):
    count=0
    for a in range(lo,hi+1):
        for b in range(a,hi+1):
            flat=f[a]==f[b];slope=f[b]-f[a]==b-a
            if not (flat or slope):continue
            R=reachable(a,b,f,lo,hi);I=set(range(a,b+1));Q=R-I
            for i,e in enumerate(dst):
                for j,d in enumerate(src):
                    if d in R and e not in R:assert m[i][j]==0
                    if d in Q and e not in Q:assert m[i][j]==0
                    if d in I and e in I:
                        if flat:assert m[i][j]==l[i][j]
                        if slope:assert m[i][j]==lp[i][j]
                    count+=1
    return count

def partition(A,B):
    t=len((A+B)[0]);cuts=[];prev=None
    for j in range(t):
        s=tuple(a[j]<b[j] for a in A for b in B)
        if prev is not None and s!=prev:cuts.append(j)
        prev=s
    assert len(cuts)<=len(A)*len(B)
    return list(zip([0]+cuts,cuts+[t]))

def construct_f(A,B,i,j,lo,hi):
    z={}
    for X,w in ((A,0),(B,1)):
        for a in X:
            low=min(a[i:j]);high=max(a[i:j]);
            for k in range(low,high):
                assert k not in z or z[k]==w;z[k]=w
    for a in A:
        for b in B:
            l,h=min(a[i:j]),max(a[i:j]);u,v=min(b[i:j]),max(b[i:j]);assert h<=u or v<=l
    f={lo:0}
    for k in range(lo,hi):f[k+1]=f[k]+z.get(k,0)
    return f

def dv(M,u,v,p):return sum(x*y*z for x,row in zip(v,M) for y,z in zip(row,u))%p

def tests_one_arrow(q,r,p,src,dst,allA,stat):
    allv=[x for x in product(range(p),repeat=q) if any(x)];lo=min(src+dst);hi=max(src+dst);base={k:0 for k in range(lo,hi+1)}
    L=[];Lp=[]
    for A in allA:
        l,lp,m,c=residues(src,dst,A,base,p);L.append(l);Lp.append(lp)
    carried=[]
    # each label can be a subquotient on the one-arrow segment iff rank-one
    # endpoint test for that label in the respective residue exists
    for a in range(r):
        found=None
        for side,Ms in enumerate((L,Lp)):
            for u in allv:
                for v in allv:
                    if all(dv(M,u,v,p)==int(b==a) for b,M in enumerate(Ms)):
                        if side==0: d0=max(d for d,x in zip(src,u) if x);d1=min(d for d,x in zip(dst,v) if x);assert d0>=d1
                        else:d0=min(d for d,x in zip(src,u) if x);d1=max(d for d,x in zip(dst,v) if x);assert d0<=d1
                        found=(side,(d0,d1),u,v);break
                if found:break
            if found:break
        if found is None:return
        carried.append(found)
    if len({s for s,*_ in carried})<2:return
    aa=[d for s,d,u,v in carried if s==0];bb=[d for s,d,u,v in carried if s==1]
    stat['mixed_short_paths']+=1
    for i,j in partition(aa,bb):
        f=construct_f(aa,bb,i,j,lo,hi)
        if j-i==1:continue
        stat['merged_short_paths']+=1
        for a,(side,d,u,v) in enumerate(carried):
            x,y=min(d),max(d)
            uu=[x_ if x<=k<=y else 0 for k,x_ in zip(src,u)];vv=[x_ if x<=k<=y else 0 for k,x_ in zip(dst,v)]
            for b,A in enumerate(allA):
                l,lp,m,c=residues(src,dst,A,f,p)
                assert dv(m,uu,vv,p)==int(a==b) # removed degrees cannot contribute in the relevant original quotient


def genuine_border_triangle(p):
    # Exactly 3 diagonal entries and a single order-6 mixed ghost, integer Laurent.
    triples=[(1,0,0),(0,1,0),(0,0,1)];r=3;q=2
    A=[]
    for i,j in [(0,1),(1,2),(2,0)]:
        A.append([(x[i],x[j],2-3*(x[i]+x[j])) for x in triples])
    def mul(X,Y):
        if X is None or Y is None or X[1]!=Y[0]:return None
        return X[0],Y[1],X[2]+Y[2]
    def tr(X):return None if X is None or X[0]!=X[1] else X[2]
    ghost=0
    for a,b,c in product(range(r),repeat=3):
        e=tr(mul(mul(A[0][a],A[1][b]),A[2][c]));
        assert (e==0)==(a==b==c)
        if e is not None and e!=0:assert e==6;ghost+=1
    assert ghost==1
    # R-spans of prefix matrices in coordinate descriptions: min exponent per unit.
    prefixes=[A[0],[mul(x,y) for x in A[0] for y in A[1]]]
    suffix=[ [mul(x,y) for x,y in zip(A[1],A[2])], A[2] ]
    basis=[]; proj=[];dims=[];coord_flags=[]
    for j in range(2):
        dd={}
        for x in prefixes[j]:
            if x is None:continue
            cell=x[:2];dd[cell]=min(dd.get(cell,x[2]),x[2])
        bb=[(i,k,e) for (i,k),e in sorted(dd.items())];basis.append(bb)
        PP=[]
        for x in bb:
            vals=[]
            for y in suffix[j]:
                e=tr(mul(x,y));assert e is None or e>=0;vals.append(int(e==0))
            PP.append(vals)
        assert all(sum(x)<=1 for x in PP)
        assert {k for x in PP for k,y in enumerate(x) if y}==set(range(r))
        proj.append(PP)
        H=[{k for x,v in zip(bb,PP) if x[0]<h for k,y in enumerate(v) if y} for h in range(q+1)]
        dims.append([len(s) for s in H]);coord_flags.append(H)
    arr=0
    for u,x in enumerate(basis[0]):
        for b,y in enumerate(A[1]):
            out=mul(x,y);got=[0]*r
            if out is not None:
                z=next(i for i,v in enumerate(basis[1]) if v[:2]==out[:2]);e=out[2]-basis[1][z][2];assert e>=0
                if e==0:got=proj[1][z]
            assert got==[z*int(k==b) for k,z in enumerate(proj[0][u])];arr+=1
    assert all(a<=b for a,b in zip(coord_flags[0],coord_flags[1]))
    return {'ordered_coefficients':r**3,'ghost_positive_order':6,'copy_flags':dims,'residue_transitions':arr}

def main():
    rng=random.Random(38491);st={'random_arrows':0,'intrinsic_exponents':0,'orientation_entries':0,'interval_entries':0,'slope_segments':0,'monotone_labels':0,'mixed_short_paths':0,'merged_short_paths':0}
    for p in (2,3,5,7):
        for _ in range(250):
            n=rng.randrange(2,7);src=[rng.randrange(-5,6) for i in range(n)];dst=[rng.randrange(-5,6) for i in range(n)];lo=min(src+dst);hi=max(src+dst)
            f={lo:rng.randrange(-3,4)}
            for k in range(lo,hi):f[k+1]=f[k]+rng.randrange(2)
            for d in src+dst:assert intrinsic_exponent(d,f,lo,hi)==f[d];st['intrinsic_exponents']+=1
            A=[[(max(0,e-d)+rng.choice((0,0,1,2)),rng.randrange(p)) for d in src] for e in dst]
            l,lp,m,c=residues(src,dst,A,f,p);st['orientation_entries']+=c;st['interval_entries']+=check_intervals(src,dst,l,lp,m,f,lo,hi);st['random_arrows']+=1
        for _ in range(80):
            n=rng.randrange(3,8);t=rng.randrange(2,13);na=rng.randrange(1,n)
            d=[]
            for a in range(n):d.append(sorted([rng.randrange(-10,11) for _ in range(t)],reverse=a<na))
            # each label independently has a pure persistent residue path in its lattice
            lo=min(map(min,d));hi=max(map(max,d));st['monotone_labels']+=n
            A=d[:na];B=d[na:]
            for i,j in partition(A,B):
                f=construct_f(A,B,i,j,lo,hi);st['slope_segments']+=1
                for v in range(i,j-1):
                    src=[x[v] for x in d];dst=[x[v+1] for x in d]
                    for b in range(n):
                        M=[[(max(0,e-d_)+1,rng.randrange(p)) for d_ in src] for e in dst]
                        M[b][b]=(0 if b<na else dst[b]-src[b],1)
                        l,lp,m,c=residues(src,dst,M,f,p)
                        for a in range(n):
                            # designated diagonal survives on its required interval
                            assert m[a][a]==int(a==b)
                        st['orientation_entries']+=c
    # brute actual q=2,r=3 morphism examples on one-arrow segments via separate reductions
    for _ in range(500):
        p=2;q=2;r=3;src=[rng.randrange(-2,3) for h in range(q)];dst=[rng.randrange(-2,3) for h in range(q)]
        allA=[ [[(max(0,e-d)+rng.randrange(2),rng.randrange(p)) for d in src] for e in dst] for b in range(r)]
        tests_one_arrow(q,r,p,src,dst,allA,st)
    # concrete exact comparisons against even the factorial lower barrier for old method
    bounds={};F=[0,1];G=[0,1]
    for r in range(2,102):
        a=r//2;b=r-a;F.append((a*b+1)*(F[a]+F[b]-1));G.append((4*a*b+1)*(G[a]+G[b]-1))
    for q in (4,8,13,16,24,32,64,100):
        r=q+1;h=min(2**r-r-1,G[r]);b=q*q*F[r]*h+2;g=math.factorial(r)
        bounds[str(q)]={'new_onset':str(b),'F':str(F[r]),'G':str(G[r]),'factorial_g':str(g),'old_degree_r_failure_below_g':b<g}
    print(json.dumps({'counts':st,'genuine_border_fixture':{str(p):genuine_border_triangle(p) for p in (2,3,5,7)},'exact_bound_comparison':bounds},sort_keys=True,indent=2))
if __name__=='__main__':main()
