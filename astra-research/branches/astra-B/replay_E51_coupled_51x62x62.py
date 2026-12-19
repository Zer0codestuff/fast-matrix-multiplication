"""Hierarchical exact certificate: same nonuniform Strassen palette, two certified leaves."""
from pathlib import Path
from fractions import Fraction
from itertools import product
from collections import defaultdict
from random import Random
import hashlib,gzip,json,time
from install_E51_column_aggregate import load,read
HERE=Path(__file__).resolve().parent
P=65521
# Coordinates [11,12,21,22] of A,B,C. P1 through P7.
RULES=(
    ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
    ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
    ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
    ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
    ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
    ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
    ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
)
NAMES={26:'26x31x31_m12366_Q_B-E51-synthetic-C-ghost-3-final-structured',
       25:'25x31x31_m12223_Q_B-E51-synthetic-C-ghost-3-final-structured'}

def outer_certificate():
    Q=defaultdict(int)
    for A,B,C in RULES:
        for i,j,k in product(range(4),repeat=3):Q[i,j,k]+=A[i]*B[j]*C[k]
    R={(2*i+j,2*j+k,2*i+k):1 for i,j,k in product(range(2),repeat=3)}
    assert {q:z for q,z in Q.items()if z}==R
    sr=[26,25]
    pruning=[min(max(sr[i//2]for i,u in enumerate(A)if u),max(sr[i//2]for i,u in enumerate(C)if u))for A,B,C in RULES]
    assert pruning==[26,25,26,25,26,25,26]
    return dict(blocked_rhs=R,coefficients_checked=len(Q),nonzero=len(R),row_partition=sr,inner_partition=[31,31],column_partition=[31,31],leaf_rows=pruning)

def archive(a):
    s=NAMES[a]
    data=json.loads((HERE/(s+'-certificate.json')).read_text());cert=json.loads((HERE/(s+'.verify.log')).read_text())
    assert cert['shape']==[a,31,31] and cert['violations']==0 and cert['block_trials']==3
    h=hashlib.sha256();terms=[]
    with gzip.open(HERE/(s+'.txt.gz'),'rb')as f:
        hdr=f.readline();h.update(hdr);H=hdr.split();assert H[0]==b'FMMQ1' and list(map(int,H[1:4]))==[a,31,31]
        assert int(H[4])==cert['rank']==data['rank']
        for line in f:
            h.update(line);w,forms=read(line);v=w.numerator*pow(w.denominator,-1,P)%P;terms.append((v,forms))
    assert h.hexdigest()==data['sha256_uncompressed'] and len(terms)==data['rank']
    return terms,dict(name=s,rank=data['rank'],linear=data['linear'],shape=cert['shape'],sha=h.hexdigest(),exact_equations=cert['equations'],exact_block_trials=cert['block_trials'])

z=(0,0,0,0)
def mul(u,v):
    a,b,c,d=u;e,f,g,h=v;return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def section(M,rs,cs,signs,nrows,ncols):
    Y=[];offset=[0,rs[0]];co=[0,cs[0]]
    L=[(j//2,j%2,a)for j,a in enumerate(signs)if a]
    for i in range(nrows):
        for j in range(ncols):
            V=[0,0,0,0]
            for d,e,w in L:
                if i>=rs[d] or j>=cs[e]:continue
                q=M[i+offset[d]][j+co[e]]
                for k in range(4):V[k]+=w*q[k]
            Y.append(tuple(v%P for v in V))
    return Y

def leaf(a,T,X,Y):
    V=[[0,0,0,0]for _ in range(a*31)]
    def f(row,N):
        w=x=y=z=0
        for i,v in row:
            a,b,c,d=N[i];w+=v*a;x+=v*b;y+=v*c;z+=v*d
        return w%P,x%P,y%P,z%P
    for w,(A,B,C) in T:
        u,v,t,s=mul(f(A,X),f(B,Y));u=u*w%P;v=v*w%P;t=t*w%P;s=s*w%P
        for i,q in C:
            D=V[i];D[0]+=q*u;D[1]+=q*v;D[2]+=q*t;D[3]+=q*s
    return tuple(tuple(i%P for i in q)for q in V)

def winograd_certificate():
    A=((1,0,0,0),(0,1,0,0),(1,1,-1,-1),(0,0,0,1),(0,0,1,1),(-1,0,1,1),(1,0,-1,0))
    B=((1,0,0,0),(0,0,1,0),(0,0,0,1),(1,-1,-1,1),(-1,1,0,0),(1,-1,0,1),(0,-1,0,1))
    C=((1,1,1,1),(1,0,0,0),(0,1,0,0),(0,0,-1,0),(0,1,0,1),(0,1,1,1),(0,0,1,1))
    T=defaultdict(int);rows=[26,25]
    for a,b,c in zip(A,B,C,strict=True):
        for i,j,k in product(range(4),repeat=3):T[i,j,k]+=a[i]*b[j]*c[k]
    assert {q:z for q,z in T.items()if z}=={(2*i+j,2*j+k,2*i+k):1 for i,j,k in product(range(2),repeat=3)}
    dims=[min(max(rows[i//2]for i,u in enumerate(a)if u),max(rows[i//2]for i,u in enumerate(c)if u))for a,c in zip(A,C,strict=True)]
    assert dims==[26,26,26,25,25,26,25]
    return dict(leaf_rows=dims,outer_signs=tuple(zip(A,B,C)),coefficients_checked=len(T))

def winograd_dense(X,Y,T,expected):
    n=31;b=26;a=25
    A,B=[section(X,[b,a],[n,n],tuple(1 if i==j else 0 for i in range(4)),[b,b,a,a][j],n)for j in range(4)],[section(Y,[n,n],[n,n],tuple(1 if i==j else 0 for i in range(4)),n,n)for j in range(4)]
    counts=[]
    def add(u,v,sign=1,dim=None):
        dim=max(len(u),len(v)) if dim is None else n*dim
        counts[-1]+=min(dim,len(u),len(v));Z=[]
        for i in range(dim):
            x=u[i]if i<len(u)else z;y=v[i]if i<len(v)else z
            Z.append(tuple((l+sign*r)%P for l,r in zip(x,y,strict=True)))
        return Z
    counts.append(0)
    S1=add(A[2],A[3]);S2=add(S1,A[0],-1);S3=add(A[0],A[2],-1,a);S4=add(A[1],S2,-1)
    counts.append(0)
    T1=add(B[1],B[0],-1);T2=add(B[3],T1,-1);T3=add(B[3],B[1],-1);T4=add(T2,B[2],-1)
    dims=[b,b,b,a,a,b,a]
    spec=[(A[0],B[0]),(A[1],B[2]),(S4,B[3]),(A[3],T4),(S1,T1),(S2,T2),(S3,T3)]
    def lift(k,x,y):
        Z=leaf(k,T[k],x,y)
        return [Z[j*k+i]for i,j in product(range(k),range(n))]
    P0,P1,P2,P3,P4,P5,P6=(lift(k,x,y)for k,(x,y) in zip(dims,spec,strict=True))
    counts.append(0)
    U1=add(P0,P1);U2=add(P0,P5);U3=add(U2,P6,1,a);U4=add(U2,P4)
    U5=add(U4,P2);U6=add(U3,P3,-1);U7=add(U3,P4)
    assert counts==[3131,3844,5518],counts
    for A0,rr,jj in ((U1,0,0),(U5,0,31),(U6,b,0),(U7,b,31)):
        for t,Y0 in enumerate(A0):
            i,j=divmod(t,n)
            assert Y0==tuple(x%P for x in expected[i+rr][j+jj]),(rr,jj,i,j,Y0,expected[i+rr][j+jj])
    return dict(a_preprocess=counts[0],b_preprocess=counts[1],output_assembly=counts[2],total_outer_linear=sum(counts),plain_strassen_outer_linear=15004)

def main():
    start=time.monotonic();exact=outer_certificate();T={};L=[]
    for a in (26,25):
        T[a],l=archive(a);L.append(l)
    rank=sum(len(T[a])for a in exact['leaf_rows']);assert rank==86133
    hist=next(o for o in json.loads((HERE/'B-E51-COUPLED-AXCH-CLOSURE-cap64-wide-final.json').read_text())['results']if o[1]==[51,62,62]);assert hist==[122,[51,62,62],86255,rank]
    R=Random(519700+51);A=[[tuple(R.randrange(P)for _ in range(4))for _ in range(62)]for _ in range(51)];B=[[tuple(R.randrange(P)for _ in range(4))for _ in range(62)]for _ in range(62)]
    A[0][0]=(0,1,0,0);B[0][0]=(0,0,1,0);assert mul(A[0][0],B[0][0])!=mul(B[0][0],A[0][0])
    C=[[[0,0,0,0]for _ in range(62)]for _ in range(51)]
    for q,(ar,br,cr) in enumerate(RULES):
        a=exact['leaf_rows'][q];V=leaf(a,T[a],section(A,[26,25],[31,31],ar,a,31),section(B,[31,31],[31,31],br,31,31))
        for b,w in enumerate(cr):
            if not w:continue
            u,v=divmod(b,2);r=[26,25][u];hi=[0,26][u];hj=31*v
            for i,j in product(range(min(a,r)),range(31)):
                D=C[hi+i][hj+j];F=V[j*a+i]
                for k in range(4):D[k]+=w*F[k]
        print('exact-local leaves composed',q+1,'of',len(RULES),'sec',round(time.monotonic()-start,1),flush=True)
    for i,j in product(range(51),range(62)):
        V=[0,0,0,0]
        for k in range(62):
            X=mul(A[i][k],B[k][j])
            for t,z in enumerate(X):V[t]+=z
        assert tuple(x%P for x in V)==tuple(x%P for x in C[i][j]),(i,j)
    win=winograd_certificate();win.update(winograd_dense(A,B,T,C));ranks={q['shape'][0]:q['rank'] for q in L};assert sum(ranks[i]for i in win['leaf_rows'])==rank
    linear={q['shape'][0]:q['linear']for q in L};win['linear_with_leaves']=sum(linear[i]for i in win['leaf_rows'])+win['total_outer_linear']
    print('Winograd-mode exact block replay',win['total_outer_linear'],win['linear_with_leaves'],flush=True)
    del exact['blocked_rhs']
    rec=dict(shape=[51,62,62],rank=rank,matched_source_rank=hist[2],improvement=hist[0],outer_exact=exact,winograd=win,leaf_certificates=L,outer_signs=RULES,dense_block_prime=P,verified_dense_noncommuting_outputs=51*62,elapsed=time.monotonic()-start)
    (HERE/'B-E51-COMPOSITE-51x62x62-m86133.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main()
