#!/usr/bin/env python3
"""Degree 1 and 2 cyclic integral-contraction obstructions for public rank-48 schemes."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import itertools,bz2,json,re
from math import gcd,lcm,prod
from hashlib import sha256
D=Path(__file__).resolve().parent
def read_sms(p):
    X=[line.split() for line in p.read_text().splitlines() if line.strip() and not line.startswith('#')]
    m,n=map(int,X[0][:2]);assert X[0][2]=='R'
    Z=[[F(0)]*n for _ in range(m)];seen=set()
    assert X[-1]==['0','0','0']
    for i,j,z in X[1:-1]:
        a,b=int(i)-1,int(j)-1;assert 0<=a<m and 0<=b<n and (a,b) not in seen;seen.add((a,b));Z[a][b]=F(z)
    return Z
def transpose(A):
    return [A[4*j+i] for i in range(4) for j in range(4)]
def counts(T):
    A=[F(0)]*4096
    for a,b,c in T:
        s=[[(i,x) for i,x in enumerate(l) if x] for l in (a,b,c)]
        for (i,u),(j,v),(k,w) in itertools.product(*s):A[256*i+16*j+k]+=u*v*w
    return A
def signature(T):
    R=Counter()
    for a,b,c in T:
        d=1
        for f in (a,b,c):
            l=lcm(*(x.denominator for x in f));r=[int(l*x) for x in f];d*=F(gcd(*r),l)
        R[str(d.denominator)]+=1
    return dict(sorted(R.items()))
def trace3(A,B,C):
    return sum(A[4*i+j]*B[4*j+k]*C[4*k+i] for i,j,k in itertools.product(range(4),repeat=3))
def trace6(W):
    Y=[F(int(i==j)) for i,j in itertools.product(range(4),repeat=2)]
    for V in W:Y=[sum(Y[4*i+k]*V[4*k+j] for k in range(4)) for i,j in itertools.product(range(4),repeat=2)]
    return sum(Y[5*i] for i in range(4))
def witness(T):
    for i,row in enumerate(T):
        x=trace3(*row)
        if x.denominator!=1:return {'degree':1,'term_ids':[i],'contraction':'tr(A_i B_i C_i)','value':str(x),'cycles':[[[0,i],[1,i],[2,i]]]}
    # Any one of these integer index contractions is a sound certificate.
    for i,j in itertools.combinations_with_replacement(range(len(T)),2):
        for k in range(3):
            u=[j if m==k else i for m in range(3)]
            v=[i if m==k else j for m in range(3)]
            A=trace3(*[T[t][m] for m,t in enumerate(u)])
            B=trace3(*[T[t][m] for m,t in enumerate(v)])
            q=A*B
            if q.denominator!=1:return {'degree':2,'term_ids':[i,j],'contraction':'product of two cyclic traces','value':str(q),'cycles':[list(enumerate(u)),list(enumerate(v))],'trace_values':[str(A),str(B)]}
        X=[T[i][0],T[i][1],T[i][2],T[j][0],T[j][1],T[j][2]]
        q=trace6(X)
        if q.denominator!=1:return {'degree':2,'term_ids':[i,j],'contraction':'tr(A_i B_i C_i A_j B_j C_j)','value':str(q),'cycles':[[(0,i),(1,i),(2,i),(0,j),(1,j),(2,j)]]}
    return {'verified_obstruction':False}
def target():
    return [F(int(i%4==j//4 and j%4==k//4 and k%4==i//4)) for i,j,k in itertools.product(range(16),repeat=3)]
Q=target()
def audit(S,name,sha):
    C=counts(S)
    if C!=Q:
        n=sum(x!=y for x,y in zip(C,Q))
        return {'variant':name,'standard_brent_verified':False,'mismatches_candidate_convention':n,'source_sha256':sha}
    w=witness(S)
    return {'variant':name,'standard_brent_verified':True,'exact_equations':len(C),'primitive_term_denominators':signature(S),'source_sha256':sha,'obstruction':w}
if __name__=='__main__':
    records=[]
    for A in sorted(D.glob('4x4x4_48*_L.sms')):
        root=A.name[:-6];B=D/(root+'_R.sms');C=D/(root+'_P.sms')
        if not (B.exists() and C.exists()):continue
        L,R,P=map(read_sms,[A,B,C])
        ds=[(len(v),len(v[0])) for v in (L,R,P)]
        if ds != [(48,16),(48,16),(16,48)]:
            W={'variant':root,'standard_brent_verified':False,'shape':ds,'source_sha256':{p.name:sha256(p.read_bytes()).hexdigest() for p in (A,B,C)}}
            records.append(W);print(root,W,flush=True);continue
        TR=[[L[i],R[i],transpose([P[j][i] for j in range(16)])] for i in range(48)]
        W=audit(TR,root,{p.name:sha256(p.read_bytes()).hexdigest() for p in (A,B,C)})
        if not W['standard_brent_verified']:
            T2=[[a,b,transpose(c)] for a,b,c in TR]
            W2=audit(T2,root,W['source_sha256'])
            if W2['standard_brent_verified']:W=W2;W['untransposed_postcondition']=True
        records.append(W);print(root,W.get('obstruction',W.get('mismatches_candidate_convention')),flush=True)
    file=D/'lille_4x4x4_tensor.mpl.bz2'
    x=bz2.decompress(file.read_bytes()).decode();x=x.split('Tensor:=TriadSet([',1)[1]
    matches=re.findall(r'Matrix\(4,\s*4,\s*\[\[([\s0-9,\[\]/-]+)\]\]\)',x)
    M=[[F(v) for v in re.findall(r'-?\d+(?:/\d+)?',r)] for r in matches[:144]]
    assert len(M)==144 and all(len(a)==16 for a in M)
    A=[M[i:i+3] for i in range(0,144,3)];sha={file.name:sha256(file.read_bytes()).hexdigest()}
    W=audit(A,'Lille reference tensor',sha)
    if not W['standard_brent_verified']:
        W=audit([[a,b,transpose(c)] for a,b,c in A],'Lille reference tensor',sha)
    records.append(W);print(W,flush=True)
    (D/'rank48_isotopy_certificates.json').write_text(json.dumps(records,indent=2)+'\n')
    print('summary',Counter((r['standard_brent_verified'],r.get('obstruction',{}).get('degree')) for r in records))
