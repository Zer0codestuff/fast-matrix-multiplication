#!/usr/bin/env python3
"""Exact 2-adic lifting/certificates for the hard-five/hard-six integer charts."""
from pathlib import Path
from itertools import product
from random import Random
import argparse,json
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
def bits(x):
    while x:
        v=x&-x;yield v.bit_length()-1;x^=v
def evaluate(T,n=11):
    Q=[0]*(n**3)
    for a,b,c in T:
        for i,j,k in product([i for i,v in enumerate(a) if v],[i for i,v in enumerate(b) if v],[i for i,v in enumerate(c) if v]):
            Q[(i*n+j)*n+k]+=a[i]*b[j]*c[k]
    return Q
def columns(T,n=11):
    inds=[];lo=[];hi=[]
    for h,t in enumerate(T):
        for m in range(3):
            a,b=(m+1)%3,(m+2)%3
            for i in range(n):
                x=y=0
                for j,k in product(range(n),repeat=2):
                    v=t[a][j]*t[b][k]&3
                    if not v:continue
                    p=[0]*3;p[m]=i;p[a]=j;p[b]=k;l=(p[0]*n+p[1])*n+p[2]
                    x|=(v&1)<<l;y|=(v>>1)<<l
                inds.append((h,m,i));lo.append(x);hi.append(y)
    return inds,lo,hi
def build(cols):
    A={};ker=[]
    for i,c in enumerate(cols):
        w=1<<i
        while c:
            j=c.bit_length()-1
            if j not in A:A[j]=(c,w);break
            x,y=A[j];c^=x;w^=y
        else:ker.append(w)
    return A,ker
def solve(A,cols,v):
    y=v;w=0
    for j in sorted(A,reverse=True):
        if y>>j&1:a,b=A[j];y^=a;w^=b
    if y:
        q=y&-y
        for j in sorted(A):
            if (q&A[j][0]).bit_count()%2:q^=1<<j
        assert (q&v).bit_count()%2 and all(not(q&a).bit_count()%2 for a in cols)
        return None,q
    assert xor(cols[j] for j in bits(w))==v
    return w,None
def xor(t):
    x=0
    for y in t:x^=y
    return x
def add2(l,h,K):
    a=b=0
    for j in bits(K):
        b^=h[j]^(a&l[j]);a^=l[j]
    return a,b
def adjust(T,I,val,scale):
    for j in bits(val):
        h,m,k=I[j];T[h][m][k]+=scale
def balanced(T,m):
    for t in T:
        for f in t:
            for j,x in enumerate(f):f[j]=(x+m//2)%m-m//2
def main(args):
    if args.ambient:
        from audit_integrality import target
        assert args.input and not args.six
        n=16;Q=target();F={'released':None,'mod2_binary_chart_to_saturated_chart_columns':[[1<<j for j in range(16)] for _ in range(3)]}
    else:
        F=json.loads((D/(N+('_release6' if args.six else '_release5')+'_hard_integral_chart.json')).read_text());Q=F['exact_integral_tensor'];n=11
    if args.input:
        U=json.loads(Path(args.input).read_text())
        if 'candidates' in U:
            assert U['candidates']
            U=U['candidates'][args.candidate]
        U=U.get('factors_mod4') or U.get('terms_mod2') or U.get('terms') or U.get('factors')
        assert U
        if isinstance(U[0][0],int): # masks in the original binary chart
            X=F['mod2_binary_chart_to_saturated_chart_columns']
            T=[]
            for t in U:T.append([[int(z>>j&1) for j in range(n)] for z in [xor(X[m][j] for j in bits(t[m])) for m in range(3)]])
        else:T=[[list(f) for f in t] for t in U]
    else:T=[[[v&((1<<args.start)-1) for v in f] for f in t] for t in F['seed22_factors']]
    assert all(len(t)==3 and all(len(f)==n for f in t) for t in T)
    H=[];rand=Random(args.seed)
    for k in range(args.start,args.limit+1):
        m=1<<k;P=evaluate(T,n);e=[x-y for x,y in zip(Q,P)]
        assert all(not x%m for x in e),(k,sum(x%m!=0 for x in e))
        if not any(e):
            print('VERIFIED EXACT INTEGER',len(T),'products exponent',k,flush=True)
            out={'result':'verified integral','rank':len(T),'factors':T,'steps':H,'chart':F['released'],'shape':[n]*3,'equations':len(Q)}
            break
        if k==args.limit:
            out={'result':'lifted to bound only','rank':len(T),'factors':T,'modulus':m,'steps':H,'chart':F['released'],'shape':[n]*3,'equations':len(Q)}
            break
        I,lo,hi=columns(T,n);L,K=build(lo);rhs=sum(((x//m)&1)<<i for i,x in enumerate(e));v,d=solve(L,lo,rhs);look=False
        if v is None and k>=3 and args.lookback:
            W=[]
            for w in K:
                a,b=add2(lo,hi,w);assert a==0;W.append(b)
            A,_=build(lo+W);v,d=solve(A,lo+W,rhs);look=True
        H.append({'from_exponent':k,'jacobian_rank':len(L),'kernel_dim':len(K),'lookback':look,'compatible':v is not None})
        print('from',m,'jacobian rank',len(L),'kernel',len(K),'lookback',look,'compatible',v is not None,flush=True)
        if v is None:
            out={'result':'inconsistent fixed residue class','rank':len(T),'base_modulus':m//2 if look else m,'checked_next_modulus':2*m,'dual_parity_equation_indices':list(bits(d)),'factors':T,'steps':H,'chart':F['released'],'shape':[n]*3,'equations':len(Q)}
            break
        for j in bits(v>>len(I)):adjust(T,I,K[j],m//2)
        adjust(T,I,v&((1<<len(I))-1),m)
        if args.random:
            for w in rand.sample(K,min(args.random,len(K))):adjust(T,I,w,m)
        balanced(T,m*2)
    (D/(args.tag+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('status',out['result'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--tag',default='release5_integer_lift');p.add_argument('--six',action='store_true');p.add_argument('--ambient',action='store_true');p.add_argument('--candidate',type=int,default=0);p.add_argument('--input');p.add_argument('--start',type=int,default=1);p.add_argument('--limit',type=int,default=8);p.add_argument('--seed',type=int,default=201);p.add_argument('--lookback',action='store_true');p.add_argument('--random',type=int,default=0);main(p.parse_args())
