#!/usr/bin/env python3
"""All-mode simultaneous rank condition on one shared old-coefficient lift."""
from local_outer_joint_mod4 import *

def solve(S,R,J,cap):
    X=affine(S,R,J)
    if X is None:return {'blocked':'exterior-two'}
    IX=set(bits(J));rr,T,D,F,E1=X
    Tables=[];masks=[];sizes=[]
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3;d=16-rr[m];K0=rr[a]*rr[b]
        def mat(a0,b0):return sum(b0<<(rr[b]*j) for j in bits(a0))
        L=system_cols(xor_words(mat(T[i][a],T[i][b]) for i in IX if T[i][m]>>k&1) for k in range(rr[m]))
        assert len(L)==rr[m];piv=sorted(L,reverse=True)
        def reduce(x):
            for j in piv:
                if x>>j&1:x^=L[j]
            return x
        M=[]
        for k in range(rr[m],16):
            p=[]
            for j,l in product(range(rr[a]),range(rr[b])):
                Q=[0]*3;Q[a]=j;Q[b]=l;Q[m]=k
                p.append((Q[0]*16+Q[1])*16+Q[2])
            M.append(tuple(p))
        def unpack(x):
            return tuple(reduce(sum(((x>>h)&1)<<i for i,h in enumerate(L))) for L in M)
        F0=unpack(F);D0=[unpack(x) for x in D]
        Tables.append((d,K0,F0,D0))
    rankN=len(D);L=rankN+1;mask=(1<<L)-1;rhs=1<<(L-1)
    def push(E,zz,K0):
        E=E.copy()
        for i in range(K0):
            x=zz&mask;zz>>=L
            while x and x!=rhs:
                h=(x^rhs if x&rhs else x).bit_length()-1;y=E.get(h)
                if y is None:E[h]=x;break
                x^=y
            if x==rhs:return None
        return E
    for m,(d,K0,F0,D0) in enumerate(Tables):
        P=[sum((sum(((t[i]>>j)&1)<<v for v,t in enumerate(D0))|(((F0[i]>>j)&1)<<rankN))<<(j*L) for j in range(K0)) for i in range(d)]
        V=[0]*(1<<d);good={0}
        for z in range(1,len(V)):
            k=z&-z;V[z]=V[z^k]^P[k.bit_length()-1]
            if push({},V[z],K0) is not None:good.add(z)
        masks.append(good);sizes.append(len(good));Tables[m]=(d,K0,V)
    order=sorted(range(3),key=lambda j:sizes[j]/len(Tables[j][2]))
    total=[0,0];why=[0]*3
    K=6 # d-(10-r_m)
    def visit(E,level,B,prior,low):
        if level==3:return True
        m=order[level]
        if len(B)==1<<K:
            why[level]+=1
            return visit(E,level+1,{0},0,0)
        if total[0]>=cap:return None
        d,K0,V=Tables[m];k=len(B).bit_length()-1
        for r in range(low,d-K+k+1):
            for z in range(1<<r,1<<(r+1)):
                if z&prior or z not in masks[m]:continue
                N={u^z for u in B}
                if not N<=masks[m]:continue
                total[0]+=1
                if total[0]>cap:return None
                A=push(E,V[z],K0)
                if A is None:continue
                total[1]+=1
                u=visit(A,level,B|N,prior|(1<<r),r+1)
                if u is not False:return u
        return False
    ans=visit({},0,{0},0,0)
    return {'blocked':'three-kernel-impossible' if ans is False else False,'timeout':ans is None,'individual_sizes':sizes,'nodes':total,'admitted_by_level':why,'order':order}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file');p.add_argument('--samples',type=int,default=10);p.add_argument('--seed',type=int,default=788);p.add_argument('--cap',type=int,default=30000)
    args=p.parse_args()
    Q=json.loads((H/args.file).read_text());J=Q.get('remaining',Q.get('not_blocked'))
    rng=Random(args.seed);J=rng.sample(J,min(args.samples,len(J)));S=read('AT47');R=residual(S,shape,goal);t0=time.monotonic()
    ans=[]
    for i,k in enumerate(J):
        o=solve(S,R,k,args.cap);ans.append({'mask':k,**o})
        print(i+1,k,o,'elapsed',round(time.monotonic()-t0,1),flush=True)
    (H/f'local_outer_three_kernels_mod4_{args.samples}_{args.seed}_{args.cap}.json').write_text(json.dumps(ans,separators=(',',':'))+chr(10))
