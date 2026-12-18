#!/usr/bin/env python3
"""Exhaust exact bounded integer lifts of a full binary rank17 cell after factor scaling gauges."""
from residual_binary_rank_lift import *
from math import lcm
import os
def setup(name,path,anchor_choice=0):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());Y=D0['residual']
    R=json.loads(path.read_text());X=R['masks'];T=make_terms(X);J=jacobi(X)
    anchor=[]
    for i, t in enumerate(X):
        for m in (0,1):
            Q=list(bits(t[m]));j=Q[anchor_choice%len(Q)] if anchor_choice<0 else Q[0] if not anchor_choice else random.Random(anchor_choice+i*74+m).choice(Q)
            anchor.append(24*i+8*m+j)
    S=J.copy()
    for i in anchor:S[i]=0
    P,K=elim(S)
    PM,_=elim(J)
    assert len(P)==len(PM)
    F0=[x.bit_length()-1 for x in K if x.bit_length()-1 not in anchor]
    assert len(F0)==len(J)-len(anchor)-len(P)
    return D0,Y,X,T,P,F0,anchor
def scan(name,path,bound,maxbits,anchor_choice=0):
    R=D0,Y,X,T,P,F0,anchor=setup(name,path,anchor_choice)
    f0=[T[i//24][i//8%3][i%8] for i in F0]
    values=[sorted([i for i in range(-bound,bound+1) if i%2==r],key=lambda x:(abs(x),-x)) for r in f0]
    stats=Counter(); bestbad=513; savebase=path.stem+'_gauge'+str(anchor_choice);collect=bool(os.environ.get('FMM_SCAN_ALL'));bestsparse=None;allint=[]
    print('gauge set',anchor_choice,'Jac',len(P),'free coords',F0,'free parities',f0,'candidates',len(list(product(*values))),'maxbits',maxbits,flush=True)
    (D/(savebase+'_params.json')).write_text(json.dumps({'anchor_indices':anchor,'free_indices':F0,'parity':f0,'bound':bound,'maxbits':maxbits},separators=(',',':'))+'\n')
    for free in product(*values):
        Z=[[r.copy() for r in t] for t in T]
        for i,k in zip(F0,free):Z[i//24][i//8%3][i%8]=k
        for b in range(1,maxbits):
            s,x,e=obstruction(P,Z,Y,1<<b)
            if s:stats[f'failed_mod{1<<(b+1)}']+=1;break
            Z=adjust(Z,x,1<<b)
            d=1<<(b+1)
            for i,t in enumerate(Z):
                for m,f in enumerate(t):
                    for j,a in enumerate(f):
                        if 24*i+8*m+j not in F0:f[j]=((a+d//2)%d)-d//2
            # Keep two anchors per term equal to 1, even at shallow precision.
            assert all(Z[i//24][i//8%3][i%8]==1 for i in anchor)
            assert all(Z[i//24][i//8%3][i%8]==k for i,k in zip(F0,free))
            q=verify(Z,Y)
            if q<bestbad:
                bestbad=q;print('least integer violations',q,'modulus',d,'free',free,flush=True)
                (D/(savebase+'_most_exact.json')).write_text(json.dumps({'free_values':free,'violations':q,'factors':Z},separators=(',',':'))+'\n')
            if not q:
                print('VERIFIED integer rank17',free,flush=True)
                if not collect:
                    (D/(savebase+'_integral.json')).write_text(json.dumps({'free_values':free,'factors':Z},separators=(',',':'))+'\n')
                    return
                X0=[[[sum(c*d for c,d in zip(r,f)) for r in D0['ambient_integer_embeddings'][m]] for m,f in enumerate(row)] for row in Z]
                score=(sum(bool(x) for t in X0 for f in t for x in f),max(abs(x) for t in X0 for f in t for x in f),sum(abs(x) for t in X0 for f in t for x in f))
                allint.append((free,score))
                if bestsparse is None or score<bestsparse:
                    bestsparse=score
                    (D/(savebase+'_sparse_integral.json')).write_text(json.dumps({'free_values':free,'score_residual_after_embedding':score,'factors':Z},separators=(',',':'))+'\n')
                break
            if maxbits>=21 and b>=15 and b%8==1:
                Z1=rats(Z,d)
                if Z1 and not verify(Z1,Y):
                    (D/(savebase+'_rational_verify.json')).write_text(json.dumps({'free_values':free,'factors':[[[str(v) for v in f] for f in t] for t in Z1]},separators=(',',':'))+'\n')
                    print('VERIFIED rational rank17',free,flush=True)
        else:stats['reaches_limit']+=1
    print('complete scan',stats,'min integer violations',bestbad,'integer points',len(allint),'sparsest',bestsparse,flush=True)
    (D/(savebase+'_scan.json')).write_text(json.dumps({'stats':stats,'min_integer_violations':bestbad,'bound':bound,'maxbits':maxbits,'all_integer_points':allint,'sparsest_after_embedding':bestsparse},separators=(',',':'))+'\n')
if __name__=='__main__':scan(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]) if len(sys.argv)>5 else 0)
