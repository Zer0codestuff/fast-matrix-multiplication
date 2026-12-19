#!/usr/bin/env python3
"""Saturated integer chart for the hard-five residual; full tensor and binary-coordinate replay."""
from itertools import product
from pathlib import Path
import json,sys
from residual_eight_cube import integral_coords,apply
from audit_integrality import counts,target
from residual_sat import system,solve
from residual_structure import rank,xor_words
D=Path(__file__).resolve().parent
def read(n):return json.loads((D/(n+'.json')).read_text())
N='4x4x4_48_201'
def main():
    R=read(N+'_residual_8cube'); G=read(N+'_release5_hard_embedding');I=G['released'][:]
    six='--six' in sys.argv
    if six:I.append(42)

    F={i:[[int(x) for x in f] for f in t] for i,t in zip(R['frozen_ids'],R['frozen_tensor_factorization'])}
    if six:
        mask=lambda f:sum((v&1)<<j for j,v in enumerate(f))
        S=[solve(system(E),mask(f)) for E,f in zip(G['basis'],F[42])]
        for k in range(11):
            if S[2]>>k&1:
                G['slices'][k]^=sum(1<<(11*i+j) for i in range(11) for j in range(11) if S[0]>>i&1 and S[1]>>j&1)
        G['outer_factors'].append(S)
        P=list(map(int,(D/'residual_release5_hard_population_201.in').read_text().split()));M=67
        assert len(P)%M==0 and all(P[i]==22 for i in range(0,len(P),M))
        (D/'residual_release6_hard_population_201.in').write_text(''.join('23\n'+''.join(' '.join(map(str,P[j:j+3]))+'\n' for j in range(i+1,i+M,3))+' '.join(map(str,S))+'\n' for i in range(0,len(P),M)))
    seed=read(N+'_residual_rank17_integer_population_verified')['cells_with_small_Z_points'][0][4]
    E=R['ambient_integer_embeddings'];A=[F[i] for i in I]
    W=[[apply(H,f) for H,f in zip(E,t)] for t in seed]+A
    U=[];V=[];shape=[]
    for j in range(3):
        d,u,v=integral_coords([list(q) for q in zip(*E[j])]+[t[j] for t in A])
        shape.append(d); U.append(u[:d]);V.append([r[:d] for r in v])
        assert all(apply(V[-1],apply(U[-1],t[j]))==t[j] for t in W)
    L=[[apply(u,f) for u,f in zip(U,t)] for t in W]
    Q=counts(W);Q0=target()
    assert [a-b for a,b in zip(Q0,counts([t for i,t in F.items() if i not in I]))]==Q
    d0,d1,d2=shape
    T=[0]*(d0*d1*d2)
    for a,b,c in L:
        for i,j,k in product([i for i,v in enumerate(a) if v],[i for i,v in enumerate(b) if v],[i for i,v in enumerate(c) if v]):
            T[(i*d1+j)*d2+k]+=a[i]*b[j]*c[k]
    # verify the entire existing binary chart after mapping its coordinate vectors by the exact retraction
    Phi=[[[sum((u[k]&1)*(b>>k&1) for k in range(16))%2 for u in U[m]] for b in G['basis'][m]] for m in range(3)]
    p=[ [sum(v<<j for j,v in enumerate(c)) for c in M] for M in Phi ]
    assert [rank(c) for c in p]==list(map(len,G['basis']))
    for m in range(3):
        # Re-embed each mapped basis word in ambient F2.
        assert all(sum((sum((c>>k&1)*(v&1) for k,v in enumerate(row))%2)<<j for j,row in enumerate(V[m]))==w for c,w in zip(p[m],G['basis'][m]))
    Qb=[0]*len(T)
    for i,j,k in product(*(range(11) for _ in range(3))):
        if not (G['slices'][k]>>(11*i+j))&1:continue
        X,Y,Z=[p[m][a] for m,a in enumerate((i,j,k))]
        for a,b,c in product(range(d0),range(d1),range(d2)):
            if X>>a&1 and Y>>b&1 and Z>>c&1:Qb[(a*d1+b)*d2+c]^=1
    assert Qb==[x&1 for x in T]
    print('VERIFIED hard-'+('six' if six else 'five')+' integer saturated shape',shape,'integer max',max(map(abs,T)),'nonzero coefficients',sum(bool(v) for v in T),'full ambient equations',len(Q),flush=True)
    (D/(N+('_release6' if six else '_release5')+'_hard_integral_chart.json')).write_text(json.dumps({'outer_in_original_binary_chart':G['outer_factors'],'released':I,'shape':shape,'embeddings':V,'retractions':U,'exact_integral_tensor':T,'seed22_factors':L,'mod2_binary_chart_to_saturated_chart_columns':p},separators=(',',':'))+'\n')
if __name__=='__main__':main()
