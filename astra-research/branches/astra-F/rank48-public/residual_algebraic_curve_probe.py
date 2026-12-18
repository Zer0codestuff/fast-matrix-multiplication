#!/usr/bin/env python3
"""Guess algebraic formal chart coordinates as input for exact algebraic verification."""
from residual_pade_curves import *
def shiftd(P,d,M):
    return [F(0)]*d+list(P[:M+1-d])+[F(0)]*max(0,M+1-d-len(P))
def shift_cols(P,d,M):
    return [{i+k:v for i,v in enumerate(P[:M-k+1]) if v} for k in range(d+1)]
def find_relation(seq,xy=(4,4)):
    M=len(seq)-1
    V=[[F(1)]]
    for j in range(1,xy[1]+1):V.append(polyprod(V[-1],seq)[:M+1])
    for n in range(2,xy[1]+1):
        for d in range(1,xy[0]+1):
            if (n+1)*(d+1)+4>M+1:continue
            columns=[v for P in V[:n+1] for v in shift_cols(P,d,M)]
            _,K=elim(columns,keep=True)
            if K:
                return [[K[0].get(i*(d+1)+j,F(0)) for j in range(d+1)] for i in range(n+1)]
def main(n,d,k):
    D0,T,V=load(n);X=direction(d,V)
    formal=D/(n+'_residual_formal_chart.json');H=json.loads(formal.read_text())['chart']
    H={tuple(map(int,u.split(','))):{int(i):F(x,z) for i,x in X.items()} for u,(X,z) in H.items()}
    N=series(T,X,k,chart=H,d=d)
    W=[[F(X.get(i,0)) for X in N] for i in range(384)]
    q=D/(n+'_residual_formal_univ_'+'_'.join(map(str,d))+'.json')
    q.write_text(json.dumps({'order':len(N)-1,'coeffs':[(str(x) for x in t) for t in []],'variables':[[str(x) for x in t] for t in W]},separators=(',',':'))+'\n')
    F0=[i for i in range(384) if pade(W[i],6,6) is None]
    print('nonregular candidates',len(F0),flush=True)
    for i in F0[:10]:
        f=find_relation(W[i],(6,5))
        print('variable',i,'relation',[[str(x) for x in u] for u in f] if f is not None else 'none',flush=True)
        if f is not None:
            v=D/(n+'_residual_algebraic_relation_'+'_'.join(map(str,d))+'.json')
            v.write_text(json.dumps({'var':i,'relation':[[str(x) for x in u] for u in f]},separators=(',',':'))+'\n');break
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',tuple(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else (1,0,0,0),int(sys.argv[3]) if len(sys.argv)>3 else 22)
