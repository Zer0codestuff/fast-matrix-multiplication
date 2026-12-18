"""Look for rational sign twists preserving off-edge bulk-triangle coefficients."""
from collections import Counter,defaultdict
from itertools import product,permutations
from fractions import Fraction as F
from pathlib import Path
import json
from verify_abstract_triangle_packet_ranks import abstract
HERE=Path(__file__).resolve().parent

def run(k):
    X=list(product(range(4),permutations(range(k),2)));Y=[tuple(sorted(e)) for b,e in X];n=len(X);T=abstract(k);C=defaultdict(F)
    for w,V in T:
        for (i,u),(j,v),(l,t) in product(*V):C[i,j,l]+=w*u*v*t
    C={q:v for q,v in C.items() if v}
    def row(q):return sum(1<<(j*n+i) for j,i in enumerate(q))
    A=[];D=[]
    for q,w in C.items():
        if len(set(Y[k] for k in q))==1:D.append((q,row(q),w))
        else:A.append(row(q))
    B={}
    for q in A:
        while q:
            i=(q&-q).bit_length()-1
            if i not in B:B[i]=q;break
            q^=B[i]
    E=[]
    for j in sorted(set(range(3*n))-set(B)):
        x=1<<j
        for i,r in sorted(B.items(),reverse=True):
            if (r&x).bit_count()%2:x|=1<<i
        D0=[(q,str(w)) for q,y,w in D if (x&y).bit_count()%2]
        E.append(dict(bit=j,changed_same_edge_terms=D0,signs=[(i//n,X[i%n]) for i in range(3*n) if x>>i&1]))
    q=dict(k=k,variables=3*n,all_nonzero_coefficients=len(C),off_diagonal_constraints=len(A),rank_mod2=len(B),free=len(E),diagonal_shift_directions=sum(bool(e['changed_same_edge_terms']) for e in E),
           diagonal_counts=[len(e['changed_same_edge_terms']) for e in E],basis=E)
    (HERE/f'bulk-{k}-vertices-diagonal-edge-transfer-signs.json').write_text(json.dumps(q,indent=2));print({k:v for k,v in q.items() if k!='basis'},flush=True)
if __name__=='__main__':run(int(__import__('sys').argv[1]))
