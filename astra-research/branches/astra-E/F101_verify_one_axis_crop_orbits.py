"""Complete S_(d-2) literal one-axis crop orbit tape; old named P4 matches optimized after crop."""
from pathlib import Path
from itertools import product
from collections import Counter, defaultdict
import json,sys,subprocess
from F04_materialize_grouped_outer import from_file
from F84_multileg_convex_group_atlas import components,norm,bits
p=Path(__file__).parent

def run(n,j):
 J=json.loads((p/f'F88-LITA-{n}-EXACT-COMMON-FACTOR-RESTRICTIONS.json').read_text());q,T=from_file(p/J['source'],(n,)*3);R=len(T);H=J['all_nonsingleton_projective_classes'];G={sum(1<<int(i)for i in g['ids']):g['mode']for g in H};assert len(G)==len(H);P=components(norm(G));grouped=set(i for A,B in P for i in bits(A));assert len(grouped)==4*len(P)
 def ms(T0):
    z=[0,0]
    for i,x in T0[j]:z[0]|=1<<(i//n)
    for i,x in T0[(j+2)%3]:z[1]|=1<<(i%n)
    return tuple(z)
 V=[ms(X)for w,X in T];A=Counter(V[i] for i in range(R)if i not in grouped);D=Counter()
 for a,B in P:
    assert len(B)==3;X=defaultdict(list)
    for i,j0 in map(tuple,map(bits,B)):X[i].append(j0);X[j0].append(i)
    i=min(i for i in X if len(X[i])==1);S=[i]
    while True:
       P0=[j0 for j0 in X[S[-1]]if j0 not in S]
       if not P0:break
       assert len(P0)==1;S.append(P0[0])
    assert len(S)==4;K=tuple(V[i]for i in S);D[min(K,K[::-1])]+=1
 d=n//2
 def sw(x,i,j):return x^((((x>>i)^(x>>j))&1)*((1<<i)|(1<<j)))
 for i in range(2,d-1):
    def s(x):return sw(sw(x,i,i+1),d+i,d+i+1)
    assert A==Counter({(s(a),s(b)):v for (a,b),v in A.items()}),i
    Z={}
    for W,v in D.items():
       V0=tuple((s(a),s(b))for a,b in W);Z[min(V0,V0[::-1])]=v
    assert D==Counter(Z),i
 print('verified all adjacent ordinary-label generators',n,j,len(A),len(D),flush=True)
 s=f'{n} {len(A)} {len(D)}\n';s+='\n'.join(' '.join(map(str,(*a,w)))for a,w in A.items())+'\n';s+='\n'.join(' '.join(map(str,(*(i for a in AA for i in a),w)))for AA,w in D.items())+'\n';(p/f'F101-LITA-{n}-axis{j}-all-crop-orbit-input.txt').write_text(s)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
