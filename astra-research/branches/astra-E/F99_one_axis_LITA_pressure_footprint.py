"""Build a finite exact footprint tape for pressure derivatives under asymmetric block widths."""
from pathlib import Path
from itertools import product
from collections import Counter
from F04_materialize_grouped_outer import from_file
from five_cut_transport import labels
from F84_multileg_convex_group_atlas import bits
import json,sys,subprocess
p=Path(__file__).parent

def run(n,j):
 J=json.loads((p/f'F88-LITA-{n}-EXACT-COMMON-FACTOR-RESTRICTIONS.json').read_text());q,T=from_file(p/J['source'],(n,)*3);R=len(T);H=J['multimode']['groups'];grouped=set(i for a,S in H for i in S);assert len(grouped)==2*len(H)
 def ms(T0):
    z=[0,0]
    for i,x in T0[j]:z[0]|=1<<(i//n)
    for i,x in T0[(j+2)%3]:z[1]|=1<<(i%n)
    return tuple(z)
 V=[ms(X)for w,X in T];A=Counter(V[i] for i in range(R)if i not in grouped);P=[Counter(),Counter()]
 for mode,(a,b) in H:P[int((mode+2)%3==j)][tuple(sorted((V[a],V[b])))]+=1
 s=f'{n} {len(A)} {len(P[0])} {len(P[1])} {J["multimode"]["pressure_root_3t"]}\n';s+='\n'.join(' '.join(map(str,(*a,w)))for a,w in A.items())+'\n'
 for Z in P:s+='\n'.join(' '.join(map(str,(*a,*b,w)))for (a,b),w in Z.items())+'\n'
 f=p/f'F99-LITA-{n}-axis{j}-grouped-widths-input.txt';f.write_text(s);print(n,j,len(A),*[len(X)for X in P],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
