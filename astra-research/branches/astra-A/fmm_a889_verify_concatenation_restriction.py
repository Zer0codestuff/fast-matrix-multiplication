"""Entrywise check of two embeddings of repeated equal-input cells ⟨3,2,3⟩."""
import collections,itertools,json,math
from pathlib import Path
out=[]
for k in range(1,6):
    R=collections.Counter();R2=collections.Counter()
    for b,i,s,j in itertools.product(range(k),range(3),range(2),range(3)):
        u=b*6+2*i+s;v=b*9+3*i+j;w=b*6+3*s+j
        # Identify all k copies of U (the 3x2 input); concatenate W and V
        # by columns. Independently use transpose to identify W.
        u_0=u%6;v_0=(v%9//3)*(3*k)+3*(v//9)+(v%3)
        w_0=(w%6//3)*(3*k)+3*(w//6)+(w%3)
        R[u_0,v_0,w_0]+=1
        w_1=(w%3)*2+(w%6//3);v_1=(v%3)*(3*k)+3*(v//9)+(v%9//3)
        u_1=(u%2)*(3*k)+3*(u//6)+(u%6//2)
        R2[w_1,v_1,u_1]+=1
    big={(2*i+s,3*k*i+j,3*k*s+j):1 for i,s,j in itertools.product(range(3),range(2),range(3*k))}
    assert R==R2==big
    out.append(dict(cells=k,monomials=len(big),yang_lower=(72*k+6)//5,split_upper=15*k))
print(out)
with Path('FMM-A889-verify-concatenation-restriction.json').open('x')as f:
    json.dump(out,f,indent=2);f.write('\n')
