"""Export exact quotient columns and safe sparse virtual coordinates."""
from pathlib import Path
import collections,itertools,math,json
exec(Path('fmm_a851_rational_helper_additivity.py').read_text().split('out={}')[0])
for k in range(3):
    K=sorted(Q,key=lambda i:(sum(bool(x)for x in C[k][i]),i));V=[C[k][i]for i in K]
    D=len(V[0]);R=list(zip(*V));H={tuple(i for i,x in enumerate(v)if x)for v in R}
    Ext=[]
    for a,b in itertools.combinations(range(D),2):
        for c,d in ((1,-1),(1,1),(1,-2),(2,-1)):
            y=tuple(i for i in range(len(V))if c*R[a][i]+d*R[b][i])
            if y and y not in H:
                H.add(y);Ext.append(y)
    Ext.sort(key=len)
    E=[tuple(i for i,x in enumerate(v)if x)for v in R]
    for v in Ext[:128]:E.append(v)
    print(k,'helpers',len(K),'rows',D,'extra',len(E)-D,'height',max(abs(x)for v in V for x in v),flush=True)
    file=Path(f'tmp/FMM-A925-sparse-circuit-input-axis{k}.txt')
    with file.open('x')as f:
        print(len(K),D,len(E),file=f);print(*K,file=f)
        for v in V:print(*v,file=f)
        for v in E:print(len(v),*v,file=f)
