"""All positive coordinate widths on p2 and p4; exact p2 flags; p7 fixed."""
from pathlib import Path
from itertools import product
from time import perf_counter
import sys,json,subprocess
p=Path(__file__).parent
def run(a,b,c,table=None):
    tm=perf_counter();N=96
    f=p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json';O=json.load(open(f));X=next(W for W in O['sources']if W['file']=='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json')
    U=X['masks'];G=[g for j,g in X['groups'] if j==0];assert len(G)==23
    K=[(i,j,k)for i in range(1,N+1)for j in range(i,N+1)for k in range(j,N+1)]
    D={q:int(x)for q,x in zip(K,(p/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),strict=True)}
    for nm in ['E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json']:
        for W in json.load(open(p/nm))['winners']:
           h,r=(tuple(W['shape']),W['gauged'])if isinstance(W,dict)else(tuple(W[:3]),W[4]);D[h]=min(D[h],r)
    for d in range(5,48):
       R=(8*d**3+54*d*d+76*d+9)//3
       for k in range(1,d-3):
          q=(2*d-k,2*d+1,2*d+1);r=R-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3
          D[q]=min(D[q],r)
    for f in [p/'F05-BROAD-UNGROUPED-TABLE-cap96.txt',Path(table)if table else None]:
       if f and f.exists():
           for h,v in zip(K,map(int,f.read_text().split()),strict=True):D[h]=min(D[h],v)
    B=[c//7+int(i<c%7)for i in range(7)]
    if c%7==1:B[0],B[2]=B[2],B[0]
    def ct(t):
       m,n=U[t][2]
       return min(max(B[i]for i in range(7)if m>>i&1),max(B[i]for i in range(7)if n>>i&1))
    T=[(U[i][0][0],U[i][0][1]|U[j][0][1],U[i][1][1],U[i][1][0]|U[j][1][0],ct(i)+ct(j))for i,j in G]
    L=json.load(open(p/'F09-UNIFORM-2x4x7-TAIL-COUNTS.json'))[0]['rational']
    P=[sum(1<<g for g,(i,j)in enumerate(G)if w['mask']>>i&1 and w['mask']>>j&1)for w in L]
    text=f'{N} {a} {b} {len(T)}\n'+' '.join(str(D[h])for h in K)+'\n'+'\n'.join(' '.join(map(str,R))for R in T)+'\n'+str(len(P))+'\n'+' '.join(map(str,P))+'\n'
    BB=json.load(open(p/'F24-GROUPED-P4-FULL-FLAGS.json'))
    assert [list(t)for t in G]==BB['groups'];C=BB['profiles']
    text+=str(len(C))+'\n'+'\n'.join(' '.join(map(str,W['first']))for W in C)+'\n'
    V=subprocess.run([str(p/'F24_grouped_full_flag_prices.run')],input=text,text=True,stdout=subprocess.PIPE,check=True)
    records=[]
    for row in V.stdout.splitlines():
        r,x,y,j,b0,b1,b2,b3,g=map(int,row.split());B0=[b0,b1,b2,b3];Q=[];A0=(x,y)
        def mx(L,m):return max(L[i]for i in range(len(L))if m>>i&1)
        for k,(u,v,o,m,c0)in enumerate(T):
            z=min(mx(A0,u),mx(A0,v))if j<0 else y if P[j]>>k&1 else x
            w=B0[C[g]['first'][k]];Q.append((z,w,c0))
        assert sum(D[tuple(sorted(q))]for q in Q)==r
        records.append(dict(rank=r,outer=(a,b,c),allocation=[A0,B0,B],gauge=L[j]['P']if j>=0 else None,gauge_p4=C[g]['gauge'],bundles=[(G[k],q,D[tuple(sorted(q))])for k,q in enumerate(Q)]))
    J0=dict(outer=(a,b,c),ranks=[(z['rank'],z['allocation'])for z in records],best=records[-1],sec=perf_counter()-tm)
    (p/f'F24-FULL-P4-FLAGS-FIXED-C-{a}x{b}x{c}.json').write_text(json.dumps(J0,indent=2)+'\n')
    print(J0['best'],flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:4]),sys.argv[4]if len(sys.argv)>4 else None)
