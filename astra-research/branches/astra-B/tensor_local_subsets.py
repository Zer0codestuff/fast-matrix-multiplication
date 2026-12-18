"""Find low-dimensional subsets of the same rank-48 decomposition."""
from pathlib import Path
from projective_public import directions,F
import sys,subprocess,json

def rank(V):
 Q=[list(map(F,x)) for x in V];r=0
 for j in range(len(Q[0])):
    p=next((k for k in range(r,len(Q)) if Q[k][j]),None)
    if p is None:continue
    Q[r],Q[p]=Q[p],Q[r];a=Q[r][j];Q[r]=[v/a for v in Q[r]]
    for k in range(r+1,len(Q)):
        f=Q[k][j]
        if f:Q[k]=[u-f*v for u,v in zip(Q[k],Q[r])]
    r+=1
    if r==len(Q):break
 return r

def run(k):
 data=[]
 for p in ('L','R','Pt'):
    V,g,alias=directions(p);data.append([V[i] for i,a in alias])
 src='48\n'+'\n'.join(' '.join(map(str,v)) for U in data for v in U)+'\n'
 out=subprocess.run(['./tensor_local_subsets.run',str(k)],input=src,stdout=subprocess.PIPE,text=True,check=True).stdout.splitlines();matches=[];patterns=[];generation=[]
 for row in out:
    if row.startswith('TOTAL'):print(k,row,flush=True);generation=row.split()[1:];continue
    if row.startswith('PATTERN'):patterns.append(list(map(int,row.split()[1:])));continue
    x=list(map(int,row.split()));idx=x[:k];r=[rank([U[i] for i in idx]) for U in data];
    if sum(r)<=2*k+1:matches.append((idx,r))
 print(k,'exact matches in first 2000',len(matches),'samples',matches[:8],'patterns',patterns,flush=True)
 Path(f'RANK48-LOCAL-SUBSETS-{k}.json').write_text(json.dumps(dict(subset_size=k,modular_counts=generation,modular_patterns=patterns,exact_matches=matches),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 3)
