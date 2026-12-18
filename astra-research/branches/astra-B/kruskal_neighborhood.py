"""Conservative Kruskal certificates for subcollections of public rank 48."""
from pathlib import Path
from projective_public import directions
from tensor_local_subsets import rank
import sys,subprocess,json,itertools

def run(k):
 data=[]
 for p in ('L','R','Pt'):
    V,g,alias=directions(p);data.append([V[i] for i,a in alias])
 src='48\n'+'\n'.join(' '.join(map(str,v)) for U in data for v in U)+'\n'
 out=subprocess.run(['./kruskal_neighborhood.run',str(k)],input=src,stdout=subprocess.PIPE,text=True,check=True).stdout.splitlines();matches=[];patterns=[];generation=[]
 for row in out:
    z=row.split();x=list(map(int,z[1:]));kind=z[0]
    if kind=='TOTAL':print(row,flush=True);generation.append(x);continue
    if kind=='PATTERN':patterns.append(x);continue
    q=x[0];idx=x[1:1+q];r=x[1+q:];actual=[]
    for U in data:
        m=2
        for m0 in range(q,1,-1):
            if all(rank([U[i] for i in subset])==m0 for subset in itertools.combinations(idx,m0)):
                m=m0;break
        actual.append(m)
    if sum(actual)<2*q+2:matches.append((idx,r,actual))
 print('patterns',patterns,'exact noncertified',len(matches),'samples',matches[:8],flush=True)
 Path(f'RANK48-KRUSKAL-{k}.json').write_text(json.dumps(dict(max_size=k,modular_counts=generation,modular_patterns=patterns,exact_noncertified=matches),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 5)
