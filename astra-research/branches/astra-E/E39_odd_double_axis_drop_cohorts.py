from pathlib import Path
from collections import defaultdict,Counter
import json,sys
def run(a,b):
 A={(k,tuple(v),r) for k,v,r in json.load(open(str(a).removesuffix('.txt.gz')+'-tags.json'))};B={(k,tuple(v),r) for k,v,r in json.load(open(str(b).removesuffix('.txt.gz')+'-tags.json'))};assert B<=A
 d=(int(a.name.split('_')[0].split('x')[-1])-1)//2
 R=defaultdict(list)
 for k,V,r in sorted(A-B):
    C={};W=tuple(str(v) if v in (0,1,2,3,d-1,d) else C.setdefault(v,'u'+str(len(C))) for v in V)
    R[k,W,r].append((k,V,r))
 for g,K in sorted(R.items()):print(g,len(K),K[0])
 print('total',len(A-B),flush=True)
 Path(str(b).removesuffix('.txt.gz')+'-E39-extra-zero-profile.json').write_text(json.dumps([[g,K] for g,K in sorted(R.items())],indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
