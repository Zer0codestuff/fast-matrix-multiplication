from pathlib import Path
from collections import Counter,defaultdict
import gzip,sys,json
from merge_weighted_pairs_exact import load,read

def run(path):
 tags=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));T=[]
 with gzip.open(path,'rt') as f:
    h=load(f);S=[int(v) for v in h[0]];d=S[0]//2;T=[read(L) for L in f]
 drops=defaultdict(list);x=d;y=d+3
 for V,t in zip(T,tags,strict=True):
    A,B,C=V[1];r=all(j//S[1] in (x,y) for j,c in A) and [(j%S[1],c) for j,c in A if j//S[1]==x]==[(j%S[1],-c) for j,c in A if j//S[1]==y];s=all(j%S[0]==y for j,c in C)
    if r or s:
        k,l,w=t;seen={};l=[str(i) if i in (0,1,2,3,d-1,d) else seen.setdefault(i,'u'+str(len(seen))) for i in l];drops[r,s,k,tuple(l),w].append(t)
 out=[[list(a),x] for a,x in sorted(drops.items())];print('d',d,'drop orbits',len(drops),'count',sum(map(len,drops.values())),flush=True)
 for a,g in sorted(drops.items()):print(a,len(g),g[0],flush=True)
 Path(str(path).removesuffix('.txt.gz')+'-E37-shear-profile.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]))
