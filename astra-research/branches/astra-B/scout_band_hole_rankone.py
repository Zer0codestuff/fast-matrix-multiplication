"""Find a separable row direction and a low-dimensional column span for an output-band hole."""
from pathlib import Path
from collections import defaultdict, Counter
from fractions import Fraction as F
import sys,time,json,gzip,random
from install_E51_column_aggregate import load,read,norm
HERE=Path(__file__).resolve().parent

def factor(V,a):
    D={(i//a,i%a):z for i,z in V};(i0,j0),v0=next(iter(D.items()))
    X=tuple(sorted((i,x)for (i,j),x in D.items()if j==j0));Y=tuple(sorted((j,y)for (i,j),y in D.items()if i==i0))
    if len(D)!=len(X)*len(Y):return None
    if any(D.get((i,j),0)*v0!=x*y for i,x in X for j,y in Y):return None
    return norm(X)[0],norm(Y)[0]

class Echelon:
    def __init__(self):self.R={}
    def reduce(self,U):
        W={i:F(w)for i,w in U}
        for j,V in sorted(self.R.items()):
            v=W.get(j,0)
            if not v:continue
            for i,c in V.items():
                x=W.get(i,0)-v*c
                if x:W[i]=x
                else:W.pop(i,None)
        return W
    def add(self,U):
        W=self.reduce(U)
        if W:
            i=min(W);v=W[i];self.R[i]={j:val/v for j,val in W.items()};return True
        return False

def run(name,phase,width):
    time0=time.monotonic();pa=Path(name);G=defaultdict(lambda:defaultdict(list));rank1=0
    with gzip.open(pa,'rt')as f:
        S,r=load(f);nc=S[(phase+1)%3];nr=S[phase]
        for t,line in enumerate(f):
            _,V=read(line);Z=factor(V[phase],nc)
            if Z:
                u,v=Z;G[v][u].append(t);rank1+=1
    print('rank one factors',rank1,'distinct row directions',len(G), 'source',r,flush=True)
    fav=[]
    for v,U in sorted(G.items(),key=lambda g:-sum(map(len,g[1].values())))[:120]:
        m=sum(map(len,U.values()));H=Echelon();W=list(U)
        for u in W:H.add(u)
        cap=min(width,len(H.R))
        X=tuple(sorted(W,key=lambda u:(-len(U[u]),len(u),u)));bg=(0,None,None)
        rng=random.Random(519700+nr+nc)
        orders=[X,tuple(sorted(W,key=lambda u:(len(u),-len(U[u]),u))),tuple(sorted(X,key=lambda u:(tuple(k for k,w in u),-len(U[u]))))]
        orders.extend(tuple(rng.sample(W,len(W)))for _ in range(12))
        for order in orders:
            T=Echelon();J=[]
            for u in order:
                if T.add(u):J.append(u)
                if len(J)>=cap:break
            M=[i for u in W if not T.reduce(u)for i in U[u]]
            if len(M)>bg[0]:bg=(len(M),J,M)
        fav.append(dict(shared_row_vector=v,family=m,rank=len(H.R),deleted=bg[0],column_span=bg[1],terms=sorted(bg[2]or [])))
    fav.sort(key=lambda q:(-q['deleted'],-q['family'],q['shared_row_vector']))
    J=dict(source=pa.name,shape=S,factors_phase=phase,row_width=nc,column_width=nr,rank=r,absent_columns=width,rank_one_factors=rank1,shared_row_directions=len(G),largest=fav[:35],seconds=time.monotonic()-time0)
    (HERE/f'B-BAND-HOLE-{pa.name.removesuffix(".txt.gz")}-phase{phase}-width{width}.json').write_text(json.dumps(J,indent=2)+'\n')
    print({k:v if k!='largest' else [{u:w for u,w in d.items()if u not in ('column_span','terms')}for d in v[:8]]for k,v in J.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
