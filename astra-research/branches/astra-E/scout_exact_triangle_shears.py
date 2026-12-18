"""Find exact 3→2 shears through two shared-factor edges (not arbitrary rank search)."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import permutations
from pathlib import Path
from time import perf_counter
import gzip,json,sys
from merge_weighted_pairs_exact import load,read,norm
HERE=Path(__file__).resolve().parent


def run(p):
    start=perf_counter();M=[{} for _ in range(3)];U=[[] for _ in range(3)];G=[defaultdict(list) for _ in range(3)];L=[]
    with gzip.open(p,'rt') as s:
        shape,n=load(s)
        for k,r in enumerate(s):
            _,V=read(r);I=[]
            for f,m in enumerate(V):
                v,_=norm(m);i=M[f].get(v)
                if i is None:i=len(U[f]);M[f][v]=i;U[f].append(v)
                I.append(i);G[f][i].append(k)
            L.append(tuple(I))
    assert len(L)==n
    print('loaded',shape,n,'individual factors',[len(u) for u in U],'shared groups',[sum(len(v)>1 for v in m.values()) for m in G],flush=True)
    for c in M:c.clear()
    @memo(36000)
    def data(f,i):return dict(U[f][i])
    @memo(45000)
    def basis(f,a,b):
        X,Y=data(f,a),data(f,b);I=X.keys()|Y.keys();q=next(iter(I));u,v=X.get(q,0),Y.get(q,0)
        for r in I:
            x,y=X.get(r,0),Y.get(r,0);d=u*y-v*x
            if d:return I,q,r,u,v,x,y,d
        return None
    @memo(90000)
    def span(f,a,b,c):
        if a==b or c==a or c==b:return
        R=basis(f,a,b)
        if R is None:return
        I,q,r,u,v,x,y,d=R;Z=data(f,c)
        if not Z.keys()<=I:return
        A,B=Z.get(q,0),Z.get(r,0);e,f0=y*A-v*B,u*B-x*A
        if not(e and f0):return
        X,Y=data(f,a),data(f,b)
        if all(e*X.get(i,0)+f0*Y.get(i,0)==d*Z.get(i,0) for i in I):return F(e,d),F(f0,d)
    hits=[];needs=0;triples=set()
    for s,t,r in permutations(range(3)):
        use=0;counter=0
        for B in G[s].values():
            if len(B)<2:continue
            for i in B:
                C=G[r][L[i][r]]
                if len(C)<2:continue
                for j in B:
                    if j==i:continue
                    for k in C:
                        if k==i or k==j:continue
                        counter+=1
                        prop=span(t,L[i][t],L[j][t],L[k][t])
                        if prop:
                            key=(s,t,r,i,j,k)
                            if key in triples:continue
                            triples.add(key);x,y=prop
                            h=dict(shared=s,changed=t,keep=r,i=i,j=j,k=k,lam=str(x),mu=str(y));hits.append(h);use+=1
        needs+=counter;print(s,t,r,'triples',counter,'hits',use,'seconds',round(perf_counter()-start,2),flush=True)
    by=Counter(x['i'] for x in hits);chosen=[];used=set()
    for h in sorted(hits,key=lambda t:(sum(by[t[u]] for u in ('i','j','k')),t['i'],t['j'])):
        inds=[h[u] for u in ('i','j','k')]
        if not used.intersection(inds):chosen.append(h);used.update(inds)
    obj=dict(source=str(p),shape=shape,rank=n,triples_scanned=needs,total_hits=len(hits),disjoint_greedy=len(chosen),chosen=chosen,hits=hits)
    name=HERE/(Path(p).name.removesuffix('.txt.gz')+'-triangle-shear-scout.json');name.write_text(json.dumps(obj,indent=2));print('disjoint greedy',len(chosen),flush=True)

if __name__=='__main__':run(sys.argv[1])
