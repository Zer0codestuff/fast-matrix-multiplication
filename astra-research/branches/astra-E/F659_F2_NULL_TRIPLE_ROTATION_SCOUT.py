from itertools import combinations,product
from collections import deque
import json

def words(d):return range(1,1<<d)
def analyze(d):
    atoms=set(product(words(d),repeat=2))
    def n(a,b):
        u,v=a;x,y=b
        for ns in (((u^x,v),(x,y^v)),((u,v^y),(x^u,y))):
            if ns[0] in atoms and ns[1] in atoms and ns[0]!=ns[1]:yield frozenset(ns)
    st=frozenset(((1,1),(2,1),(3,1)))
    end=frozenset(((1,1),(1,2),(1,3)))
    hits=[]
    for h in sorted(atoms-st-end):
        root=st|{h};target=end|{h}
        q=deque([root]);seen={root:None}
        while q and target not in seen:
            s=q.popleft()
            for u,v in combinations(sorted(s),2):
                olds=frozenset((u,v))
                for ns in n(u,v):
                    other=s-olds
                    if ns&other or ns==olds:continue
                    nxt=other|ns
                    if nxt in seen:continue
                    seen[nxt]=(s,tuple(sorted(olds)),tuple(sorted(ns)))
                    q.append(nxt)
        if target in seen:
            run=[];u=target
            while seen[u] is not None:
                v,olds,news=seen[u]
                run.append([olds,news]);u=v
            hits.append(dict(carrier=h,path=list(reversed(run)),steps=len(run)))
    return dict(d=d,tested=len(atoms-st-end),found=len(hits),minimum=min((s['steps'] for s in hits),default=None),hits=hits[:4])
if __name__=='__main__':print(json.dumps([analyze(d) for d in (2,3)],indent=2,sort_keys=True))
