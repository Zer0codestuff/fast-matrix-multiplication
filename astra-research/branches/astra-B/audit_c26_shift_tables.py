"""Finite Q(m) degree-two table cover for both C26 cubic pivot tracks."""
from collections import defaultdict,Counter
from pathlib import Path
import json
from e12_shifted_table_budget import z,R,lagrange,cover,magnitude
R0=json.loads(Path('C26-UPDATE-ORBITS.json').read_text())
D={p:{(k,tuple(v),b):R(q) for k,v,b,q in lines} for p,lines in zip((0,2),R0['maps'])}
K=z.K

def run():
 L=[];tags=[z.decode(q) for q in z.alltype()]
 for p,H in D.items():
    graph=defaultdict(set);cache=set();check=0;edge_checks=0
    for (k,V,b),q in H.items():
       if len(z.vs(*V))<2 and q not in (-K.one,K.one):cache.add(magnitude(q))
    for k,V,b in tags:
        h=len(z.vs(*V));q=H.get((k,V,b),K.zero)
        if h<2:continue
        if k in ('triangle','triangle_cube'):
            J=lagrange(k,V,b,p);bulk=sum((e*(K.one if col in (0,3) else -K.one)/3 for col,u,v,e in J if u>=6 and v>=6),K.zero)
            need=-q-bulk
            if not need:continue
            assert h==2
            keys=[]
            for col,u,v,e in J:
                if (u>=6)==(v>=6):continue
                orient=int(u>=6);keys.append((orient,v if orient else u,col,str(need/e)))
            keys.sort();assert len(keys)==2 and keys[0][0]==0 and keys[1][0]==1
            graph[keys[0]].add(keys[1]);check+=1
        elif k=='edge':
            assert h==2
            x,b0=divmod(b,3);j=(b0+p)%3
            want=K(-3) if (x,j) in ((0,2),(2,1)) else K.one if (x,j) in ((1,1),(3,2)) else K.zero
            assert q==want;edge_checks+=1
        else:raise ValueError((k,V,b))
    S=cover(graph);cache.update(magnitude(R(t)) for a,f,col,t in S if R(t) not in (-K.one,K.one))
    cache.update(magnitude(x) for x in (K(7)/6,K.one/3,(z.m-1)/3))
    L.append(dict(phase=p,cover=sorted(S),degree2_touched=check,edge_checks=edge_checks,scale_cache=sorted(cache)))
 C=sum(len(x['cover']) for x in L);S=sum(len(x['scale_cache']) for x in L)
 out=dict(tables=C,scale_cache=S,degree2=L,rank_updates_linear=[0,276+10+C,336+4+S])
 Path('C26-SHIFT-TABLE-BUDGET.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='degree2'},flush=True)
if __name__=='__main__':run()
