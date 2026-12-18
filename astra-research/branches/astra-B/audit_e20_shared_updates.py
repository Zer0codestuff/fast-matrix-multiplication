"""Finite orbit/table certificate for inlining E20 rank updates into E12 circuits."""
from collections import Counter,defaultdict,deque
from pathlib import Path
import json

E=Path('../astra-E')
def key(T):return T[0],tuple(T[1]),T[2]
def operands(T):
 k,V,b=T;i,j,l=V
 if k=='triangle_cube':return ((b,i,j,1),(b,j,l,1),(b,l,i,1))
 a,c=(2,1) if b==0 else (1,2)
 return ((a,i,j,1),(c,j,l,1),(b,l,i,-1))
def min_cover(edges):
 Q={};P={}
 def grow(i,done):
    for j in sorted(edges[i]):
        if j in done:continue
        done.add(j)
        if j not in Q or grow(Q[j],done):Q[j]=i;P[i]=j;return True
    return False
 for i in sorted(edges):grow(i,set())
 A=set(edges)-set(P);B=set();T=deque(A)
 while T:
    i=T.popleft()
    for j in sorted(edges[i]):
        if P.get(i)==j or j in B:continue
        B.add(j)
        if j in Q and Q[j] not in A:A.add(Q[j]);T.append(Q[j])
 out=(set(edges)-A)|B
 assert len(out)==len(P)==len(Q) and all(i in out or j in out for i,L in edges.items() for j in L)
 return sorted(out),sorted(P.items())

def run():
 files=['fixed-global-symbolic-relation-from-D.json','marked-symbolic-relations.json','dense-global-pivot-symbolic-relation.json']
 a,m,w=[json.loads((E/p).read_text()) for p in files]
 R=[a,*m,w];H=[Counter(sum(i>=6 for i in t[1]) for t,q in x['relation']) for x in R]
 assert H==[{0:14,1:4},{1:30,2:5},{1:31,2:5},{0:301,1:124,2:11}]
 assert all(abs(int(q))==1 for x in R[:3] for t,q in x['relation'])
 unique={q[1:] if q.startswith('-') else q for t,q in w['relation']};assert len(unique)==32
 Fk=0
 for x in (a,w):
    for t,q in x['relation']:
        k,V,b=key(t)
        if k not in ('triangle','triangle_cube') or sum(i>=6 for i in V)!=1:continue
        J=operands((k,V,b));assert len([1 for c,u,v,s in J if u<6 and v<6])==1
        Fk+=1
 assert Fk==100
 counts=[];table=[]
 for x in m:
    edges=defaultdict(set);T=0
    for t,q in x['relation']:
        k,V,b=key(t)
        if k not in ('triangle','triangle_cube') or sum(i>=6 for i in V)!=1:continue
        T+=1;alt=[]
        for c,u,v,s in operands((k,V,b)):
            if (u>=6)==(v>=6):continue
            if u>=6:alt.append((1,v,c,-int(q)*s))
            else:alt.append((0,u,c,-int(q)*s))
        alt.sort();assert len(alt)==2 and alt[0][0]==0 and alt[1][0]==1
        edges[alt[0]].add(alt[1])
    U,M=min_cover(edges);counts.append(T);table.append(dict(pivot=x['pivot'],cover=U,matching=M,requirements=T))
 assert counts==[22,22]
 N=sum(len(x['cover']) for x in table)
 Q=dict(histograms=[dict(x) for x in H],fixed_phase1_triangles_with_one_ordinary=Fk,marked_phase1_triangles_with_one_ordinary=counts,
    standalone_dense_scale_cache_upper=len(unique),tables=table,T=N,rank_updates_addition_and_scale_poly=[0,66+N,447],
    bound=f'7r-d^3+42d^2+{792+N}d-{17+6*N}')
 Path('E20-SHARED-UPDATE-BUDGET.json').write_text(json.dumps(Q,indent=2)+'\n')
 print({k:v for k,v in Q.items() if k!='tables'},flush=True)
if __name__=='__main__':run()
