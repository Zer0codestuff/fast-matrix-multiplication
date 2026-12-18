"""Look for exact pair merges when independently deforming the two-edge packets."""
from collections import defaultdict,Counter
from functools import lru_cache as memo
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read,norm
from scout_one_vertex_pair_kernels import trace_post_e20
from scout_exact_double_shears import null_basis
HERE=Path(__file__).resolve().parent

def run():
    time0=perf_counter();name='49x54x53_m60246_Q_global_marked_drop';T=trace_post_e20(27);R={}
    for i,(tag,_) in enumerate(T):
        typ,V,(x,)=tag
        if typ=='edge' and all(5<=v<26 for v in V):R[i]=(V,x)
    raw={}
    with gzip.open(HERE/(name+'.txt.gz'),'rt') as s:
        shape,n=load(s);D=[{} for _ in range(3)];G=[defaultdict(list) for _ in range(3)];A=[];U=[[] for _ in range(3)]
        for i,L0 in enumerate(s):
            w,V=read(L0)
            if i in R:raw[i]=V
            S=[]
            for j,f in enumerate(V):
                v,m=norm(f);k=D[j].get(v)
                if k is None:k=len(U[j]);U[j].append(v);D[j][v]=k
                S.append(k);G[j][k].append(i)
            A.append(tuple(S))
    ids={q:i for i,q in R.items()};M={}
    for i,(V,x) in R.items():
        rr,kk=divmod(x,3)
        if rr not in (1,3):continue
        j=(-kk)%3;t=ids[(tuple(reversed(V)),3+(1-j)%3)]
        d=raw[t][j];direction=[(k,v if rr==1 else -v) for k,v in d];M[i]=(j,tuple(sorted(V)),raw[i][j],direction)
    def pencil(i):j,k,U,V=M[i];return dict(U),dict(V)
    @memo(180000)
    def line(i,z):
        j,_,a0,b0=M[i];a,b=dict(a0),dict(b0);Z=dict(U[j][z]);I=a.keys()|b.keys()
        if not Z.keys()<=I:return
        i0=next(iter(Z));v=Z[i0];h=None
        for k in I:
            e=a.get(k,0)*v-a.get(i0,0)*Z.get(k,0);f=b.get(k,0)*v-b.get(i0,0)*Z.get(k,0)
            if not f:
                if e:return
            elif h is None:h=F(-e,f)
            elif e+f*h:return
        return h
    def intersect(i,j):
        a,b=pencil(i);c,d=pencil(j);Z=a.keys()|b.keys()|c.keys()|d.keys()
        for v in null_basis((a.get(z,0),b.get(z,0),-c.get(z,0),-d.get(z,0)) for z in Z):
            if v[0] and v[2]:return v[1]/v[0],v[3]/v[2]
    by=[defaultdict(set) for _ in range(3)]
    for i,(j,_,_,_) in M.items():
        for k in range(3):
            if k!=j:by[k][A[i][k]].add(i)
    pts=[defaultdict(set) for _ in range(3)]
    for j in range(3):
        F0={A[i][j] for i,(k,*_) in M.items() if k!=j}
        for v in F0:
            for t,x in U[j][v]:pts[j][t].add(v)
    def atom_candidates(i):
        j,_,a0,b0=M[i];a,b=dict(a0),dict(b0);Z=sorted(a.keys()|b.keys(),key=lambda z:len(pts[j].get(z,())))
        x=Z[0]
        for y in Z[1:]:
            if a.get(x,0)*b.get(y,0)!=b.get(x,0)*a.get(y,0):
                return set(pts[j].get(x,()))|set(pts[j].get(y,()))
        return set()
    seen=set();hits=[];N=Counter()
    def hit(i,j,p,kind):
        H=sorted(zip((i,j),p));k=tuple(x for x,y in H)
        if k not in seen:
            seen.add(k);hits.append(dict(pair=k,parameters=[str(y) for x,y in H],type=kind))
    for k,i in enumerate(M):
        j,e,_,_=M[i];t,r=(j+1)%3,(j+2)%3
        for h in (t,r):
            l=(t+r)-h
            for z in G[h][A[i][h]]:
                if i==z:continue
                N['fixed comparisons']+=1
                w=M.get(z)
                if w and w[0]==h:
                    if A[i][l]!=A[z][l]:continue
                    p=line(i,A[z][j])
                    if p is not None:hit(i,z,(p,F(0)),'one unchanged shared')
                elif w and w[0]==j and w[1]!=e:
                    N['dynamic intersections']+=1
                    P0=intersect(i,z)
                    if P0:hit(i,z,P0,'two independent pencil parameters')
                elif w and w[0]==l and w[1]!=e:
                    a=line(i,A[z][j]);b=line(z,A[i][l])
                    if a is not None and b is not None:hit(i,z,(a,b),'two changed axes')
                else:
                    p=line(i,A[z][j])
                    if p is not None and p:hit(i,z,(p,F(0)),'one changed axis')
        for q in atom_candidates(i):
            a=line(i,q)
            if a is None:continue
            for z in by[j][q]:
                w=M[z];h=w[0]
                if w[1]==e or h==j or i>=z:continue
                N['two changes comparison']+=1;b=line(z,A[i][h])
                if b is not None:hit(i,z,(a,b),'two new shared axes')
        if (k+1)%500==0:print('modified terms',k+1,len(M),'hits',len(hits),N,'sec',round(perf_counter()-time0,1),flush=True)
    (HERE/'d27-E20-hidden-edge-deformation-merge-scout.json').write_text(json.dumps(dict(hits=hits,comparison_counts=N,modified_terms=len(M),source=name),indent=2))
    print('done',len(hits),N,'sec',round(perf_counter()-time0,1),flush=True)
if __name__=='__main__':run()
