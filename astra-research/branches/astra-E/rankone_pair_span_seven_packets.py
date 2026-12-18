"""Search 7→6 recombinations whose new rank-one pairs stay in the old seven-pair span."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
import gzip,json,sys
from pathlib import Path
from merge_weighted_pairs_exact import load,read
from rankone_slice_locus_packets import exact_rows,kernel
from scout_one_vertex_pair_kernels import trace_post_e20
HERE=Path(__file__).resolve().parent


def basis_vectors(q,j,weights=False):
    V=[dict(r[j]) for w,r in q];I=sorted({i for a in V for i in a});A=[[a.get(i,0)*(w if weights else 1) for (w,_),a in zip(q,V,strict=True)] for i in I];Z,_=exact_rows(A);return Z


def exterior(A,i,j):return [A[q][i]*A[r][j]-A[r][i]*A[q][j] for q,r in combinations(range(len(A)),2)]


def make_rankone(P,V):
    D={(i,j):q for (i,j),q in zip(combinations(P,2),V,strict=True)}
    if not all(D.values()):return None
    a=P[0];b,c=P[1:3];g= D[a,b]*D[a,c]/D[b,c]
    z={a:F(1)}|{i:D[a,i]/g for i in P[1:]}
    if not all(z[i]*z[j]*g==D[i,j] for i,j in D):return None
    return [z.get(i,F(0)) for i in range(7)]


def possible_subspace(A,axis):
    n=len(A);r=(axis+1)%3;s=(axis+2)%3;U=basis_vectors(A,r);V=basis_vectors(A,s);Z=basis_vectors(A,axis,True);assert n==7 and len(Z)==5
    C={};G=set()
    for i,j in combinations(range(n),2):
        x,y=exterior(U,i,j),exterior(V,i,j);C[i,j]=[a*b for a in x for b in y]
        if not any(C[i,j]):G.add((i,j))
    cliques=[];exceptional=[];uncertain=0;blocked=0
    for g in range(1,1<<n):
        S=tuple(i for i in range(n) if (g>>i)&1);R=list(combinations(S,2));E=[x for x in R if x not in G]
        if not E:cliques.append(S);continue
        # All pair products on the selected support are nonzero. Ignore
        # automatic coordinates of the wedge system, then classify its kernel.
        B=kernel(zip(*(C[e] for e in E)),len(E))
        if not B or any(not any(v[i] for v in B) for i in range(len(E))):blocked+=1;continue
        if len(B)==1 and len(E)==len(R):
            x=make_rankone(S,B[0]);
            if x:exceptional.append(x)
            else:blocked+=1
        else:uncertain+=1
    cliques=[q for q in cliques if not any(set(q)<set(r) for r in cliques)];u,v=kernel(Z,n);probes=[F(0),F(1),None]
    # Each clique intersection changes support only when one l_i vanishes.
    # An exceptional line enters only at its linear equation on l.
    for X in exceptional+[[F(int(i==j)) for i in range(n)] for j in range(n)]:
        b,c=sum(a*x for a,x in zip(u,X)),sum(a*x for a,x in zip(v,X))
        if c:probes.append(-b/c)
    t0=next(F(t) for t in range(n+len(probes)+8) if F(t) not in probes);probes.append(t0)
    best=0;W=None
    for t in set(probes):
        L=v if t is None else [x+t*y for x,y in zip(u,v)];X=[]
        for U0 in cliques:
            h=[L[i] for i in U0]
            for z in kernel([h],len(h)):
                x=[F(0)]*n
                for i,y in zip(U0,z):x[i]=y
                X.append(x)
        X.extend(z for z in exceptional if not sum(a*b for a,b in zip(L,z)));Q,_=exact_rows(X)
        if len(Q)>best:best=len(Q);W=L,Q
        if best==n-1:break
    out=dict(orientation=axis,rankone_cliques=cliques,verified_exceptional=[list(map(str,v)) for v in exceptional],
             support_cases_unclassified=uncertain,blocked=blocked,best_hyperplane_rankone_span=best)
    if best==n-1:out['hyperplane']=list(map(str,W[0]));out['basis']=[list(map(str,v)) for v in W[1]]
    return out


def run(p):
    X=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-koszul-packet-rank-obstructions.json')))
    B=[q for q in X if len(q['ids'])==7 and q['span_dims']==[5,5,5] and q['koszul_lower']==6];C=trace_post_e20(27);G=defaultdict(list)
    for x in B:G[tuple(sorted(C[i][1] for i in x['ids']))].append(x)
    A=[(q[0],len(q)) for q in G.values()];I={i for q,_ in A for i in q['ids']};D={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in I:D[i]=read(L)
    out=[]
    for q,k in A:
        Q=[D[i] for i in q['ids']];R=[possible_subspace(Q,j) for j in range(3)];row=dict(ids=q['ids'],copies=k,results=R);out.append(row)
        print(q['ids'],k,[(v['best_hyperplane_rankone_span'],len(v['verified_exceptional']),v['support_cases_unclassified']) for v in R],flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-rank-one-seven-hyperplanes.json')).write_text(json.dumps(out,indent=2))

if __name__=='__main__':run(sys.argv[1])
