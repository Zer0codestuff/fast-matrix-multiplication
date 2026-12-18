"""Find a disjoint 3-adic deficit certificate via two-term cyclic invariants."""
from invariant_gauge import val3,norm
from verify_tensor import read
import numpy as np
from pathlib import Path
import math,itertools,collections,json,sys

def main():
    d,terms,r,l,h=read(sys.argv[1] if len(sys.argv)>1 else '../../../.local/ref/matmul/7x7x9_m313_Q.json');m,n,p=d
    R=len(terms);norms=[norm(f,w) for w,*f in terms]
    D=[]
    for k,s in enumerate(((m,n),(n,p),(p,m))):
        V=np.zeros((R,math.prod(s)),dtype=np.int64)
        for t,(_,a) in enumerate(norms):
            for i,z in a[k]:V[t,i]=z
        D.append(V.reshape((R,*s)))
    U,V,W=D
    C=max(int(np.max(np.abs(a))) for a in D)
    assert (m*n*p)**2*C**6<2**63
    # Pair only a deficient term against a clean term. Each edge can certify at most
    # the original deficit of its one dirty term. Use sign-free mathematical traces.
    Z=[val3(x) for x,_ in norms];bad=[i for i in range(R) if Z[i]<0];good=[i for i in range(R) if not Z[i]]
    adj={i:[] for i in bad};frames={}
    for i in bad:
     for j in good:
        w=norms[i][0]*norms[j][0]
        X,Y=(i,j),(i,j)
        best=None
        for a,b in itertools.product((0,1),repeat=2):
            A=U[i]@V[X[a]]@W[Y[b]]
            B=U[j]@V[X[1-a]]@W[Y[1-b]]
            for conn,K in [(True,int(np.trace(A@B))),(False,int(np.trace(A))*int(np.trace(B)))]:
                q=w*K;k=val3(q)
                if k<0 and (best is None or k<best[0]):best=(k,a,b,conn,str(q))
        if best:
            frames[i,j]=best
            if best[0]==Z[i]:adj[i].append(j)
    # First attempt to match every deficit at full weight; otherwise use a first-order stage.
    seen={}
    def augment(i,used):
        for j in adj[i]:
            if j in used:continue
            used.add(j)
            if j not in seen or augment(seen[j],used):
                seen[j]=i;return True
        return False
    for i in sorted(bad,key=lambda i:(Z[i],len(adj[i]))):augment(i,set())
    match=sorted((i,j,frames[i,j]) for j,i in seen.items())
    out=dict(sha=h,initial_counts=dict(collections.Counter(Z)),factors_for_each_dirty=[[i,len(adj[i])] for i in bad],
             disjoint_pairs=match,total_deficit_lower=-sum(z[0] for _,_,z in match),
             total_deficit_original=-sum(min(v,0) for v in Z))
    with Path(sys.argv[2] if len(sys.argv)>2 else 'gauge_weighted_matching_result.json').open('x') as q:json.dump(out,q,indent=2);q.write('\n')
    print(json.dumps({k:v for k,v in out.items() if k!='disjoint_pairs'}))
if __name__=='__main__':main()
