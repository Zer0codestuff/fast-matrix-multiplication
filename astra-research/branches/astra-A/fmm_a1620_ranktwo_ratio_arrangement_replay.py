"""Audit the exact small support assumptions for the extended exterior commutator flags."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)];L=sp.eye(9)[:,8]
 Flags=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
 Arr=json.loads(Path('FMM-A1552-all-exterior-parameters-sharp-ratio-cones-result.json').read_text())
 Theta=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 stats=[]
 def inter(G):
    Z=sp.Matrix.vstack(*[a.T for b in G for a in b.nullspace()])
    return Z.nullspace()
 for d,q in zip(Flags,Arr):
    h=d['axis'];ax=[h,(h+1)%3,(h+2)%3];ref=d['source']['reference']
    B=sp.Matrix(d['flags_basis']).applyfunc(sp.Rational)
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(9)]
    N=sum((z*m for z,m in zip(ref,M)),sp.zeros(9));G=N.inv()
    C=[B.inv()*Q*G*B for Q in M]
    LB=B.inv()*L;LC=L.T*G*B
    Gs=[sp.Matrix(v['rows']).applyfunc(sp.Rational)for v in q['maximal_exceptional_spaces']if len(v['rows'])==3]
    assert len(Gs)==6
    edges=[tuple(a)for a in q['matched_edges']];rs=[i for i,j in edges];cs=[j for i,j in edges]
    i,j,_=q['native_corner'][0]
    r1,r2=sorted(q['remaining_rows'],key=lambda t:bool(LB[t]))
    s1,s2=sorted(q['remaining_cols'],key=lambda t:bool(LC[t]))
    assert [LB[i],LB[r1],LC[j],LC[s1]]==[0]*4 and LB[r2] and LC[s2]
    Chi=[[z[k,k]for z in C[:8]]for k in range(9)]
    for Y in C[:8]:
      for k in (i,r1,r2):
        assert all(not Y[k,l]for l in range(9)if l!=k)
      for k in (j,s1,s2):
        assert all(not Y[l,k]for l in range(9)if l!=k)
    E0=C[8]
    assert all(not E0[k,l]for k in (i,r1,r2)for l in (j,s1,s2)if (k,l)!=(i,j))
    assert E0[i,j]
    O=set(tuple(z)for z in d['support_offdiag'])
    assert all((a,b)in O for a,b in edges)
    for K in it.combinations(range(6),4):
       assert sum(all((rs[i],j0) in O for i,j0 in zip(K,z))for z in it.permutations([cs[i]for i in K]))==1
    for K in it.combinations(range(6),5):
       assert sum(all((rs[i],j0) in O for i,j0 in zip(K,z))for z in it.permutations([cs[i]for i in K]))==1
    tri=[];target=sp.Matrix(Theta[str(h)][0]['base_direction'][:8])
    for K in it.combinations(range(6),3):
       T=inter([Gs[i0]for i0 in K])
       if T:
          assert len(T)==1 and sp.Matrix.hstack(T[0],target).rank()==1
          tri.append(K)
    assert len(tri)==4
    stats.append(dict(axis=h,ranks=[sp.Matrix([Chi[i0]]).rank()for i0 in range(9)],char_vectors=[[str(v)for v in a]for a in Chi],
                       triples=tri,common_triple_direction=list(map(str,target)),base_rows=[i,r1,r2],base_cols=[j,s1,s2],LC_s2=str(LC[s2]),LB_r2=str(LB[r2])))
    print(h,'tri',tri,'missing rows',i,r1,r2,'cols',j,s1,s2,flush=True)
 with Path('FMM-A1620-ranktwo-ratio-arrangement-replay-result.json').open('x')as file:json.dump(stats,file,indent=2)
if __name__=='__main__':main()
