"""Independent exact replication of all 33 anchor obstruction certificates."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import json
P=Path('C-FMM-388-Ballard-case449-general-position-audit.json')
p=json.loads(P.read_text());assert p['proved'] and p['required']==33
assert len({r['t'] for r in p['anchors']})==33 and p['mode']==1 and p['case']==449
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for s in range(3):
  for v in uu:terms.append([v[(j-s)%3].tolist() for j in range(3)])
W=[]
for m in (1,2,0):
 D=Matrix([terms[i][m] for i in p['ids']]).T
 q=list(D.T.rref()[1]);W.append(D[q,:])
A,B,C=W
assert (A.rows,B.rows,C.rows)==(5,6,6)
S=[B*Matrix.diag(*list(A[i,:]))*C.T for i in range(A.rows)]
pairs=list(combinations(range(4),2));triples=list(combinations(range(4),3));pair_index={p:i for i,p in enumerate(pairs)}
def wedge_rank_form(F):
    Q=Matrix.hstack(*F.T.nullspace()).T
    E=Matrix.zeros(Q.rows*6,24)
    for r,J in enumerate(pairs):
       for i in range(4):
          if i in J:continue
          z=triples.index(tuple(sorted((*J,i))))
          s=(-1)**len([j for j in J if j<i])
          E[r*Q.rows:(r+1)*Q.rows,i*6:(i+1)*6]=s*Q[:,z*6:(z+1)*6]
    return E.nullspace()
out=[]
for anchor in p['anchors']:
 t=anchor['t'];X=sum((t**i*q for i,q in enumerate(S)),Matrix.zeros(6))
 assert str(X.det())==anchor['det'] and X.det()!=0
 R=[s*X.inv() for s in S[1:]]
 C0={(i,j):R[i]*R[j]-R[j]*R[i] for i,j in pairs}
 G=Matrix.zeros(24)
 for ir,(a,b,c) in enumerate(triples):
    for j,k,l,sg in [(a,b,c,1),(a,c,b,-1),(b,c,a,1)]:
       G[ir*6:(ir+1)*6,l*6:(l+1)*6]=sg*C0[j,k]
 assert G.rank()==11
 # The j-th dual input block corresponds to the complementary triple via wedge volume.
 G1=Matrix.vstack(*[(-1)**j*G.T[j*6:(j+1)*6,:] for j in reversed(range(4))])
 As=wedge_rank_form(G);Bs=wedge_rank_form(G1)
 assert len(As)==3 and len(Bs)==1
 D=Matrix.zeros(36,12)
 for si,a in enumerate(As):
   for j in range(4):
      d0=[(-a[6*i:6*(i+1),:] if l==j else a[6*l:6*(l+1),:] if i==j else Matrix.zeros(6,1)) for i,l in pairs]
      D[:,si*4+j]=Matrix.vstack(*d0)
 T=Matrix.vstack(*(C0[q] for q in pairs))
 assert D.rank()==9 and D.row_join(T).rank()==10
 r=dict(t=t,select_det=anchor['det'],compound_rank=11,allowable_left=len(As),allowable_right=len(Bs),linear_ranks=[9,10])
 out.append(r)
print('Audited',len(out),'independent anchors for case 449')
Path('C-FMM-390-Ballard-case449-commutator-independent-audit.json').write_text(json.dumps(dict(case=449,ids=p['ids'],anchors=out,proved=True),indent=2))
