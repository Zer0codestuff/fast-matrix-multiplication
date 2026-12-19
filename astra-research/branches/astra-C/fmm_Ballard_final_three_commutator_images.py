"""Simultaneous Strassen commutator-image bound for rank n+2."""
from pathlib import Path
src=Path('fmm_Ballard_nine_locus_cover.py').read_text();src=src[src.index('from pathlib'):src.index('def attempt(')].replace("P.add_argument('--out',required=True);P.add_argument('--only',default='*');a=P.parse_args()","")
exec(src)
from random import Random
from itertools import combinations
S=load('C-FMM-376-Ballard-nine-verified-coverage.json')['case_ids'];O=[]
rng=Random(380)
for ix,ids in S.items():
 found=False
 for m in range(3):
    A,B,C1=make_terms(ids,m,None)
    if B.rows!=6 or C1.rows!=6:continue
    M=[B*Matrix.diag(*list(A[i,:]))*C1.T for i in range(A.rows)]
    nr=A.rows
    R0=[list(Matrix.eye(nr)[i,:]) for i in range(nr)]
    for tr in range(80):
       vals=R0 if tr==0 else [[rng.randrange(-2,3) for _ in range(nr)] for y in range(nr)]
       L=[sum((q*N for q,N in zip(v,M)),Matrix.zeros(6)) for v in vals]
       A0=L[0]
       if A0.det()==0:continue
       inv=A0.inv();H=[x*inv for x in L[1:]]
       R=[[None for y in H] for x in H];J=[[None for y in H] for x in H]
       data=[]
       for i,j in combinations(range(len(H)),2):
          X=H[i]*H[j]-H[j]*H[i]
          W=row(X.T);r=len(W);R[i][j]=R[j][i]=W;J[i][j]=J[j][i]=row(X)
          if r>4:
             out=dict(case=int(ix),ids=ids,mode=m,kind='one',ranks=[r],basis=vals,indices=[i,j]);found=True;break
       if not found:
          for k in range(len(H)):
           indices=[j for j in range(len(H)) if j!=k and len(R[k][j])==4]
           if len(indices)<2:continue
           for side,Z in [('image',R),('row',J)]:
              W=Z[k][indices[0]]
              for j in indices[1:]:W=intersect(W,Z[k][j],6)
              data.append((k,side,len(W),indices))
              if len(W)<2:
                out=dict(case=int(ix),ids=ids,mode=m,kind='intersection',shape=[6,6],center=k,side=side,
                         comm_indices=indices,intersection_dim=len(W),basis=vals)
                found=True;break
           if found:break
       if found:
          print(out,flush=True);O.append(out);break
       if tr<=1:print(ix,m,'try',tr,'ranks',[len(R[i][j]) for i,j in combinations(range(len(H)),2)],'int',data,flush=True)
    if found:break
 if not found:print(ix,'none',flush=True)
 Path('C-FMM-381-Ballard-final-three-commutator-images.json').write_text(json.dumps(O,indent=2))
