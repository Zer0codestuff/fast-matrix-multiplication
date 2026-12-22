"""Independently replay ten matched tight projections from actual tapes."""
from fmm_a1869_remaining_lost_line_paired_lift_barrier import exact,mat
from fmm_a1870_exact_nine_saturated_sector_screen import *
def phys(V):return sp.Matrix(36,len(V),lambda i,j:sp.Rational(V[j].get(i,0)))
def tensor_mat(T,mode):
 x,y=(mode+1)%3,(mode+2)%3
 K=sorted({(w[x],w[y])for w in T});R=sorted({w[mode]for w in T})
 I={i:v for v,i in enumerate(R)};J={i:v for v,i in enumerate(K)}
 M=sp.zeros(len(R),len(K))
 for w,z in T.items():M[I[w[mode]],J[w[x],w[y]]]=z
 return M
def block_witness(M):
 (rr,cc)=M.rref()[1],None
 P=M[:,list(rr)].T.rref()[1]
 return dict(rank=len(rr),minor=str(M.extract(list(P),list(rr)).det()))
def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 D=[phys([S[i][h]for i in I])for h in range(3)]
 Laws={(tuple(r['target']),r['core']):r for r in json.load(open('FMM-A1949-tight-short-projections-result.json')) if r['min_gap']==0}
 W0={(tuple(r['E']),r['cut']):r for r in json.load(open('FMM-A1868-remaining-lost-line-constructive-slices-result.json'))}
 G1=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100 or tuple(sorted(d))not in [(3,6,8),(4,5,8)]:continue
  test=Laws[tuple(J),k]
  assert test['target']==J and test['core']==k
  example=test['examples'][0];R=sp.Matrix([[sp.Rational(v)for v in z]for z in example['dual']]);assert R.rank()==2
  A=[list(map(lambda h:len(span(S[i][h]for i in g)),range(3))).index(z)for z in [8,6,4]]
  F=make(S,g,w,t['c']);C=span(T[A[2]]for F0 in F for T in F0)
  assert len(C)==R.cols
  U=[T for F0 in F for T in F0]
  tape=[[{i:Q(v)for i,v in row}for row in T]for T in W0[tuple(J),t['c']]['terms']]
  assert len(tape)==9 and {k:v for k,v in exact(U).items() if v}=={k:v for k,v in exact(tape).items() if v}
  def project(T):
   out=[]
   for Y in T:
    factor=coordinate_target(C,Y[A[2]]);assert factor is not None
    v=R*sp.Matrix([sp.Rational(factor.get(i,0))for i in range(len(C))])
    out.append([Y[A[0]],Y[A[1]],{i:Q(str(v[i]))for i in range(R.rows)if v[i]}])
   return {k:v for k,v in exact(out).items()if v}
  U1=project(U);T1=project(tape);assert U1==T1
  A0={k:v for k,v in exact(U).items()if v}
  dA=tensor_mat({tuple(w0[i]for i in A):v for w0,v in A0.items()},0).rank()
  a1=block_witness(tensor_mat(U1,0));b1=block_witness(tensor_mat(U1,1))
  assert dA==8 and a1['rank']==example['aslices'] and b1['rank']==example['Bwidth']==9-(dA-a1['rank'])
  # Verify that coordinate changes within the selected host extend by
  # identity on both untouched old hosts in all three physical modes.
  bands=[[phys([S[i][h]for i in H[j]+H[j+3]])for j in range(3)]for h in range(3)]
  assert all(sp.Matrix.hstack(*X).rank()==sum(v.rank()for v in X)for X in bands)
  # Recompute the certificate in identical physical coordinates but
  # independently of checkpoint A1869's stored classes.
  N=[phys([S[i][h]for i in J])for h in range(3)]
  da,db,dc=[t[z]for z in ('a','b','c')]
  L=[sp.Matrix.hstack(*F0.T.nullspace()).T*N[h]for h,F0 in enumerate(D)]
  assert [L[da].rank(),L[db].rank(),L[dc].rank()]==[2,1,2]
  v=L[dc].nullspace()[0];j,l=[v0 for v0 in range(3)if v[v0]]
  p=next(x for x in range(L[db].rows)if L[db][x,j])
  ratio=L[db][p,l]/L[db][p,j];assert ratio
  delta=N[db][:,l]-ratio*N[db][:,j]
  band=bands[db][k];assert band.row_join(delta).rank()==band.rank()+1
  assert D[db].row_join(delta).rank()==D[db].rank()
  G1.append(dict(target=J,host=k,first_cut=dc,dual=example['dual'],true_A_before=dA,A_projection=a1,B_projection=b1,
      offset_difference=dict(native_indices=[j,l],ratio=str(ratio),strict_rank_increase=True),
      projected_nonzeros=len(U1),matched_drop=dA-a1['rank']))
  print(J,dc,'kill',dA-a1['rank'],'rank',b1['rank'],'Brank minors',b1['minor'],'protected vector survives',flush=True)
 assert len(G1)==10
 with open('FMM-A1950-tight-quotient-independent-physical-result.json','x')as file:json.dump(G1,file,indent=2,default=str)
if __name__=='__main__':main()
