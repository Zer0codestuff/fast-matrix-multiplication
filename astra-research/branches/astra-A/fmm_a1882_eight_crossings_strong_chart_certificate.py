"""Protect full reciprocal blocks by an explicit hidden 2x2 multiplication."""
from fmm_a1881_native_slice_annihilator_screen import *
from fmm_a1874_crossing_profile_gap_two import bound,partitions
def encode(A):return [[str(x)for x in r]for r in A.tolist()]
def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  L=prep(F,A);X=sp.Matrix.vstack(*[z[2]for z in L]);Nc=X.nullspace();Nb=[z[3].nullspace()for z in L]
  assert [len(z)for z in Nb]==[1,1]
  assert [len(z[1])for z in L]==[2,2]
  D0=[];Qrecord=[]
  for M,N,X0,Y in L:
   spanU=Y.nullspace();assert len(spanU)==1
   Q0=sp.Matrix.vstack(*[sp.Matrix.hstack(*[(q.T*D).T for D in M])for q in spanU])
   J=Q0.nullspace();assert len(J)==2
   Zs=[sum((x*M0 for x,M0 in zip(q,M)),sp.zeros(*M[0].shape))for q in J]
   I0=sp.Matrix.hstack(*Zs).T.rref()[1];assert len(I0)==2
   M0=sp.Matrix.vstack(*(U[list(I0),:]for U in Zs));assert M0.det()
   D0.append(M0);Qrecord.append(dict(ann=encode(sp.Matrix.hstack(*spanU)),basis=encode(sp.Matrix.hstack(*J)),row_selection=I0))
  X=D0[1]*D0[0].inv()
  M=[X[:,i].reshape(2,2)for i in range(4)]
  i,j=next((x,y)for x,y in it.product(range(2),repeat=2)if M[0][x,y])
  p0=M[0][:,j];q0=M[0][i,:]/p0[i];p1=M[2][:,j]/q0[j];q1=M[1][i,:]/p0[i]
  P=p0.row_join(p1);Q0=q0.col_join(q1)
  assert P.det()*Q0.det() and all(M[2*i+j]==P[:,i]*Q0[j,:]for i in range(2)for j in range(2))
  # Independent full four-by-four slice replay to diagonal repeated coefficient matrix.
  for j in range(4):
   W=sp.diag(D0[0][:,j].reshape(2,2),D0[1][:,j].reshape(2,2))
   Y=sp.diag(sp.eye(2),P.inv())*W*sp.diag(sp.eye(2),Q0.inv())
   assert Y==sp.diag(*[D0[0][:,j].reshape(2,2)]*2)
  R.append(dict(block=k,sectors=Qrecord,transfer=encode(X),left=encode(P),right=encode(Q0),all_four_slices=True))
  print('full',k,'hidden MM2; nonsingular maps verified in all four slices',flush=True)
 V=json.load(open('FMM-A1880-crossing-eight-native-slice-obstruction-result.json'))
 chart={tuple(z['E']):z['cut']for z in V if z['E'] is not None and z['shape'][0]==8}
 assert len(chart)==10
 P={j:[d for d in it.product(range(1,j+1),repeat=3)if bound(d)>=j]for j in range(1,8)}
 U=[]
 for p in partitions(8):
  if len(p)<2 or len(p)>3:continue
  C=[d for d in it.product(*(P[j]for j in p))if 8-max(map(sum,zip(*d)))>2]
  if C:U.append(dict(parts=p,count=len(C),max_widths=sorted(set(tuple(map(max,E))for E in C))))
 assert [(x['parts'],x['max_widths'])for x in U]==[((1,7),[(1,4)]),((2,6),[(2,4)]),((3,5),[(2,3)])]
 with open('FMM-A1882-eight-crossings-strong-chart-certificate-result.json','x')as file:
  json.dump(dict(MM2=R,charts=[dict(E=E,cut=c)for E,c in sorted(chart.items())],profiles=U),file,indent=2)
if __name__=='__main__':main()
