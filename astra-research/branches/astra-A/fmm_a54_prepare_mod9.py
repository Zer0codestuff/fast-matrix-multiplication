"""Lossless coordinate checks for the principal-part subset sum, without classifying poles."""
from fmm_a53_principal_partition_floor import *

def sub(x,y,a,p):return [(u-a*v)%p for u,v in zip(x,y)]

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('meta',type=Path);a=p.parse_args()
  sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  I=[];X=[]
  for i,t in enumerate(D):
     q=t[0][1]*t[1][1]*t[2][1]
     if q.denominator==1:continue
     assert q.denominator in (3,9)
     I.append(i);X.append({l:u*int(9*q)%9 for l,u in flat([r[0] for r in t],tuple(sh[k]*sh[(k+1)%3] for k in range(3))).items() if u*int(9*q)%9})
  R={}
  for j,v in enumerate(X):
    for i,x in v.items():
      if i not in R:R[i]=[0]*len(I)
      R[i][j]=x
  B={};C={};selected=[]
  def red(row):
     w=list(row)
     for i,v in B.items():
       if w[i]:w=sub(w,v,w[i],9)
     return w
  for i,r in sorted(R.items()):
     w=red(r);j=next((k for k,x in enumerate(w) if x%3),None)
     if j is not None:
        x=pow(w[j],-1,9);B[j]=[u*x%9 for u in w];selected.append(i)
  for i,r in sorted(R.items()):
     w=red(r);assert all(x%3==0 for x in w);w=[x//3 for x in w]
     for j,v in C.items():
       if w[j]:w=sub(w,v,w[j],3)
     j=next((k for k,x in enumerate(w) if x),None)
     if j is not None:
        x=pow(w[j],-1,3);C[j]=[u*x%3 for u in w];assert i not in selected;selected.append(i)
  for i,r in R.items():
     w=red(r);assert all(x%3==0 for x in w);w=[x//3 for x in w]
     for j,v in C.items():
       if w[j]:w=sub(w,v,w[j],3)
     assert not any(w)
  meta=dict(format=sh,dirty_ids=I,unit_coordinate_pivots=len(B),secondary_coordinate_pivots=len(C),
     selected_tensor_flat_coordinates=selected,num_nonzero_tensor_coordinates=len(R))
  with a.out.open('x') as q:
     print(len(I),len(selected),file=q)
     for j in range(len(I)):print(*(R[i][j] for i in selected),file=q)
  with a.meta.open('x') as q:json.dump(meta,q,indent=2);q.write('\n')
  print(meta)
if __name__=='__main__':main()
