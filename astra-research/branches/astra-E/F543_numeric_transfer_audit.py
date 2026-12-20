"""Exact integer accounting checks for the F542 rational-family transfer (not a proof of geometric premises)."""
from itertools import combinations_with_replacement
from math import comb,ceil
from pathlib import Path
import json

rows=[]
for m in range(8,15):
 R=8*m+4;r=R-6*m;p=m+6
 assert r==2*m+4
 # Original and enlarged Yang skew budgets: abbreviated H_Z cap l_Z+20-4q.
 assert 5*(r-2*m)==20
 for q in range(5):
  h=m+q
  for lz in range(1,14):
   target=lz+5*(r-h)
   source_noH=5*m-q
   assert target-source_noH==lz+20-4*q

 # Original generic Cartan increments.
 C={}
 for rho in range(5,9):
  for tail in combinations_with_replacement(range(rho+1),4):
   e=(rho,*tail[::-1]);l=sum(e);H=sum((4-i)*e[i] for i in range(5))
   if H<=l+20 and 5*rho+l<=40:C.setdefault((rho,l),[]).append(e)
 assert list(l for rr,l in C if rr==6)==[6,7,10]
 assert [l for rr,l in C if rr==5] ==list(range(5,14))
 assert [32,34,35] > [31,32,33] and all(x>y for x,y in zip([32,34,35],[31,32,33]))

 # q=2 cyclicity and generic diagonal block.
 h=m+2
 assert (4+5*(r-h))==5*m+16-2
 assert m-(r-p)==2
 assert 3*(6*m)//2>R

 # q=1 minimal products and actual shifted band bounds.
 h=m+1
 assert 6+(m-5)-1 == m
 assert 6+(m-4)-1 == h
 assert 4+(m-2)-1 == h
 assert 3+(m-1)-1 == h
 assert 4+(m-3)-1 == m
 assert (m-4)+4+2 == m+2 # Vallès outside projective domain + left +2
 shift_examples={
  "F438_minimal_partial_6x(m-5)": [5*(m-3)-(m+6), r-(m+4)+2],
  "F449_nonsingular_6x(m-4)": [5*(m-2),r-p+1],
  "F449_outside_6x(m-5)": [5*(m-1)-4,r-(m+4)+1],
  "square_block_4x(m-2)": [3*(m-2),r-(m+3)],
  "common_eigenspace_3x(m-1)": [2*(m-2),r-(m+2)],
  "full_group_code_g=m+1": [m-1,r-p],
  "F492_virtual_node_FMM": [2*(m-2),r-(m+3)],
 }
 assert all(low>up for low,up in shift_examples.values())
 assert m+2>max(4+2,4+3) # F490/F491 triple-average deviation

 # h=m: degree and conic test.
 h=m
 source_degree=m-5*m
 skew_image_degree=6+5*m-p
 target_degree=(m-6)+(r-m+5*m-skew_image_degree)
 det=target_degree-source_degree
 assert det==7*m-2 and R-det==p
 assert 6*m-p>2**5
 assert m+6-6-(m-1)+1==2

 # m=10 derivative activation after proving l<=10.
 if m==10:assert m+10<comb(7,2)
 if m==11:
  assert m+10==comb(7,2)
  assert 40-comb(m-6,2)==10+20
  assert (m-5)-2<5
 rows.append(dict(m=m,R=R,r=r,p=p,scalar_gale_min=4*m+ceil((24*m+2)/5),det=det,exclusive=R-det,conics=6*m-p,shift_examples=shift_examples))
Path('F543-MM6-2-M-PARAMETER-COUNTS-AUDIT.json').write_text(json.dumps(rows,indent=2)+'\n')
for x in rows: print(x)
