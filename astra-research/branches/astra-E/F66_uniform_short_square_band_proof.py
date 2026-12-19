"""Uniform symbolic supports of the short-square masked B rank-one star cohorts."""
from pathlib import Path
from itertools import product
import sys,json,time
from E37_odd_shear_symbolic import value,coords,L,D,m
p=Path(__file__).parent

def run():
 t0=time.time();A=[];R=tuple(coords(0,(0,1,2,3,L,6,7,8,9),cut=()));
 def check(tag,h,C0):
   eq=0
   for row,col in R:
      x=value(0,(row,col),tag,cut=());
      if col not in C0 or row not in ((1,0),(1,h)):
        assert not x,(tag,row,col,x)
      elif row==(1,0):assert x+value(0,((1,h),col),tag,cut=())==0,(tag,row,col,x)
      eq+=1
   A.append(dict(tag=tag,row_ray=((1,0),(1,h)),columns=sorted(C0),rows_checked=eq))
 q0={b for a,b in R if b[0]==1};q1={b for a,b in R};
 for h in (3,6):
   for j in (0,1,2,3,L,6,7):
     if j==h:continue
     for k,s in (('edge',0),('edge',3),('column',4)):
       check((k,(h,j),s),h,q0 if j==L else {(1,j),(1,h)})
   for x in (1,3):check(('vert',(h,),x),h,{(1,h)})
   check(('boundary',(h,),15),h,q0);check(('column',(h,D),4),h,q0)
 check(('tri',(0,2,3),1),3,q1)
 J=dict(source='E35 strong two consecutive cuts, fresh gamma (2,3) and anchor0',orientation=(2,0,1),formal_m='d-5',domain='integer d>=5, ignore missing orbit patterns for smaller d',axis_masks='k>=1 and w>=k; rows of the B short-square leg all columns in masked strip of width w',facts=A,exact_coeff_rows=sum(z['rows_checked']for z in A),seconds=time.time()-t0)
 (p/'F66-E35-SHORT-SQUARE-BAND-UNIFORM-SUPPORTS.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='facts'},flush=True)
if __name__=='__main__':run()
