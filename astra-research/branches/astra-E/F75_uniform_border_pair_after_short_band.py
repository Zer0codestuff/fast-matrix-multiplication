"""One exact merged border pair per star when the short-square mask has width d−1."""
from pathlib import Path
from time import perf_counter
from E37_odd_shear_symbolic import value,coords,L,D,m
import json
p=Path(__file__).parent

def run():
 t0=perf_counter();X=[];V=(0,1,2,3,L,6,7,8,9)
 for h in (3,6):
   a=('column',(h,L),4);b=('column',(h,D),4);q=((1,0),(1,L));u=value(0,q,a,());v=value(0,q,b,());assert u and v;ca=cb=0
   for row,col in coords(0,V,()):
      if col[0]==1 and col[1]!=L:continue
      assert v*value(0,(row,col),a,())-u*value(0,(row,col),b,())==0,(h,row,col,u,v);ca+=1
   for q0 in coords(2,V,()):
      assert value(2,q0,a,())==value(2,q0,b,());cb+=1
   X.append(dict(h=h,tags=(a,b),A_border_coefficient_ratios=[str(u),str(v)],common_other_leg_checks=cb,masked_A_ratio_checks=ca))
 J=dict(source='E35 strong two consecutive cuts after short-square width d−1 band, F66',scope='two outgoing border terms per selected star, merge in third factor because original C matches and masked original A proportional',d_min=5,total=sum(z['common_other_leg_checks']+z['masked_A_ratio_checks']for z in X),facts=X,sec=perf_counter()-t0);(p/'F75-UNIFORM-SHORT-BAND-BORDER-PAIR.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run()
