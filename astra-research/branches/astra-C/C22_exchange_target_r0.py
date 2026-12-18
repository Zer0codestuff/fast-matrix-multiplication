"""Probe the r=0 pencil after each exact gauge, retaining square IDs for original slots."""
from pathlib import Path
import gzip,sys,json,os
from lita_multi_cut import square,ref
from lita_transport_bridge import move
from lita_exact_block_rank import BASE,OLD,read,write
from C22_six_cut_parametric import gauge_pivots,labels
from C22_targeted_second_border import check

n=28;d=n//2;A=labels(d);F,G=gauge_pivots(d);G[2]=A['T',0,2,d,9];R=json.load(gzip.open(OLD/'recipes.json.gz','rt'))
double=os.getenv('C22_FIFTH_EXCHANGE')=='1'
if double:F[3]=A['T',0,1,3,4]
S=square(ref,n)
for i,t in enumerate(R['22x28x28_m9125_Q.txt.gz']['steps'][:4]+[dict(cut=(0,0,'col'),square_ids=True,pivots=F),dict(cut=(0,d-3,'row'),square_ids=True,pivots=G)]):S,_=move(S,None,t)
ids0=list(map(int,S.ids));dead=set(A['B',r,i] for r in (2,3) for i in [14,16,15,23,0]);ids=[i for i in ids0 if i not in dead]+list(range(-1,-9,-1));out=[]
case=[('22x28x28_m9127_C22_exchange2_393_borders_Q.txt.gz',None),('22x28x28_m9123_C22_axis2_exchange393-Cfirst_Q.txt.gz','C-FMM-23-optimize-exchange393-Cfirst-axis2.json'),('22x28x28_m9121_C22_axis0_exchange393-CthenA_Q.txt.gz','C-FMM-23-optimize-exchange393-CthenA-axis0.json')]
if double:case=[('22x28x28_m9125_C22_fifth3_20_borders_Q.txt.gz',None),('22x28x28_m9121_C22_axis2_exchange20-Cfirst_Q.txt.gz','C-FMM-23-optimize-exchange20-Cfirst-axis2.json'),('22x28x28_m9119_C22_axis0_exchange20-CthenA_Q.txt.gz','C-FMM-23-optimize-exchange20-CthenA-axis0.json')]
for model,o in case:
 if o:
  L=json.load(open(BASE/o));old=set(L['terms_removed']);print('removed IDs',[(i,ids[i]) for i in sorted(old)],flush=True);ids=[z for i,z in enumerate(ids) if i not in old]
 J=check(BASE/model,ids,0,tag="_exchange20" if double and "Cfirst" in model else "");print({k:v for k,v in J.items() if k not in ('raw_terms','replacement')},flush=True);out.append(J)
(BASE/('C-FMM-25-exchange20-site0-all-gauges.json' if double else 'C-FMM-25-exchange393-site0-all-gauges.json')).write_text(json.dumps(out,default=str,indent=2)+'\n')
