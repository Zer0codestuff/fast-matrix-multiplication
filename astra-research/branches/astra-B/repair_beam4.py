"""Constructive 4->3 search: beam pruning is not an impossibility certificate."""
from pathlib import Path
import sys,json,subprocess
from neutral_frontier import load0,build
from slp_tools import *

def run(phase,start,limit,beam,seed):
 src={'L':'sources/201_L.slp','R':'sources/201_R.slp','Pt':'201-Pt.slp'}[phase];D,V,T,text=load0(src)
 p=subprocess.run(['./repair_beam4.run',str(start),str(limit),str(beam),str(seed)],input=text,stdout=subprocess.PIPE,text=True,check=True)
 lines=p.stdout.splitlines();hdr=lines[0].split();item=dict(source=src,phase=phase,result=hdr[0],machine_counts=list(map(int,hdr[1:])),start=start,limit=limit,beam=beam,seed=seed)
 if hdr[0]=='SOL':
    Q=build([tuple(map(int,x.split())) for x in lines[1:]],T,V);assert sum(info(Q).values())<sum(info(D).values())
    base=[parse('sources/201_L.slp',16,48),parse('sources/201_R.slp',16,48),parse('sources/201_P.slp',48,16)];m=['L','R','Pt'].index(phase)
    base[m]=transpose(Q) if phase=='Pt' else Q;assert tensor_ok(*(calc(x)[1] for x in base))==[0,0,0]
    total=sum(sum(info(x).values()) for x in base);assert total<=200
    tag=['L','R','P'][m];out=Path(f'BEAM4-IMPROVED-{tag}.slp');out.write_text(fmt(base[m]));item.update(total_other_ops=total,ops=info(base[m]),output=out.name)
 print(item,flush=True)
 Path(f'BEAM4-{phase}-{start}-{limit}-{beam}-{seed}.json').write_text(json.dumps(item,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'Pt',*(tuple(map(int,sys.argv[2:])) if len(sys.argv)>2 else (0,400,4,29)))
