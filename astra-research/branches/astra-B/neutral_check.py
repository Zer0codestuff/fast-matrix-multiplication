"""Verify tensor if an exact local neighbor saves an operation."""
from pathlib import Path
import sys,json,subprocess
from neutral_frontier import load0,build
from slp_tools import *

def run(phase,names):
 stats=[];all_paths=[]
 for name in names:all_paths.extend(item['path'] for item in json.loads(Path(f'NEUTRAL-{name}.json').read_text()))
 for f in all_paths:
    D,V,T,text=load0(f);p=subprocess.run(['./repair_neighbor2.run'],input=text,stdout=subprocess.PIPE,text=True,check=True)
    lines=p.stdout.splitlines();hdr=lines[0].split();item=dict(source=f,result=hdr[0],machine_counts=list(map(int,hdr[1:])));stats.append(item)
    if hdr[0]=='SOL':
        Q=build([tuple(map(int,x.split())) for x in lines[1:]],T,V)
        assert sum(info(Q).values())<sum(info(D).values())
        base=[parse('sources/201_L.slp',16,48),parse('sources/201_R.slp',16,48),parse('sources/201_P.slp',48,16)];m=['L','R','Pt'].index(phase)
        base[m]=transpose(Q) if phase=='Pt' else Q;assert tensor_ok(*(calc(x)[1] for x in base))==[0,0,0]
        total=sum(sum(info(x).values()) for x in base);assert total<=200
        tag=['L','R','P'][m];out=Path(f'NEUTRAL-IMPROVED-{tag}.slp');out.write_text(fmt(base[m]));item.update(total_other_ops=total,ops=info(base[m]),output=out.name);print(item,flush=True)
        break
 print(phase,'tested',len(stats),'of',len(all_paths),'first success' if stats and stats[-1]['result']=='SOL' else 'none',flush=True)
 Path(f'NEUTRAL-CHECK-{phase}-{names[0]}.json').write_text(json.dumps(stats,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2:])
