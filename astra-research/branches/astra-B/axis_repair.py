"""Repair the cheapest exactly verified new rank-48 shear-based tensors."""
from pathlib import Path
from slp_tools import *
from neutral_frontier import load0,build
import sys,json,subprocess

def run(stems,solver='neighbor2',cap='999999'):
 summary=[]
 for name in stems:
    current=[];entries=[]
    for t,phase in enumerate(('L','R','Pt')):
        f=f'{name}-{phase}.slp'
        try:D,V,T,text=load0(f)
        except AssertionError:current.append(parse(f,16,48));entries.append(dict(phase=phase,result='skip: packing envelope'));continue
        cmd=['./repair_neighbor2.run'] if solver=='neighbor2' else (['./repair_chain3.run','0',cap] if solver=='chain3' else ['./repair_beam4.run','0',cap,'3','29'])
        data=subprocess.run(cmd,input=text,stdout=subprocess.PIPE,text=True,check=True).stdout.splitlines();hdr=data[0].split()
        entry=dict(phase=phase,result=hdr[0],machine_counts=list(map(int,hdr[1:])));entries.append(entry)
        if hdr[0]=='SOL':
            Q=build([tuple(map(int,x.split())) for x in data[1:]],T,V);assert sum(info(Q).values())<sum(info(D).values());D=Q;entry['slot_ops']=info(Q)
        current.append(D)
    current[2]=transpose(current[2]);actual=sum(sum(info(x).values()) for x in current);assert tensor_ok(*(calc(D)[1] for D in current))==[0,0,0]
    result=dict(stem=name,total=actual,results=entries);summary.append(result);print(result,flush=True)
    if actual<=200:
        for k,M in zip(('L','R','P'),current):Path(f'{name}-IMPROVED-{k}.slp').write_text(fmt(M))
        break
 Path(f'AXIS-REPAIR-{solver}-{stems[0]}.json').write_text(json.dumps(summary,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[3:],sys.argv[1],sys.argv[2])
