"""Exact signed/dyadic 3->2 re-synthesis on public 201-side DAGs."""
from pathlib import Path
from slp_tools import *
import json,sys,subprocess,datetime

def canon(x):
 return NEG(x) if next((a for a in reversed(x) if a),0)<0 else x

def run(phase,start,limit):
 src={'L':'sources/201_L.slp','R':'sources/201_R.slp','Pt':'201-Pt.slp'}[phase]
 sl=parse(src,16,48);raw,T=calc(sl);U=[canon(v) for v in raw];index={v:i for i,v in enumerate(U)}
 assert len(index)==len(U) and max(max(abs(x) for x in z) for z in U)<=2
 assert all(q.denominator in (1,2) for z in U for q in z)
 targets=sorted({index[canon(x)] for x in T});optional=[i for i in range(16,len(U)) if i not in targets]
 text=[f'{len(U)} 16 {len(optional)} {len(targets)}',' '.join(map(str,optional)),' '.join(map(str,targets))]
 text+=[' '.join(str(int(16*u)) for u in row) for row in U]
 out=subprocess.run(['./repair_chain3.run',str(start),str(limit)],input='\n'.join(text)+'\n',stdout=subprocess.PIPE,text=True,check=True)
 lines=out.stdout.splitlines();hdr=lines[0].split();log=dict(phase=phase,source=src,baseline_ops=info(sl),start=start,limit=limit,
       full_cut_count=math.comb(len(optional),3),result=hdr[0],machine_counts=list(map(int,hdr[1:])))
 if hdr[0]=='SOL':
    nd=[('in',i,0) for i in range(16)];ref={i:i for i in range(16)}
    for a,b,z,k,s in (tuple(map(int,v.split())) for v in lines[1:]):
        assert z not in ref
        if k<2:
            nd.append(('add',(ref[a],F(s)),(ref[b],F(s if k==0 else -s))))
        else:
            assert s==1 and k in (2,3);nd.append(('sca',ref[a],F(2 if k==2 else F(1,2))))
        ref[z]=len(nd)-1
    S=prune(dict(nin=16,nodes=nd,outputs=[(ref[index[canon(x)]],F(1 if canon(x)==x else -1)) for x in T]));res=calc(S)[1];assert res==T
    log.update(found_ops=info(S),actual_saved=sum(info(sl).values())-sum(info(S).values()));assert log['actual_saved']>0
    path=f'CHAIN3-{phase}.slp';Path(path).write_text(fmt(S));log['output']=path
    maps=[parse('sources/201_L.slp',16,48),parse('sources/201_R.slp',16,48),parse('sources/201_P.slp',48,16)];maps[['L','R','Pt'].index(phase)]=transpose(S) if phase=='Pt' else S
    log['tensor_order']=tensor_ok(*(calc(D)[1] for D in maps));log['total_other_ops']=sum(sum(info(D).values()) for D in maps)
    if phase=='Pt':Path('CHAIN3-P.slp').write_text(fmt(maps[2]))
 Path(f'CHAIN3-{phase}-{start}-{limit}.json').write_text(json.dumps(log,indent=2)+'\n');print(log,flush=True)
if __name__=='__main__':
 import math
 run(sys.argv[1] if len(sys.argv)>1 else 'Pt',int(sys.argv[2]) if len(sys.argv)>2 else 0,int(sys.argv[3]) if len(sys.argv)>3 else 999999)
