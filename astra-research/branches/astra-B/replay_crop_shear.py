"""Turn modular scout candidates into rational, exact tensor witnesses and costs."""
from fractions import Fraction as F
import gc,json,sys
from pathlib import Path
from e12_circuit import circuit
from specialize_fmm_crop import cropped

def main(d,limit):
    C=circuit(d,variant='e20')
    source=Path(f'CROP-SHEAR-SCOUT-d{d}.json')
    D=json.loads(source.read_text());assert C[0]==D['shape'] and len(C[3])==D['source_rank']
    ret=[]
    # Distinct geometry classes; prefer both one-sided and two-sided embeddings.
    used=set()
    for q in D['records']:
        a,b=q['anchor'],q['second'];mark=lambda v:(v[0],min(v[1],6));key=(mark(a),mark(b),a[1]==b[1],q['u'],q['v'])
        if key in used:continue
        used.add(key)
        i,j,u,v=q['i'],q['j'],F(q['u']),F(q['v'])
        A=cropped(C,d,[{i},set(),set()],'merge',2,True,(i,j,u,v));A['modular_scout']=q;ret.append(A)
        print(d,len(ret),{k:v for k,v in A.items() if k not in ('stats','modular_scout')},flush=True);gc.collect()
        if len(ret)>=limit:break
    Path(f'CROP-SHEAR-EXACT-d{d}.json').write_text(json.dumps(dict(d=d,source_rank=D['source_rank'],profiles=ret),indent=2)+'\n')

if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 4)
