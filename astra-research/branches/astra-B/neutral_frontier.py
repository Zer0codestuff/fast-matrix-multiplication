"""Enumerate exact neutral helper exchanges, then look for 2->1 improvements."""
from pathlib import Path
from slp_tools import *
import json,sys,subprocess

def canon(x):return NEG(x) if next((a for a in reversed(x) if a),0)<0 else x

def build(seq,T,V):
 nd=[('in',i,0) for i in range(16)];ref={i:i for i in range(16)};index={x:i for i,x in enumerate(V)}
 for a,b,z,k,s in seq:
    assert z not in ref
    if k<2:
        nd.append(('add',(ref[a],F(s)),(ref[b],F(s if k==0 else -s))))
    else:
        assert s==1 and k in (2,3);nd.append(('sca',ref[a],F(2 if k==2 else F(1,2))))
    ref[z]=len(nd)-1
 Q=prune(dict(nin=16,nodes=nd,outputs=[(ref[index[canon(x)]],F(1 if canon(x)==x else -1)) for x in T]));assert calc(Q)[1]==T
 return Q

def load0(p):
 D=parse(p,16,48);raw,T=calc(D);V=[canon(v) for v in raw];index={v:i for i,v in enumerate(V)};assert len(index)==len(V)
 tg=sorted({index[canon(x)] for x in T});optional=[i for i in range(16,len(V)) if i not in tg]
 assert all(v.denominator in (1,2,4,8) and abs(v)<=4 for row in V for v in row)
 src=[f'{len(V)} 16 {len(optional)} {len(tg)}',' '.join(map(str,optional)),' '.join(map(str,tg))]
 src+=[' '.join(str(int(64*u)) for u in row) for row in V]
 return D,V,T,'\n'.join(src)+'\n'

def run(phase,prefix,src=None,limit=250,seed=0):
 src=src or {'L':'sources/201_L.slp','R':'sources/201_R.slp','Pt':'201-Pt.slp'}[phase]
 D,V,T,text=load0(src)
 p=subprocess.run(['./repair_neutral1.run',str(limit),str(seed)],input=text,stdout=subprocess.PIPE,text=True,check=True)
 out=p.stdout.splitlines();h=0;records=[];folder=Path('neutral-frontier');folder.mkdir(exist_ok=True)
 while h<len(out):
    z=out[h].split();h+=1
    if z[0]=='TOTAL':print(phase,prefix,*z,flush=True);break
    _,cut,size,k=z;size=int(size);seq=[tuple(map(int,x.split())) for x in out[h:h+size]];h+=size
    D1=build(seq,T,V);q1,F1=calc(D1);stats=info(D1)
    if max(abs(x) for q in q1 for x in q)>4 or max(x.denominator for q in q1 for x in q)>8:continue
    dest=folder/f'{prefix}-{len(records)}.slp';dest.write_text(fmt(D1))
    records.append(dict(path=str(dest),cut=int(cut),source=src,found_ops=stats,marker=z[0]))
    if sum(stats.values())<sum(info(D).values()):print('improvement',dest,stats,flush=True)
 Path(f'NEUTRAL-{prefix}.json').write_text(json.dumps(records,indent=2)+'\n');print('saved',len(records),flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],seed=int(sys.argv[3]) if len(sys.argv)>3 else 0)
