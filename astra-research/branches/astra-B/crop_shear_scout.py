"""Scout rank-reducing coordinate shears; modular observation only until exact replay."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import os,json,subprocess,sys
from e12_circuit import circuit
P=2147483647

def fm(q):
    q=F(q);return q.numerator*pow(q.denominator,-1,P)%P

def axis_labels(d):
    order=[(a,i if i<5 else 5 if i==d-1 else i+1) for a,i in product(range(2),range(d))]
    return [x for x in order if x not in {(1,2),(0,2),(1,3),(0,3),(1,0)}]

def main(d):
    shape,T,O,W,sy,fr=circuit(d,variant='e20')
    labels=axis_labels(d);assert len(labels)==shape[0]
    reps=[i for i,(a,b) in enumerate(labels) if b<=7]
    ration=(F(0),F(1),F(-1),F(2),F(-2),F(1,2),F(-1,2))
    candidates=[]
    for i,j in product(reps,repeat=2):
        if i==j:continue
        for u,v in product(ration,repeat=2):
            if (not u and not v and j!=next(x for x in reps if x!=i)):continue
            if (u and v and abs(u*v) not in (1,F(1,2),F(2))):continue
            candidates.append((i,j,u.numerator,u.denominator,v.numerator,v.denominator))
    h=[f'{*shape,len(W)}'.translate(str.maketrans('','','(),')).replace('  ',' ')]
    for t,o in zip(T,O):
        g=t.code[1+t.n:];h.append(f'{t.n} {len(g)}');h.extend(f'{op} {a} {b if op=="A" else fm(b)}' for op,a,b in g)
        h.append(' '.join(map(str,o)))
    h.append(' '.join(str(fm(w)) for w in W))
    h.append(str(len(candidates)));h.extend(' '.join(map(str,v)) for v in candidates)
    s=subprocess.run(['./crop_shear_scout.run'],input='\n'.join(h)+'\n',text=True,stdout=subprocess.PIPE,check=True)
    records=[]
    for row in s.stdout.splitlines():
        p,i,j,a,b,c,e,death,merge=map(int,row.split());assert death+merge==-p
        records.append(dict(deleted=-p,products=len(W)+p,i=i,j=j,anchor=labels[i],second=labels[j],u=str(F(a,b)),v=str(F(c,e)),
             death=death,merge=merge))
    D=dict(d=d,shape=shape,source_rank=len(W),prime=P,probe_count=3,candidates=len(candidates),records=records[:100])
    Path(f'CROP-SHEAR-SCOUT-d{d}.json').write_text(json.dumps(D,indent=2)+'\n')
    print(d,len(candidates),records[:5],flush=True)

if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 19)
