"""Screen one admissible full-span contact across D13 packets for new local slack."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,itertools,contextlib,io,time
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_external_lines import span
 from packet_smith_barrier import parts,smith_part
# Read function definitions without running the long recursive analysis.
src=Path('packet_iterated_span_closure.py').read_text()
exec(src[src.index('P=65521'):src.index('G,trace=run()')])
f=Path('FMM-D13-313-35-dirty-scheme.json');dims,T,_,_,h=read(f)
T=[norm(a,w) for w,*a in T]
n,m,p=dims;N=[n*m,m*p,p*n]
C=json.load(open('smith_contacts_D13_result.json'))[0]
whole=parts(T,len(T),C['rows'],'same-axis-and-initial-neutral-contacts')
cache=[init(I) for I in whole]
cnt=Counter();wide=[];contacts=[]
for i,j in combinations(range(len(whole)),2):
    if len(whole[i])<=1 and len(whole[j])<=1:continue
    D=whole[i]+whole[j]
    v=[val3(T[k][0]) for k in D if val3(T[k][0])<0]
    if not v:continue
    k=contact(cache[i],cache[j])
    if k is None:continue
    cnt['contacts_with_poles']+=1
    R=[smith_part(T,D,N,k0) for k0 in range(3)]
    before=[len(v),-sum(v)];lb=[max(a+b for a,b in R),max(2*a+b for a,b in R)]
    contacts.append(dict(first=whole[i],second=whole[j],mode=k,actual=before,lower=lb))

    if lb!=before:
        rr=dict(first=whole[i],second=whole[j],mode=k,actual=before,lower=lb,modal=R)
        wide.append(rr);print(rr,flush=True)
(DOUT:=Path('packet_D13_first_joint_result.json')).write_text(json.dumps(dict(source=h,stats=cnt,candidate_open=wide,contacts=contacts),indent=2)+'\n')
print('TOTAL',cnt, 'slack',len(wide),flush=True)
