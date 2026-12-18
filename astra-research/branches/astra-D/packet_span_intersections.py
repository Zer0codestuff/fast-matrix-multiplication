"""Cross-packet exact projective intersections of complete factor spans."""
from pathlib import Path
from fractions import Fraction as Q
from verify_tensor import read
from invariant_gauge import val3,norm
from collections import defaultdict
import math,itertools,contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
 from packet_external_lines import span
f=Path('../astra-A/FMM-A36-target-first-scheme.json');_,orig,_,_,h=read(f)
T=[norm(a,w) for w,*a in orig]
p=json.load(open('packet_smith_barrier_result.json'))[0]['report']['same-axis-and-initial-neutral-contacts']['defective_packets']
def oo(f):
 q={i:q for i,q in f.items() if q}
 if not q:return []
 d=math.lcm(*(x.denominator for x in q.values()));r=sorted((i,int(d*x)) for i,x in q.items())
 div=math.gcd(*(v for i,v in r))*(1 if r[0][1]>0 else -1)
 return [(i,x//div) for i,x in r]
def modes(I,J,axis):
    A=[T[i][1][axis] for i in I];B=[T[j][1][axis] for j in J]
    _,ab=span(A);_,bb=span(B);A=[A[j] for j in ab];B=[B[j] for j in bb]
    if not set(i for v in A for i,x in v)&set(i for v in B for i,x in v):return []
    z={};R=[]
    for j,f in enumerate(A+B):
        v=dict(f);c={j:Q(1)}
        for p,(u,r) in z.items():
            w=v.get(p,0)
            if w:
                for i,x in u.items():
                    y=v.get(i,0)-w*x
                    if y:v[i]=y
                    else:v.pop(i,None)
                for i,x in r.items():c[i]=c.get(i,0)-w*x
        if not v:
            a={};b={}
            for i,k in c.items():
                if not k:continue
                t=(A+B)[i];D=a if i<len(A) else b
                for j,q in t:D[j]=D.get(j,0)+k*q
            assert oo(a)==oo(b) and oo(a)
            R.append(dict(line=oo(a),target_coords={I[ab[i]]:str(k) for i,k in c.items() if i<len(A) and k},
                other_coords={J[bb[i-len(A)]]:str(-k) for i,k in c.items() if i>=len(A) and k}))
        else:
            p=min(v);w=Q(v[p])
            z[p]=({i:x/w for i,x in v.items()},{i:x/w for i,x in c.items() if x})
    return R
packets=[a['ids'] for a in p]
allseen=set().union(*map(set,packets))
# Add all nondefective packets; parse by running the exact same initial grouping.
exec('from packet_smith_barrier import parts')
C=json.load(open('smith_contacts_A36_result.json'))[0]
whole=parts(T,len(T),C['rows'],'same-axis-and-initial-neutral-contacts')
rows=[]
I=[65,117,147,306]
for J in whole:
    if set(J)&set(I):continue
    for ax in range(3):
        q=modes(I,J,ax)
        if q:rows.append(dict(other=J,axis=ax,intersection=q,dirty_others=[j for j in J if val3(T[j][0])<0]))
o=dict(sha=h,target=I,cross_packet_lines=rows)
Path('packet_span_intersections_result.json').write_text(json.dumps(o,indent=2)+'\n')
print(o)
