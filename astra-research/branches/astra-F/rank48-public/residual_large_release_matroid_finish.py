#!/usr/bin/env python3
"""Complete saturated seven/eight-release matroid screens and count exclusions."""
from pathlib import Path
from collections import Counter
import json
from residual_local_pencil_exact_slack1 import pencil,test
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
def main():
    origin={(v['size'],v['orbit']):v for v in json.loads((D/'residual_large_release_outer_origin_dictionary_201.json').read_text())}
    result=[]
    closed_by_s={}
    for s in (7,8):
        O=json.loads((D/(N+f'_release{s}_binary_orbits.json')).read_text())
        H={}
        for row in (D/f'residual_outer_matroid_contractions_fast_201_{s}.in').read_text().splitlines():
            tag,j,cap,*R=map(int,row.split());assert cap==s*2 and j==s
            H[tag]=[tuple(R[j:j+3]) for j in range(3,len(R),3)]
        C=Counter();K=[]
        for row in (D/f'residual_outer_matroid_contractions_fast_201_{s}.log').read_text().splitlines():
            q=row.split()
            if q[0]!='left':continue
            k=int(q[1]);DS=[tuple(map(int,x.split(','))) for x in q[2:5]];D0=[x[0] for x in DS];mask=[x[1] for x in DS];ct=int(q[-1])
            assert origin[s,k]['outer_rank_equals_size']
            e=(mask[0]|mask[1]|mask[2]).bit_count();need=2*s-sum(D0)-e
            if min(D0)==0:
                assert need<=s
                C['zero_block_pure_rank']+=ct;continue
            assert s==8 and ct==1 and need==4 and len(set(mask))==1
            X=[t for j,t in enumerate(H[k]) if not(mask[0]>>j&1)]
            Y=[t for j,t in enumerate(H[k]) if mask[0]>>j&1]
            assert len(X)==len(Y)==4
            for m in range(3):
                U={q[m] for q in X};V={q[m] for q in Y}
                assert len(U)==D0[m] and not(U&V)
            # Then the block U⊗V⊗W is killed by projection to the outside label spans;
            # that separate exterior tensor has rank four.
            W=[sorted({q[m] for q in Y}) for m in range(3)]
            P0=[tuple(1<<W[m].index(q[m]) for m in range(3)) for q in Y]
            m=max(range(3),key=lambda j:len(W[j]));a,b=(m+1)%3,(m+2)%3
            if len(W[m])>=4:code='flattening'
            else:
                assert len(W[m]) in (2,3)
                A,u,v=pencil(*zip(*[(q[a],q[b],q[m]) for q in P0]));code,V=test(A,u,v,3);assert V is None
            C['nonzero_block_coordinate_projection']+=ct
            K.append({'orbit':k,'dim':D0,'old_out_mask':mask[0],'outside_edges':P0,'certificate':code})
        inds=sorted(H)
        closed_by_s[s]={tuple(t) for i in inds for t in O[i]['members']}
        print('size',s,'all exceptional policies closed',sum(C.values()),dict(C),'closed saturated cores',len(closed_by_s[s]),'orbits',len(inds),flush=True)
        result.append({'size':s,'closed_count':len(closed_by_s[s]),'closed_orbits':inds,'inequality_cases':dict(C),'outside_cases':K})
    F=json.loads((D/(N+'_frozen_anchor_peeling_upto6.json')).read_text());ids=F['frozen_ids']
    R5=json.loads((D/(N+'_release5_binary_orbits.json')).read_text())
    R6=json.loads((D/(N+'_release6_binary_orbits.json')).read_text())
    S5={tuple(x) for v in R5 if sum(v['quotient_dims'])==10 for x in v['members']}
    S6={tuple(x) for v in R6 if sum(v['quotient_dims'])==12 for x in v['members']}
    for s,record in zip((7,8),result):
        rows=(D/f'residual_frozen_anchor_fast_peeling_201_{s}.log').read_text().splitlines()
        total=int(rows[0].split()[1]);C=Counter();n=0
        for line in rows[1:]:
            p,t,z=map(int,line.split());n+=z
            U=tuple(ids[i] for i in range(32) if p>>i&1)
            OK={4:True,5:U in S5,6:U in S6,7:U in closed_by_s[7],8:U in closed_by_s[8]}[t]
            C[t,OK]+=z
        C[0,True]=total-n
        closed=sum(n for (k,v),n in C.items() if v)
        print('all choices size',s,'excluded',closed,'remaining',total-closed,'details',sorted(C.items()),flush=True)
        record.update({'full_set_count':total,'total_excluded':closed,'total_remaining':total-closed,'all_cores':list(C.items())})
    (D/'residual_large_release_matroid_finish_201.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':main()
