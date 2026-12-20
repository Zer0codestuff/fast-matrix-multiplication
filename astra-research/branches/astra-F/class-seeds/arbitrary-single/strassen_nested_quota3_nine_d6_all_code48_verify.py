#!/usr/bin/env python3
import json,collections
L=json.load(open('strassen_nested_quota3_nine_d6_global_progress.json'))
Y=set(L['line_checked_negative']);C0=set(L['center_checked_negative']);K={tuple(t) for t in L['direct_exact']}
P={i:j for i,j,w in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))};assert all(P[P[i]]==i for i in P)
D=json.load(open('strassen_nested_quota3_nine_full_codes.json'))['orbits'];V=collections.Counter(D[48]['quotient']);V0={k for k,v in V.items() if v==2};assert len(V0)==4 and {1,2,3}<=V0 and 1^2^3==0
C={i:w for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt')) if c==48 and u}
H=collections.defaultdict(list)
for i in C:
 j=P[i];assert C[j]==C[i]
 s='line' if i in Y or j in Y else 'center' if i in C0 or j in C0 else 'literal' if (i,48) in K or (j,48) in K else 'open';H[s].append(i)
assert len(C)==5679 and sum(C.values())==1153575 and not H.get('open')
print('all code48 cells',len(C),'weighted',sum(C.values()),{k:(len(v),sum(C[i] for i in v)) for k,v in H.items()})
