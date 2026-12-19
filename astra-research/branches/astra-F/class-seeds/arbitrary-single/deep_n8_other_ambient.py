#!/usr/bin/env python3
"""Exhaust ambient placements of newly found local nine-product patterns."""
from deep_n9_candidate_ambient import *
A=json.loads((H/'deep_n8_other_types_all.json').read_text())
D={};ct=Counter();out={};allcases=[];Binary=[]
for x in A.values():
    if x['status']!='binary candidates':continue
    for n,(i,cnt) in x['appearances'].items():
        if n not in D:D[n]=list(map(tuple,read(n))),json.loads((H/f'deep_removals_types_{n}_n8.json').read_text())
        S,C=D[n];U=C[i];assert len(U['masks'])==cnt
        for mask in U['masks']:
            J=list(bits(mask));R=relative(S,mask,U);fixed=[v for j,v in enumerate(S) if j not in J]
            assert {apply_routes(z,R) for z in U['terms']}=={S[j] for j in J}
            find=[]
            for l,V in enumerate(x['candidates']):
                T=sorted(fixed+[apply_routes(t,R) for t in V])
                assert len(T)==48 and not {S[j] for j in J}&set(T)
                rr=residual(T,shape,goal)
                m=member(system_cols(jacobian(T,shape)),rr)
                find.append(m);ct[n,'tested']+=1
                Binary.append({'name':n,'type':i,'mask':mask,'candidate':l,'terms_mod2':T,'mod4':m})
                if m:
                    out.setdefault(n,[]).append({'type':i,'mask':mask,'candidate':l,'terms_mod2':T})
                    ct[n,'mod4']+=1
            allcases.append({'name':n,'type':i,'mask':mask,'tested':len(find),'compatible':sum(find)})
            print(n,i,mask,'candidates',len(find),'compatible',sum(find),flush=True)
P=H/'deep_n8_other_types_ambient_mod4.json'
P.write_text(json.dumps({'counts':[(a,b,k) for (a,b),k in sorted(ct.items())],'tested_cases':allcases,'candidates':out},separators=(',',':'))+'\n')
(H/'deep_n8_other_types_ambient_binary.json').write_text(json.dumps({'candidates':Binary},separators=(',',':'))+chr(10))
