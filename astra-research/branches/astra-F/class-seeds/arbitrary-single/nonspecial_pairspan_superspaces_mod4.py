#!/usr/bin/env python3
"""Full Jacobian tests on all nonspecial pair-span single-coset bases."""
from split_incident_flip import *
from pairframe_isotopies import frames,trans
from pairspan_quotient_mod4 import Fast
from pathlib import Path
import time
if __name__=='__main__':
    A=[];U=json.loads((H/'nonspecial_pairspan_superspaces.json').read_text());t0=time.monotonic()
    P=H/'nonspecial_pairspan_superspaces_mod4.json'
    if P.exists():A=json.loads(P.read_text())
    for W in U:
        n,m=W['name'],W['mode']
        if any(z['name']==n and z['mode']==m for z in A):continue
        other=next((z for z in A if z['name']==n and not z['candidates']),None)
        if other:
            S=read(n)
            def frame0(m):return [[t[(m+1+i)%3] for t in S]+[0] for i in range(3)]
            M,N=frame0(other['mode']),frame0(m)
            g,txt=frames(M,N)
            if not g:g,txt=frames(M,[[trans(x) for x in N[1]],[trans(x) for x in N[0]],[trans(x) for x in N[2]]])
            if g:
                assert len(W['candidates'])==other['tested']
                A.append({'name':n,'mode':m,'tested':len(W['candidates']),'candidates':[],'transferred_from':other['mode'],'frame_map':g[0]})
                P.write_text(json.dumps(A,separators=(',',':'))+'\n')
                print(n,m,'transferred',len(W['candidates']),'from',other['mode'],'compatible 0',flush=True)
                continue
        X=[];S=read(n);D0=Fast([tuple(x[j] for j in ((m+1)%3,(m+2)%3,m)) for x in S])
        for i,T in enumerate(W['candidates']):
            assert len(T)==48
            if D0.test(T):
                print('MOD4 COMPATIBLE',n,m,i,flush=True)
                X.append({'candidate_index':i,'terms_mod2':T})
        A.append({'name':n,'mode':m,'tested':len(W['candidates']),'candidates':X})
        P.write_text(json.dumps(A,separators=(',',':'))+'\n')
        print(n,m,'tested',len(W['candidates']),'compatible',len(X),'seconds',round(time.monotonic()-t0,1),flush=True)
