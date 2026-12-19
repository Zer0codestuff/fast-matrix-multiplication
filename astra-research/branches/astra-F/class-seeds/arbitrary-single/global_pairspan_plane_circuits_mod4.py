#!/usr/bin/env python3
"""Orbit reduction and exact mod4 tests of systematic plane-circuit candidates."""
from pairframe_orbits import *
def main(k):
    G=json.loads((H/f'global_pairspan_plane_circuits_{k}.json').read_text())
    assert len(G['candidates'])==G['counts'].get('length_48',0)
    W=json.loads((H/'global_pairframe_switch_isotopies.json').read_text())
    Q=[]
    for d,F in W['frames']['AT47']['orientations'].items():
        for P,Q0,R,c,*s in F['maps']:
            if s[47]!=47:continue
            assert not c
            Q.append((d,P,Q0,R,inv(P),inv(Q0),inv(R)))
    @lru_cache(maxsize=200000)
    def single(a,p,m):
        d,P,Q,R,I,J,K=p
        x=mm(mm((P,Q,R)[m],a),(J,K,I)[m])
        return x if d=='direct' else trans(x)
    def conv(t,p):
        x,y,z=(single(a,p,m) for m,a in enumerate(t))
        return (x,y,z) if p[0]=='direct' else (y,x,z)
    D=set()
    for T in G['candidates']:D.add(min(tuple(sorted(conv(t,p) for t in T)) for p in Q))
    print(k,'group',len(Q),'reps',len(D),flush=True)
    A=[];q=time.monotonic()
    P=H/f'global_pairspan_plane_circuits_mod4_{k}.json'
    for i,T in enumerate(sorted(D),1):
        if member(system_cols(jacobian(T,shape)),residual(T,shape,goal)):
            print('MOD4 COMPATIBLE',k,i,flush=True)
            A.append({'candidate_index':i,'terms_mod2':T})
        if i%100==0 or i==len(D):
            print('tested',i,'compatible',len(A),'seconds',round(time.monotonic()-q,1),flush=True)
            P.write_text(json.dumps({'tested':i,'candidates':A},separators=(',',':'))+'\n')
if __name__=='__main__':main(int(sys.argv[1]))
