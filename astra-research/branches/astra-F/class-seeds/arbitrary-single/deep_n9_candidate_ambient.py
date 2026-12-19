#!/usr/bin/env python3
"""Verify candidate local 10s in every surviving original ambient placement."""
from deep_removals_types import *
from global_pairspan_plane_rank3 import *
import argparse

def relative(S,Q,u):
    I=list(bits(Q));N=len(I)
    D=[span_basis(S[i][m] for i in I) for m in range(3)]
    d,_,p=one(D,N,return_p=True)
    assert d==tuple(map(tuple,u['relations']))
    M=[tuple(sorted(sum(((r>>j)&1)<<i for i,j in enumerate(p)) for r in v)) for v in D]
    native=u['terms'];dr=[0,0,0];L=[]
    routes=range(3)
    for m in range(3):
        q,= [c for c in routes if M[c]==d[m]][:1]
        routes=[x for x in routes if x!=q];dr[m]=q
        X={}
        for i,j in enumerate(p):
            x=native[i][m];y=S[I[j]][q]
            while x:
                k=x.bit_length()-1
                if k not in X:X[k]=(x,y);break
                z,v=X[k];x^=z;y^=v
            if not x:assert not y
        assert len(X)==u['rank_type'][m]
        L.append(X)
    return dr,L
def apply_routes(t,iso):
    R,L=iso;A=[0]*3
    for m,x in enumerate(t):
        y=0
        while x:
            k=x.bit_length()-1;w,v=L[m][k];x^=w;y^=v
        A[R[m]]=y
    return tuple(A)
def main(args):
    F=H/args.file
    J=json.loads((H/args.survivors).read_text())['not_blocked']
    J=set(J)
    S=list(map(tuple,read('AT47')));U=json.loads((H/'deep_removals_types_AT47_n9.json').read_text());ans=[];ct=Counter()
    for E in json.loads(F.read_text()):
        u=U[E['type']];C=E['candidates'];ct['types_checked_with_binary_candidates']+=bool(C)
        if not C:continue
        for Q in set(u['masks'])&J:
            J0=set(bits(Q));T=[t for j,t in enumerate(S) if j not in J0]
            I=relative(S,Q,u)
            assert set(apply_routes(t,I) for t in u['terms'])=={S[j] for j in J0}
            for c in C:
                X=T+[apply_routes(t,I) for t in c]
                assert len(X)==48 and not {S[j] for j in J0}&set(X)
                res=residual(X,shape,goal)
                ct['ambient_tested']+=1
                if member(system_cols(jacobian(X,shape)),res):
                    ans.append({'type':E['type'],'mask':Q,'terms_mod2':X})
                    print('MOD4 COMPATIBLE',E['type'],Q,flush=True)
    (H/(F.stem+'_ambient_check_mod4.json')).write_text(json.dumps({'counts':ct,'candidates':ans},separators=(',',':'))+'\n')
    print(dict(ct),'mod4',len(ans),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file');p.add_argument('survivors')
    main(p.parse_args())
