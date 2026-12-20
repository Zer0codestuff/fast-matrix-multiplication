#!/usr/bin/env python3
"""Independent directed-decimal and primitive-ray replay of the two-tail tape."""
from lita_drift_independent_v2 import *

if __name__=='__main__':
    A=Path(sys.argv[1]);J=json.loads((A/'lita-fork-tail-face34-tape.json').read_text())
    src=A/J['source'];assert hashlib.sha256(src.read_bytes()).hexdigest()==J['source_sha256']
    T=parse(src);u,B=check_partition(T,J['tape'])
    assert u==15042 and all(B[i,2]==c and B[i,33]==1 for i,c in enumerate((340,295,278)))and len(B)==6
    E=J['e'];S=signs(u,B,E);assert S[0][0]>0 and S[1][1]<0
    e0,e1=map(Q,E);eps=Q(J['eps']);eta=Q(J['eta'])
    U=(point(e0/3-eps)[0],point(e1/3-eps)[1]);P0=recip(powi(34,times(point(3),U)))
    assert e0/3-eps>Q(2,3) and eta>=1-e0/3+eps
    M=times(P0,profile(u,B,U));assert M[0]>1
    def drift(r):
        Z=[point(u)]
        for (h,k),c in B.items():
            Z.append(times(point(c),powi(k,plus(U,point(eta*r[h])))))
        return minus(times(P0,sums(Z)),point(1))
    short=drift((-2,1,1));long=drift((Q(-1,2),Q(-1,2),1))
    assert short[1]<D('-0.000017') and long[1]<D('-0.000078')
    print(json.dumps(dict(records=len(T),singletons=u,partition=[[i,k,c]for (i,k),c in sorted(B.items())],
        root_signs=list(map(serialize,S)),root=E,tilt=serialize(M),short_face=serialize(short),long_tail=serialize(long),
        source_sha256=J['source_sha256']),sort_keys=True))
