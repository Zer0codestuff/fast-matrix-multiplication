#!/usr/bin/env python3
"""Check exact quadratic arcs through solved collapsed centres of the alternate 13 tape."""
import json
from pathlib import Path
from scout_C1246_alternative_smirnov13_tangent_access_exact import load
from scout_C1242_smirnov_12_local_moving_short_tangent import evalnew
from scout_C1241_smirnov_12_local_tangent_access_exact import K,t,val,lim,fr,quo,prim,outer,tran
def vstr(s):
    S=eval(s,{'__builtins__':{}},{'t':t})
    return K(S)

if __name__=='__main__':
    Q=json.loads(Path('C-FMM-1246-ALTERNATE-SMIRNOV13-TANGENT-AND-CURVATURE.json').read_text())
    W=((0,0,0,0),(0,0),(0,0),1);T=load();out=[]
    for o in Q:
        m=o['mirror'];A=[];C=[]
        for q in T:
            a,_=prim(evalnew(q[1],1,W));y,_=prim(evalnew(q[2 if not m else 0],2 if not m else 0,W))
            A.append(a if not m else tran(a));C.append(y)
        E=[outer(a,c) for a,c in zip(A,C)]
        for u in o['curvature']:
            if not u.get('solved') or u['newZ']!=999999 or u['newU']!=999999:continue
            i=u['term']-1;L0=[v for j,v in enumerate(E) if j!=i];F=fr(L0)
            X=[a.copy() for a in A];Y=[c.copy() for c in C]
            for z in u['deformation']:
                if len(z)!=4:continue
                j,k,h,c=z
                if k<4:X[j-1][k]+=vstr(c)*t**h
                else:Y[j-1][k-4]+=vstr(c)*t**h
            L=[outer(a,c) for j,(a,c) in enumerate(zip(X,Y)) if j!=i];P=fr(L)
            assert len(fr([list(map(lim,x)) for x in P[0]+F[0]])[1])==12
            a1,a2,c,dc=[list(map(vstr,u[q])) for q in ('tangent_A1','tangent_A2','tangent_C2','tangent_C2prime')]
            z,n=prim(quo(F,E[i]));assert n<999999
            ZZ=quo(P,outer(a1,c))
            YY=quo(P,[x+y for x,y in zip(outer(a2,c),outer(a1,dc))])
            RR=quo(P,outer(a2,dc))
            rr,h=prim(RR);sr=(len(fr([list(map(lim,z)),list(map(lim,rr))])[1]) if h<999999 else 0)
            out.append(dict(term=i+1,mirror=m,zero_center=not any(ZZ),zero_speed=not any(YY),arc_second=h,rank_with_missing=sr,
              A1=[str(x) for x in a1],A2=[str(x) for x in a2],C=[str(x) for x in c],deltaC=[str(x) for x in dc]))
            print(i+1,m,'arcs',h,sr,not any(ZZ),not any(YY),flush=True)
    Path('C-FMM-1247-ALTERNATE-SMIRNOV-COLLAPSED-QUADRATIC-ARCS.json').write_text(json.dumps(out,indent=2)+'\n')
