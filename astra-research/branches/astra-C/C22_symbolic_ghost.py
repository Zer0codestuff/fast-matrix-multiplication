"""Certify the uniform C-completion ghost direction and its two extra deletions."""
from itertools import product
import json,sys
from functools import lru_cache as memo
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,C
from C22_six_cut_parametric import labels

@memo(None)
def psi(T):
    return sum((co(0,2,T,u,v) for u,v in product([(1,0),(1,2),(1,3)],[(0,0),(0,2),(0,3)])),zero)

P=('edge',(1,4),5)

@memo(None)
def C_adjusted(J,T,u,v):
    z=J.linear(T,u,v)
    t=psi(T)
    if t:z-=t/psi(P)*J.linear(P,u,v)
    return z

def run():
    q=json.loads((C/'C-FMM-26-symbolic-six-k3.json').read_text());d=14;L,R=basis_pivots(d,3);Z=E_labels(d);J=Joint([E_symbolic(Z[i],d) for i in R],2)
    missing=0;bad=[];xs=[]
    for tag,a,wt in q['deaths']:
        t=decode((tag[0],tuple(tag[1]),tuple(tag[2])))
        if a==2:
            missing+=1
            if psi(t):bad.append((tag,str(psi(t))))
    assert not bad,bad
    for k in (5,9):
        T=('edge',(1,4),k);assert psi(T)
        V=list(coords(T,2));assert any(J.linear(T,u,v) for u,v in V)
        assert all(not C_adjusted(J,T,u,v) for u,v in V);xs.append((k,str(psi(T))))
    assert all(not psi(('boundary',(r,),k)) for r in (0,2,3) for k in (14,16,15,23,0))
    print(dict(c_dead_orbits=missing,new_zeros=xs,ghost='rows (1,0),(1,2),(1,3); cols (0,0),(0,2),(0,3)'),flush=True)
    (C/'C-FMM-26-symbolic-ghost.json').write_text(json.dumps(dict(c_dead_orbits=missing,new_zeros=xs,ghost='rows (1,0),(1,2),(1,3); cols (0,0),(0,2),(0,3)'),indent=2)+'\n')

if __name__=='__main__':run()
