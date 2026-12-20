#!/usr/bin/env python3
"""Build exact even ordinary square kernels in a rank-two integer order."""
from argparse import ArgumentParser
from pathlib import Path
from cyclic_quadratic_unit_lita import E,weights,make,even,verify

def pair(x):
    return tuple(int(q) for q in x) if isinstance(x,E) else (int(x),0)
def export(n,T,f):
    with f.open('x')as S:
        print(n,len(T),E.trace,file=S)
        for w,V in T:
            R=list(pair(w))
            for F in V:R+=[len(F)]+[v for i,x in sorted(F.items())for v in (i,*pair(x))]
            print(*R,file=S)
def main():
    a=ArgumentParser();a.add_argument('n',nargs='+',type=int);a.add_argument('--verify',action='store_true'); a.add_argument('--export',type=Path);o=a.parse_args()
    for n in o.n:
        w=weights(n//2+1,'quad')
        T,X=make(n+1,w)
        U,_=even(n+1,w,T)
        print(n,len(U),'trace',E.trace,'exact',verify(n,U) if o.verify else None,flush=True)
        if o.export:
            export(n,U,o.export/f'square-{n}-m{len(U)}-trace{E.trace}.qoi')
if __name__=='__main__':main()
