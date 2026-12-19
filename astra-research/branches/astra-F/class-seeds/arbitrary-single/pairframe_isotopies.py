#!/usr/bin/env python3
"""Verify affine switch frame isotopies and identify every switch against known seeds."""
from global_pairspan_switches import *
from subprocess import run
from collections import Counter
def trans(a):return sum(((a>>(4*i+j))&1)<<(4*j+i) for i in range(4) for j in range(4))
def frame(G):
    n=G['name'];m=G['mode'];T=read(n)
    return [[t[(m+1)%3] for t in T]+[G['extra'][0]],[t[(m+2)%3] for t in T]+[G['extra'][1]],[t[m] for t in T]+[0]]
def frames(A,B):
    inp='\n'.join(' '.join(map(str,row)) for f in (A,B) for row in f)+'\n'
    p=run([str(H/'pairframe_isotopies.run')],input=inp,capture_output=True,text=True,check=True)
    U=[]
    for l in p.stdout.splitlines():
        if l.startswith('map'):U.append(list(map(int,l.split()[1:])))
        elif l.startswith('result'):r=l
    return U,r
def main():
    G=json.loads((H/'global_pairspan_switches.json').read_text())
    root=frame(G[0]);out={}
    for h in G:
        f=frame(h);maps={}
        for d,F in [('direct',f),('transpose',[[trans(x) for x in f[1]],[trans(x) for x in f[0]],[trans(x) for x in f[2]]])]:
            U,t=frames(root,F);maps[d]={'result':t,'maps':U}
            print(h['name'],d,t,'ref centers',sorted({u[4:].index(47) for u in U}),flush=True)
        out[h['name']]={'orientations':maps,'switch_center_indices_in_AT47_frame':sorted({u[4:].index(47) for a in maps.values() for u in a['maps']})}
    C={h['name']:out[h['name']]['switch_center_indices_in_AT47_frame'] for h in G}
    covered=set.union(*(set(U) for U in C.values()))
    print('covered all switch centers',len(covered),[(n,len(z)) for n,z in C.items()],flush=True)
    (H/'global_pairframe_switch_isotopies.json').write_text(json.dumps({'covered':len(covered),'frames':out},separators=(',',':'))+'\n')
if __name__=='__main__':main()
