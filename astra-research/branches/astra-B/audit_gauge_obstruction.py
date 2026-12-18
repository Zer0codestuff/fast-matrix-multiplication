"""Standard-library audit of the four obstructing potential cycles."""
from pathlib import Path
from fractions import Fraction as F
import json,sys
from slp_tools import parse,prune

def arcs(path):
 S=prune(parse(path,16,48));P=[(i,0) for i in range(16)];H=[];n=16
 def ep(c):
    p,q=abs(c).numerator,abs(c).denominator;assert p&(p-1)==q&(q-1)==0;return p.bit_length()-q.bit_length()
 for op,a,b in S['nodes'][16:]:
    if op=='sca':j,e=P[a];P.append((j,e+ep(b)));continue
    for j,c in (a,b):
        i,e=P[j];H.append((i,n,-e-ep(c),i))
    P.append((n,0));n+=1
 H.extend((n,i,0,-1) for i in range(16));return n,set(H)
if __name__=='__main__':
 D=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'gauge-obstruction.json').read_text());count=0
 for k,X in D.items():
    n,valid=arcs(f'sources/201_{k}.slp' if k!='Pt' else '201-Pt.slp');assert n==X['nodes'];seen=set()
    for C in X['disjoint_certs']:
        start=[];end=[];S=set();imbalance=0
        for row,direction in C['cycle']:
            i,j,e,s=row;assert tuple(row) in valid and direction in (-1,1)
            if s>=0:S.add(s)
            x,y=(i,j) if direction>0 else (j,i);start.append(x);end.append(y);imbalance+=direction*e
        assert end==start[1:]+start[:1] and set(C['sources'])==S and S and not seen&S and imbalance
        seen.update(S);count+=1
    print(k,len(X['disjoint_certs']),'source-disjoint potential cycles verified')
 assert count==4
 print('At least 4 scales for this fixed signed degree-two addition topology. No claim for changed topology or tensor.')
