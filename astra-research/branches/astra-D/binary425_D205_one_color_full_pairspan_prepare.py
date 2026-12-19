from binary425_D109_single_axis_tangent import *
from pathlib import Path
import json
L=Path('binary425-D203-one-color-one-extra-coset-bank.log').read_text().splitlines();i=0;S=[]
while i<len(L):
    p=L[i].split();i+=1
    if not p or not p[0]=='NEW33':continue
    s,k,v,c,r=map(int,p[1:]);assert r==33
    T=[tuple(map(int,q.split()))for q in L[i:i+r]];i+=r
    assert len(T)==33 and calc(T)==target
    S.append({'terms':T,'partial':s,'source':k,'direction':v,'color':c})
print('exact',len(S),flush=True)
Path('binary425-D205-one-color-full-pairspan-bank.json').write_text(json.dumps({'shape':[4,2,5],'pool':S},separators=(',',':'))+'\n')
with Path('binary425-D205-one-color-full-pairspan-bank.txt').open('w')as f:
    print(len(S),file=f)
    for r in S:
        print('4 2 5 33',file=f)
        for a in range(3):
            for t in r['terms']:
                print(*((t[a]>>j)&1 for j in range((8,10,20)[a])),file=f)
