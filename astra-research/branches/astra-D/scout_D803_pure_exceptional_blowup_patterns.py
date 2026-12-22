#!/usr/bin/env python3
"""Modular ranks across structured pure orthogonal directions, not general classification."""
from pathlib import Path
src=Path('verify_D799_pure_direction_blowup_rank.py').read_text().split('R=Random')[0]
exec(src)
import numpy as np
from random import Random
r=Random(803)
X=np.array([[z[i] for i,j in FQ] for arb in DU for cnt in arb for z in cnt],dtype=np.int64)
Y=np.array([[z[j] for i,j in FQ] for z in DS],dtype=np.int64)
# array axes b,i,h; generation reuses exact modular derivative factors.
X=X.reshape(3,6,3,-1)
Y=Y.reshape(3,6,-1)
def mr(phi):
    G=[]
    for b,j,h in product(range(3),range(6),range(3)):
        u=sum(phi[a][i]*X[b,i,h]*Y[a,j] for a,i in product(range(3),range(6)))%p
        G.append([int(x) for x in u])
    return nmod_mat(list(map(list,zip(*G))),p).rank()
def v(n):return [r.randint(-3,3) for _ in range(n)]
def aa(v,w):return [[a*b for b in w] for a in v]
def add(x,y):return [[a+b for a,b in zip(u,z)] for u,z in zip(x,y)]
flat=[1]*6;e=[1]*3;cy=[0,0,1,1,1,0]
dist={}
for pat in ['generic','common conj controls','special only','common and special','one nonspecial term control','two nonspecial controls','one edge','rank-one phi','balanced triads','balanced triads plus common','one edge nonspecial','two edge generic']:
 choices=[]
 for rep in range(5):
    q=[v(6) for _ in range(3)]
    if pat=='common conj controls':q=aa(e,v(6))
    if pat=='special only':q=aa(v(3),flat)
    if pat=='common and special':q=add(aa(e,v(6)),aa(v(3),flat))
    if pat=='one nonspecial term control':q=aa(v(3),[1,0,0,0,0,0])
    if pat=='two nonspecial controls':q=add(aa(v(3),[1,0,0,0,0,0]),aa(v(3),[0,1,0,0,0,0]))
    if pat=='one edge':q=aa([1,0,0],v(6))
    if pat=='rank-one phi':q=aa(v(3),v(6))
    if pat=='balanced triads':q=add(aa(v(3),flat),aa(v(3),cy))
    if pat=='balanced triads plus common':q=add(add(aa(v(3),flat),aa(v(3),cy)),aa(e,v(6)))
    if pat=='one edge nonspecial':q=aa([1,0,0],[1,0,0,0,0,0])
    if pat=='two edge generic':q=[v(6),v(6),[0]*6]
    choices.append(dict(phi=q,r=mr(q)))
 print(pat,list(q['r'] for q in choices),flush=True)
 dist[pat]=choices
Path('scout-D803-pure-exceptional-bowup-patterns.json').write_text(json.dumps(dist,indent=2)+'\n')
