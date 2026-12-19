from binary425_D114_pair_span_exact_hyperplanes import *
from pathlib import Path
import itertools,json
A=Path('binary425-D115-one-extra-coset-results.json')
S=json.loads(A.read_bytes())['pool'];X=physical_slices(2,0,1);out=[]
for k,r in enumerate(S):
    U=sorted(r['productive_cosets'],key=lambda x:-len(x['rows']))
    for l in Path(f'binary425-D119-neighbors-seed{k}.txt').read_text().splitlines():
        p,f,g,z,rk,inmask,outmask,c,cost=l.split();f,g,z,rk,inmask,outmask,c,cost=map(int,(f,g,z,rk,inmask,outmask,c,cost))
        V=U[g]
        T=[tuple(r['inside'][i])for i in bits(inmask)]
        T.extend(tuple(V['rows'][i][:2])for i in bits(outmask))
        assert len(T)==c
        cat=[(x,y,pair(x,y,10))for x,y in T];assert quick_rank(33,[z for x,y,z in cat])==33
        Z=build(cat,X,2,0,1);assert len(Z)==33 and calc(Z)==target
        out.append({'parent_seed':k,'coset':g,'functional':f,'label':z,'catalog_size':c,'outside_count':outmask.bit_count(),'missing_cost':cost,'terms':Z})
assert len(out)==770
def key(r):
 B=canon_basis(pair(u,v,10)for u,v,w in r['terms'])
 return tuple((j,rem({i:x for i,x in B.items()if i!=j},v))for j,v in sorted(B.items()))
P={}
for r in out:P.setdefault(key(r),r)
R=sorted(P.values(),key=lambda z:(-z['catalog_size'],-z['outside_count'],z['parent_seed'],z['coset'],z['functional']))
Path('binary425-D119-exact-pairspan-neighbor-pool.json').write_text(json.dumps({'shape':[4,2,5],'pool':R},separators=(',',':'))+'\n')
B={};I=[]
for r in R:
 if (r['parent_seed'],r['coset']) in B:continue
 b=r['parent_seed'],r['coset'];B[b]=r;I.append(r)
Path('binary425-D119-exact-pairspan-diverse-pool.json').write_text(json.dumps({'shape':[4,2,5],'pool':I},separators=(',',':'))+'\n')
print('verified',len(out),'distinct spans',len(R),'distinct parent/coset',len(I))
print('top 20',[(r['parent_seed'],r['coset'],r['catalog_size'],r['outside_count'],r['missing_cost'])for r in I[:20]])
