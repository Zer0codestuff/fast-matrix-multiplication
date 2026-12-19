"""Independent bit-level replay of all proposed two-shift isomorphisms and rank proofs already available."""
from pathlib import Path
import argparse,json,collections
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();J=[json.load(open(f'FMM-A356-packet19-last-triple-two-shift-profile-{j}.json'))for j in (297,302)];S=[{q['u']*128+q['v']:q for q in x['classes']}for x in J];ids=[(i,j)for i,Q in enumerate(S) for j in Q];O={u:u for u in ids};find=lambda u:u if O[u]==u else find(O[u]);L={};N=0;C={};done=False;targets=set()
 for l in a.source.read_text().splitlines():
    z=l.split()
    if z[0]=='DONE':done=z[1]=='1';continue
    if z[0]=='profiles':assert int(z[1])==int(z[3])==len(ids);continue
    if z[0]!='iso':continue
    a0,b0,a1,b1,*q=map(int,z[1:]);Q=tuple(q[0]>>(8*i)&255 for i in range(8));P=tuple(q[1:]);W=(P,Q)
    if W not in L:
       assert len(basis(P))==7 and len(basis(Q))==8;L[W]=[flat(u,v,8)for u in P for v in Q]
    K=L[W];key=(a1,b1)
    if key not in C:
       E=basis([int(w,16)for w in S[a1][b1]['image_rows']]);assert len(E)==14;C[key]=E
    E=C[key];targets.add(key)
    for w in S[a0][b0]['image_rows']:
        y=0
        for k in inds(int(w,16)):y^=K[k]
        assert red(E,y)==0
    O[find((a0,b0))]=find((a1,b1));N+=1
 assert done
 H=collections.defaultdict(list)
 for i in ids:H[find(i)].append(i)
 closed={}
 for f in [*Path('.').glob('FMM-A359-last-triple-double-shift-?-?????.log'),*Path('.').glob('FMM-A364-last-triple-double-shift-?-?????.log')]:
    zz=f.read_text().splitlines()
    if zz and zz[-1].startswith('DONE 1 1 1 ') and not any(l.startswith('WIN ')for l in zz):
       j,i=map(int,f.stem.split('-')[-2:]);closed[j,i]=str(f)
 C=[]
 for r,v in sorted(H.items()):
    x=S[r[0]][r[1]];F=[dict(case=p,log=closed[p])for p in v if p in closed];C.append(dict(rep=r,orbit=v,zero_span_rank=x['zero_span_rank'],rank1_in_image=x['rank1_in_image'],verified=F))
 print(dict(cases=len(ids),isomorphisms=N,representatives=len(H),matrix_pairs=len(L),closed=sum(bool(x['verified'])for x in C),sizes=dict(collections.Counter((x['zero_span_rank'],bool(x['verified']))for x in C))),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),cases=len(ids),verified_isomorphisms=N,representatives=C,proof='For each isomorphism certificate, both modal maps are invertible and the 14 independent slice matrices map exactly into the other 14-dimensional tensor image. Completion logs require DONE 1 1 1. This only concerns necessary projected directional shift families for the still-open triple.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
