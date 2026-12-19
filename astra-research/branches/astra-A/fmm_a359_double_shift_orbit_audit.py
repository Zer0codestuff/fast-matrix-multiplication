"""Independent exact equivalence audit of the highest-zero-span two-shift classes."""
from pathlib import Path
import argparse,json,collections,numpy as np
from flint import nmod_mat
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();J=[json.load(open(f'FMM-A356-packet19-last-triple-two-shift-profile-{j}.json'))for j in (297,302)];S=[{q['u']*128+q['v']:q for q in x['classes']if q['zero_span_rank']>=5}for x in J];ids=[(i,j)for i,Q in enumerate(S) for j in Q];O={u:u for u in ids};find=lambda u:u if O[u]==u else find(O[u]);R0=[]
 for l in a.source.read_text().splitlines():
    z=l.split()
    if z[0]!='iso':continue
    a0,b0,a1,b1,*q=map(int,z[1:]);Q=np.array([[q[0]>>(i*8+j)&1 for i in range(8)]for j in range(8)],dtype=np.int64);R=np.array([[t>>j&1 for t in q[1:]]for j in range(7)],dtype=np.int64);assert nmod_mat(R.tolist(),2).rank()==7 and nmod_mat(Q.tolist(),2).rank()==8
    S0=[int(w,16)for w in S[a0][b0]['image_rows']];S1=[int(w,16)for w in S[a1][b1]['image_rows']];A=basis(S1);assert len(A)==14
    for w in S0:
        C=(R@np.array([[w>>(i*8+j)&1 for j in range(8)]for i in range(7)],dtype=np.int64)@Q.T)&1;b=sum(int(c)<<(i*8+j)for i,v in enumerate(C)for j,c in enumerate(v));assert red(A,b)==0
    O[find((a0,b0))]=find((a1,b1));R0.append(dict(a=[a0,b0],b=[a1,b1],P=R.tolist(),Q=Q.tolist()))
 H=collections.defaultdict(list)
 for i in ids:H[find(i)].append(i)
 Y=[dict(rep=r,orbit=v,profile={k:x for k,x in S[r[0]][r[1]].items()if k in ('u','v','zero_span_rank','rank1_in_image')})for r,v in sorted(H.items())];print(dict(cases=len(ids),exact_maps=len(R0),classes=len(Y),orbits=[(v['rep'],len(v['orbit']))for v in Y]),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),cases=len(ids),maps=R0,orbits=Y,scope='Only the two-shift family with dim S0>=5. Each map is independently checked on the actual slice spaces.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
