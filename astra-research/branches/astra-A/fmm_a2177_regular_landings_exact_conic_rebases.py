#!/usr/bin/env python3
'''Search all conic contact representatives of three-slot nonflip pole landings.'''
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as Q
import argparse,json,time,random
from flint import fmpq_mat as M
from fmm_a2166_alt23_two_L_atoms_exact_contact_bases import selector,lin
from fmm_a2150_rational_actual_compact_cores import elim
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic
from fmm_a1245_portal_jet_rank_cleanup import shorten
from fmm_a1373_bridge_local_flip_beam import contacts,factor_key


def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic();rng=random.Random(2177)
 D=json.load(open('FMM-A2167-width18-pole-landings-Jacobians-result.json'));O=[];best=18;Seen=set()
 for n,Z in enumerate(D):
    p=Z['seed'];K=json.load(open(p));T=[[[Q(v)for v in x]for x in t]for t in zip(*(K[k]for k in 'uvw'))];R=exact_tensor(T);I=Z['variables'];L=[]
    for w in Z['nonflip_short']:
        G=tuple(sorted({i for (i,h,j),v in zip(I,w)if v}));
        if len(G)!=3 or G in L:continue
        L.append(G)
    W=[]
    for G in L:
        H=[len(elim([vec_dic(T[i][h])for i in G])[0])for h in range(3)];assert sorted(H)==[2,2,3];h=H.index(3);order=[h,(h+1)%3,(h+2)%3];P=[[t[k]for k in order]for t in T];C,A=selector(P,G);S=exact_tensor([P[i]for i in G]);O0=[]
        for U in combinations(C,3):
            X=M([[str(x)for x in u[0]]for u in U]).transpose()
            if not X.det():continue
            M0=X.inv();F=[[lin(A,[Q(str(M0[j,i]))for i in range(3)]),U[j][1],U[j][2]]for j in range(3)];assert exact_tensor(F)==S
            V=[[v[order.index(i)]for i in range(3)]for v in F];T0=[t for i,t in enumerate(T)if i not in G]+V;P0=[list(map(vec_dic,t))for t in T0];sc=contacts(P0)[0];O0.append((sc,V,P0))
        rng.shuffle(O0);O0.sort(key=lambda t:-t[0]);W.append(O0)
        z=dict(source=p,slots=G,orient=order[0],conic_lines=len(C),bases=len(O0),sampled=0);O.append(z);print(z,flush=True)
        for score,U,S in O0[:36]:
            if time.monotonic()-u>=Q0.seconds:break
            J=factor_key(S)
            if J in Seen:continue
            Seen.add(J);V=shorten(S);z['sampled']+=1
            if len(V)>17:continue
            name=f'FMM-A2177-{Q0.tag}-landing{n}-r{len(V)}-exact-{len(Seen)}.json';F=[[[f[h].get(j,0)for j in range(K['n'][h])]for h in range(3)]for f in V];assert exact_tensor(F)==R
            if len(V)<best or len(V)==17 and len([q for q in O if q.get('kept')])<8:
                z.setdefault('kept',[]).append(name);Path(name).write_text(json.dumps(dict(n=K['n'],m=len(V),**{h:[[str(v)for v in F[j][i]]for j in range(len(V))]for i,h in enumerate('uvw')}),separators=(',',':'))+'\n')
            if len(V)<best:best=len(V);print('improved',best,name,flush=True)
    if n==1 and len(W)==2 and not set(L[0])&set(L[1]):
        for (_,V,_),(_,W0,_) in product(W[0][:8],W[1][:8]):
            if time.monotonic()-u>=Q0.seconds:break
            A=[t for i,t in enumerate(T)if i not in set(L[0]+L[1])]+V+W0;P0=[list(map(vec_dic,t))for t in A];V=shorten(P0)
            if len(V)<best:
                F=[[[f[h].get(j,0)for j in range(K['n'][h])]for h in range(3)]for f in V];assert exact_tensor(F)==R;best=len(V);name=f'FMM-A2177-{Q0.tag}-landing-combined-r{best}-exact.json';
                Path(name).write_text(json.dumps(dict(n=K['n'],m=len(V),**{h:[[str(v)for v in F[j][i]]for j in range(len(V))]for i,h in enumerate('uvw')}),separators=(',',':'))+'\n');print('combined improved',best,name,flush=True)
 print('best',best,flush=True)
 Path(f'FMM-A2177-{Q0.tag}-regular-landings-exact-conic-result.json').write_text(json.dumps(dict(best=best,runs=O),indent=2)+'\n')
if __name__=='__main__':main()
