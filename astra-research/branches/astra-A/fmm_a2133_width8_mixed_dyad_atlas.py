#!/usr/bin/env python3
'''Mix actual far projections from width-eight parents in exact opposite banks.'''
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import argparse,json,random,time
from fmm_a2035_KW_mixed_bank_152 import load,block_opt,pack
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a2126_width8_schema_helper import projected_archive


def ingest(N):
 J=json.load(open('FMM-A2128-scan1-width8-packet-escape-result.json'))['rows'];A=load();H=[]
 for p in sorted(Path('.').glob('FMM-A2129-GL-width8-lift-result-*-TERNARY-EXACT-0.json')):
    Z=json.load(p.open());A.append((p.name,[list(map(pack,x))for x in zip(*(Z[k]for k in 'uvw'))]))
 for h in range(3):
    W=sorted(J,key=lambda z:(z['width'], -z['dims'][h],-z['cross'],-z['bridge']))[:N]
    for z in W:
        if any(p==z['file']for p,s in H):continue
        C,T,_,_,E=projected_archive(Path(z['file']));T=[[a,b,sum((w>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))]for a,b,w in T if all((a,b,w))]
        H.append((z['file'],T))
 W=sorted(J,key=lambda z:(-max(z['dims']),-z['cross'],-z['bridge'],z['width']))[:N]
 for z in W:
    if any(p==z['file']for p,s in H):continue
    C,T,_,_,E=projected_archive(Path(z['file']));T=[[a,b,sum((w>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))]for a,b,w in T if all((a,b,w))]
    H.append((z['file'],T))
 return A,H

def solve_atlas(A,h,threshold=60000,seconds=0):
 a,b=(h+1)%3,(h+2)%3;B={};m=len(A)
 for i,(p,G) in enumerate(A):
    for v in G:
        u=(v[a],v[b]);T,V=B.setdefault(u,(v.copy(),[0]*m));V[i]^=v[h]
 T=[t.copy()for t,V in B.values()];I0=[V for t,V in B.values()];D=[dyad(t[a],t[b])for t in T];L=nullspace(D);C=components(L,T)
 for i,t in enumerate(T):t[h]=I0[i][0]
 stats=[];uncovered=[]
 for I,K in C:
    j=min(range(m),key=lambda j:sum(bool(I0[i][j])for i in I));
    for i in I:T[i][h]=I0[i][j]
    r0=sum(bool(T[i][h])for i in I);P=solve(I,K,T,h,limit=threshold)
    if P is None and seconds>0:
        P=block_opt(I,K,T,h,'sat',seconds)
    if P is None:uncovered.append((len(I),len(K)))
    stats.append([len(I),len(K),j,r0,sum(bool(T[i][h])for i in I),P])
 G=[t for t in T if all(t)];assert tensor(G,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
 return G,stats,len(B),len(L),uncovered

def save(G,path):
 with Path(path).open('x')as file:
    file.write('6 6 6 '+str(len(G))+'\n')
    for t in G:file.write(' '.join(map(str,t))+'\n')

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');p.add_argument('--sat',type=int,default=3);Q=p.parse_args();A,H=ingest(12);t0=time.monotonic();rng=random.Random(2133);R=[];best=999
 D=[('complete',A+H),('all-integral',A),('far-only',[A[4]]+H[12:]),('near-only',[A[4]]+H[:12])]
 for i in range(len(H)):
    D.append(('pair-KW',[A[4],H[i]]));D.append(('pair-mixed',[A[2],H[i]]));D.append(('mini',[A[4],H[i],H[(i+7)%len(H)],H[(i+13)%len(H)]]))
 for typ,J in D:
    if time.monotonic()-t0>Q.seconds:break
    for h in range(3):
      G,S,c,k,O=solve_atlas(J,h,threshold=12000,seconds=Q.sat if typ in ('complete','far-only') else 0)
      Z=dict(type=typ,atlas=[p for p,t in J],axis=h,cols=c,kernel=k,best=len(G),stats=S,unresolved=O);R.append(Z)
      if len(G)<best:
          best=len(G);print('improved',best,typ,h,c,k,'unresolved',O,flush=True);save(G,f'FMM-A2133-{Q.tag}-r{best}-verified-F2.txt')
      elif typ in ('complete','far-only','near-only'):
          print(typ,h,'width',len(G),'columns',c,'kernel',k,'unresolved',O,flush=True)
    if best<153:break
 print('mixed flag atlas',len(R),'best',best,flush=True);Path(f'FMM-A2133-{Q.tag}-mixed-atlas-result.json').write_text(json.dumps(dict(best=best,runs=R),separators=(',',':'))+'\n')
if __name__=='__main__':main()
