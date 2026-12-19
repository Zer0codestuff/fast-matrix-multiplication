"""Physical masked-slot chart and exact pricings for F81 pilot."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import json,sys
from F33_p7_pencil_atlas import C
from E48_outer_flag_gauges import read as outer_read
from F68_block_channel_transfer_scout import check_q
from five_cut_transport import ROOT
p=Path(__file__).parent

def run():
 Z=json.load(open(p/'F81-SHORT-A-LONG-C-OUTER-PORTFOLIO-cap96.json'))['results'][0]['actual_direct'];Q=Z['source'];q=tuple(Q['shape']);assert Q['perm']==[0,1,2]
 DB={z['file']:z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 raw=[tuple(C(X.tolist()) for X in V)for V in outer_read(q,DB[Q['file']])];assert check_q(q,raw);G=defaultdict(list)
 for i,T in enumerate(raw):
   s=next(x for x in T[0].entries() if x);G[tuple((T[0]/s).entries())].append(i)
 groups=list(G.values());assert all(1<=len(g)<=2 for g in groups)
 d=Z['d'];k,w=Z['thickness'];W0=(2*d-k,2*d-w,d);W=[[b+z*(M>>j&1)for j in range(q[a])]for a,(b,z,M)in enumerate(zip(W0,(k,w,1),Z['masks'],strict=True))];assert list(map(sum,W))==Z['oriented'];P0=p.parent/'astra-D'/'audit_E_F12_homogeneous_cap96.txt';P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,P0.read_text().split()),strict=True))
 def get(S):return P[tuple(sorted(S))]
 prices=[];shadow0=shadow1=0
 for g in groups:
    Sz=[]
    for i in g:
       T=raw[i];e=[]
       for j,U in enumerate(T):
          V=T[(j+2)%3];e.append(min(max(W[j][z]for z in range(len(W[j]))if any(U[z,t] for t in range(U.ncols()))),max(W[j][z]for z in range(len(W[j]))if any(V[t,z] for t in range(V.nrows())))))
       Sz.append(e)
    outer=sum(get(x) for x in Sz);native=[max(x[0]for x in Sz),max(x[1]for x in Sz),sum(x[2]for x in Sz)];before=after=min(outer,get(native));patch=[]
    missing=[]
    slices=[(term,j) for term,S in zip(g,Sz,strict=True)for j in range(S[2])]
    for ax in range(3):
       b=(ax+1)%3;L=[]
       for i,j in product(range(native[ax]),range(native[b])):
          t=g[0];x,y=i,j
          if ax==2:t,x=slices[i]
          if b==2:t,y=slices[j]
          U=raw[t][ax]
          if not any(U[r,s] and x<W[ax][r] and y<W[b][s] for r,s in product(range(U.nrows()),range(U.ncols()))):L.append([i,j]);
       missing.append(L)
    if len(g)==2 and native==[2*d,2*d,2*d+1]:
       A=set(map(tuple,missing[0]));B=set(map(tuple,missing[1]));Cc=set(map(tuple,missing[2]));am=all((i,j)in A for i,j in product(range(2*d-k,2*d),range(2*d-w,2*d)));bm=[j for j in range(2*d+1) if all((i,j)in B for i in range(2*d-w,2*d))];cm=[i for i in range(2*d+1) if all((i,j)in Cc for j in range(2*d-k,2*d))];mc=bool(cm);mb=bool(bm);mbc=bool(set(bm)&set(cm));R=(8*d**3+54*d**2+76*d+9)//3-4*d*(d+1)-6*d-2
       rebate=max(k*(3*w-1)if am else 0,2*w if mb else 0,d*k if mc else 0,d*k+2*w if mbc else 0);before=min(before,R-rebate);after=before
       if am and mc:after=min(after,R-2*k*w-d*k);patch=dict(A_mask_rows=list(range(2*d-k,2*d)),A_mask_cols=list(range(2*d-w,2*d)),C_mask_rows=cm,C_mask_cols=list(range(2*d-k,2*d)),d=d)
    shadow0+=before;shadow1+=after;prices.append(dict(group=g,shape=native,units=Sz,ordinary_table=get(native),single_rank=sum(get(U)for U in Sz),unit_prices=[get(U)for U in Sz],old=before,new=after,missing=missing,patch=patch))
 assert (shadow0,shadow1)==(Z['within_same_stencil'],Z['rank']),(shadow0,shadow1,Z)
 J=dict(source=Q,widths=W,shape=Z['shape'],old=shadow0,new=shadow1,groups=prices)
 (p/'F86-F81-native-pilot-stencil.json').write_text(json.dumps(J,indent=2)+'\n')
 print(W,Z['shape'],shadow0,shadow1)
 for x in prices:print(x['group'],x['shape'],x['units'],x['unit_prices'],x['ordinary_table'],x['old'],x['new'],x['patch'])
if __name__=='__main__':run()
