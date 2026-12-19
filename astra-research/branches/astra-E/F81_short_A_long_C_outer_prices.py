"""Matched portfolio using F77 short-A and long-C mask eligibility inside common-A paired catalog leaves."""
from pathlib import Path
from itertools import product,permutations
from collections import defaultdict, Counter
from fractions import Fraction as F
import sys,json,time,subprocess
from E48_outer_flag_gauges import read as outer_read
from F68_block_channel_transfer_scout import check_q
from F33_p7_pencil_atlas import C
from five_cut_transport import ROOT
p=Path(__file__).parent;D=p.parent/'astra-D'
def run(cap):
 t0=time.time();L=json.loads((p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text())['sources'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};K=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)];P=dict(zip(K,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));A={k:v for k,v in P.items()if k[-1]<=cap};J={}
 for src in L:
    q=tuple(src['shape']);rank=src['rank'];
    if max(q)>6 or rank>64:continue
    raw=[tuple(C(X.tolist())for X in V)for V in outer_read(q,DB[src['file']])];
    if not check_q(q,raw):continue
    for v in permutations(range(3)):
       w=tuple(q[i]for i in v)
       if w[0]>3 or w[1]>4:continue
       Z=[tuple(U[i] if (i+1)%3==j else U[j].transpose()for i,j in zip(v,v[1:]+v[:1],strict=True))for U in raw];Q=defaultdict(list)
       for i,T in enumerate(Z):
          s=next(x for x in T[0].entries()if x);Q[tuple((T[0]/s).entries())].append(i)
       G=tuple(tuple(V)for V in Q.values()if len(V)==2)
       if not G:continue
       H=tuple(tuple((sum(1<<i for i in range(A.nrows())if any(A[i,j]for j in range(A.ncols()))),sum(1<<j for j in range(A.ncols())if any(A[i,j]for i in range(A.nrows()))),sum(1<<i for i,z in enumerate(A.entries())if z))for A in S)for S in Z)
       J.setdefault((w,rank,H,G),dict(file=src['file'],shape=w,perm=v));
 print('oriented exact anchors',len(J),flush=True);S=list(J);P0=[f'{cap} {len(S)} 7 15 3',' '.join(str(v)for v in A.values())];
 for i,(w,n,H,G)in enumerate(S):
    P0.append(' '.join(map(str,(*w,n,len(G),i))));P0.extend(' '.join(str(a)for V in T for a in V)for T in H);P0.extend(' '.join(map(str,j))for j in G)
 Z=subprocess.check_output([p/'F81_short_A_long_C_outer_prices.run'],input='\n'.join(P0)+'\n',text=True);old=A.copy();now=A.copy();W={}
 for z in Z.splitlines():
    V=z.split();h=tuple(sorted(map(int,V[1:4])));L=list(map(int,V[4:]));
    if V[0]=='D':old[h]=L[0];now[h]=L[1]
    else:
       i,d,k,w,a,b,c,r0,r1,count=L;assert count>=0;W[h]=dict(shape=h,oriented=tuple(map(int,V[1:4])),source=J[S[i]],d=d,thickness=[k,w],masks=[a,b,c],within_same_stencil=r0,rank=r1,new_slots=count)
 def extension(A):
    z=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items());J0=subprocess.check_output([D/'audit_E_close.run',str(cap),'pad','allranks'],input=z,text=True);return {tuple(t[:3]):t[3]for t in json.loads(J0)}
 B=extension(old);C0=extension(now);R=[]
 for h,b in B.items():
    if C0[h]<b:R.append(dict(shape=h,prior=b,rank=C0[h],gain=b-C0[h],actual_direct=W[h]if h in W and W[h]['rank']==C0[h] else None));
 R.sort(key=lambda z:-z['gain']);out=dict(cap=cap,charts=len(S),scope='literal coordinate width profiles with one short/long masked band, disjoint common-A pairs; matched older E35 short-A and strong-C/B+C order of operations plus ordinary closure, prior same price table',direct=sum(now[h]<old[h]for h in old),closed=len(R),results=R,sec=time.time()-t0);(p/f'F81-SHORT-A-LONG-C-OUTER-PORTFOLIO-cap{cap}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='results'},R[:8],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
