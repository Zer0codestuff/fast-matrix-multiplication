"""Broad near-optimal square adaptive portfolio, verify only improving parents."""
from pathlib import Path
from itertools import product
from time import perf_counter
import sys,json,subprocess
from verify_E33_rank48_seed_and_color_fusion import parse
p=Path(__file__).resolve().parent
def run():
 N=96;tm=perf_counter();M=[]
 db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'];O=[];J=[]
 P0={K:int(r)for r,K in zip((p/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),((a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)),strict=True)}
 for n1 in ['E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json']:
    for W in json.load(open(p/n1))['winners']:
       h,r=(tuple(W['shape']),W['gauged'])if isinstance(W,dict)else(tuple(W[:3]),W[4]);P0[h]=min(P0[h],r)
 for d in range(5,48):
    R=(8*d**3+54*d*d+76*d+9)//3
    for k in range(1,d-3):
       q=(2*d-k,2*d+1,2*d+1);r=R-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3
       P0[q]=min(P0[q],r)
 for r in db:
    if r.get('rank',999)>128 or r.get('commutative')or r.get('border')or not set(r.get('fields',[]))&{'Q','Z','ZT'}or not r.get('multiplications')or min(r['format'])<2 or max(r['format'])>9:continue
    V=[]
    try:
       for t,u in enumerate(r['multiplications']):
          _,e=u.split('=',1);aa,bb=e.split(')*(');A=parse(aa.strip()[1:],'a');B=parse(bb.strip()[:-1],'b');V.append([A,B,{}])
       for s in r['elements']:
          n,f=s.split('=',1);i,j=map(int,n.strip()[1:]);Z=parse(f,'m')
          for u,v in Z.items():V[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
       a,b,c=max(int(i[-2])for i in [k for T in V for k in T[0]]),max(int(k[-1])for T in V for k in T[0]),max(int(k[-1])for T in V for k in T[1])
       Q=(a,b,c);assert tuple(sorted(Q))==tuple(sorted(r['format']))
       U=[tuple((sum(1<<int(h)for h in {int(z[-2])-1 for z in W[j]}),sum(1<<int(h)for h in {int(z[-1])-1 for z in W[(j+2)%3]}))for j in range(3))for W in V]
    except (ValueError,AssertionError,IndexError) as e:
       continue
    sig=Q,tuple(sorted(U))
    if sig in O:continue
    O.append(sig);i=len(J);J.append(dict(shape=Q,rank=len(V),file=r['file']));M.append(' '.join(map(str,(*Q,len(U),i))));M.extend(' '.join(str(t)for V in H for t in V)for H in U)
 txt=f'{N} {len(J)}\n'+' '.join(str(v)for v in P0.values())+'\n'+'\n'.join(M)+'\n'
 print('distinct labels',len(J),flush=True)
 V=subprocess.run([str(p/'E84_square_outer_portfolio.run')],input=txt,text=True,stdout=subprocess.PIPE,check=True)
 W=[]
 for row in V.stdout.splitlines():
    k,i,r,*rr=map(int,row.split());U=J[i];assert len(rr)==17
    W.append(dict(square=k,rank=r,outer=U,width_profiles=[rr[:3],rr[3:6],rr[6:9]],leaf_counts=rr[9:]))
 print(W,flush=True)
 (p/'E84-square-outer-broad-scan.json').write_text(json.dumps(dict(n=N,sources=J,scanned=len(J),wins=W,seconds=perf_counter()-tm),indent=2)+'\n')
if __name__=='__main__':run()
