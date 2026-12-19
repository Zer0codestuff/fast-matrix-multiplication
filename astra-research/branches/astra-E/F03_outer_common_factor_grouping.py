"""Fair group-vs-sum leaf portfolio; supports exact certificate route."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations
import json,sys,subprocess
from time import perf_counter
from verify_E33_rank48_seed_and_color_fusion import parse
p=Path(__file__).parent
def run(N,mode,cap=8):
    tm=perf_counter();M=[];Qn=96
    db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'];O=[];J=[]
    V0={K:int(r)for r,K in zip((p/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),((a,b,c)for a in range(1,Qn+1)for b in range(a,Qn+1)for c in range(b,Qn+1)),strict=True)}
    for nm in ['E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json']:
       for W in json.load(open(p/nm))['winners']:
          h,r=(tuple(W['shape']),W['gauged'])if isinstance(W,dict)else(tuple(W[:3]),W[4]);V0[h]=min(V0[h],r)
    for d in range(5,48):
       R=(8*d**3+54*d*d+76*d+9)//3
       for k in range(1,d-3):
          q=(2*d-k,2*d+1,2*d+1);r=R-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3
          V0[q]=min(V0[q],r)
    V0={k:r for k,r in V0.items()if k[-1]<=N}
    for R in db:
       if R.get('rank',999)>128 or R.get('commutative')or R.get('border')or not set(R.get('fields',[]))&{'Q','Z','ZT'}or not R.get('multiplications')or min(R['format'])<2 or max(R['format'])>cap:continue
       V=[]
       try:
          for t,u in enumerate(R['multiplications']):
             _,e=u.split('=',1);aa,bb=e.split(')*(');A=parse(aa.strip()[1:],'a');B=parse(bb.strip()[:-1],'b');V.append([A,B,{}])
          for s in R['elements']:
             nt,f=s.split('=',1);i,j=map(int,nt.strip()[1:]);Z=parse(f,'m')
             for u,v in Z.items():V[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
          a,b,c=max(int(i[-2])for i in [k for T in V for k in T[0]]),max(int(k[-1])for T in V for k in T[0]),max(int(k[-1])for T in V for k in T[1])
          Q=(a,b,c);assert tuple(sorted(Q))==tuple(sorted(R['format']))
          U=[tuple((sum(1<<int(h)for h in {int(z[-2])-1 for z in W[j]}),sum(1<<int(h)for h in {int(z[-1])-1 for z in W[(j+2)%3]}))for j in range(3))for W in V]
          groups=[]
          for j in range(3):
             G=defaultdict(list)
             for i,W in enumerate(V):
                 L=sorted(W[j].items());z=F(str(L[0][1]));G[tuple((w,F(str(v))/z)for w,v in L)].append(i)
             for a in G.values():
                for h in range(2,min(len(a),5)+1):
                   groups.extend((j,q)for q in combinations(a,h))
                if len(a)>5:groups.append((j,tuple(a)))
       except (ValueError,AssertionError,IndexError):
          continue
       if not groups:continue
       sig=Q,tuple(U),tuple(groups)
       if sig in O:continue
       O.append(sig);i=len(J);J.append(dict(shape=Q,rank=len(V),file=R['file'],groups=groups,masks=U))
       M.append(' '.join(map(str,(*Q,len(V),len(groups),i))));M.extend(' '.join(str(t)for V in H for t in V)for H in U)
       M.extend(' '.join(map(str,(j,len(q),*q)))for j,q in groups)
    txt=f'{N} {len(J)} {mode}\n'+' '.join(str(v)for v in V0.values())+'\n'+'\n'.join(M)+'\n'
    print('distinct labels',len(J),flush=True)
    Z=subprocess.run([str(p/'F03_outer_common_factor_grouping.run')],input=txt,text=True,stdout=subprocess.PIPE,check=True)
    W=[]
    for row in Z.stdout.splitlines():
       a,b,c,i,r,L,*S=map(int,row.split());assert len(S)==L
       w=(a,b,c);prior=V0[tuple(sorted(w))]
       q,r0=tuple(w[k]//J[i]['shape'][k] for k in range(3)),tuple(w[k]%J[i]['shape'][k] for k in range(3))
       E=[tuple(q[k]+bool((V[k][0]&((1<<r0[k])-1)) and (V[k][1]&((1<<r0[k])-1)))for k in range(3))for V in J[i]['masks']]
       re=sum(V0[tuple(sorted(E[i0]))]for i0 in range(len(E)));chk=re;seen=set();leaf=[]
       for l in S:
          j,T=J[i]['groups'][l];a0=(j+2)%3
          assert not any(t in seen for t in T);seen.update(T)
          Sh=tuple(sum(E[t][k]for t in T)if k==a0 else max(E[t][k]for t in T)for k in range(3));rank=V0[tuple(sorted(Sh))]
          chk+=rank-sum(V0[tuple(sorted(E[t]))]for t in T);leaf.append((j,T,Sh,rank))
       assert chk==r and re>r
       W.append(dict(dims=w,outer_id=i,rank=r,prev=prior,sum=re,groups=leaf))
    H=dict(n=N,mode=mode,scanned=len(J),wins=W,secs=perf_counter()-tm,sources=J)
    print('wins',len(W),'largest',sorted(W,key=lambda z:z['prev']-z['rank'],reverse=True)[:3],flush=True)
    (p/f'F03-OUTER-COMMON-GROUPING-cap{N}-mode{mode}.json').write_text(json.dumps(H,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
