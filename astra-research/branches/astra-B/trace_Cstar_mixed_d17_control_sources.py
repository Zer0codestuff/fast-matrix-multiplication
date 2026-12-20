"""Frozen or fixedpoint broad exact comparator: all coordinate floor/ceil assignments."""
import sys,json,time,subprocess
from pathlib import Path
from itertools import permutations
from E45_adaptive_outer_scan import D
from verify_E33_rank48_seed_and_color_fusion import parse
p=Path(__file__).parent
def run(N,cap,rmax):
    tm=time.perf_counter();Qn=96
    db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'];O=[];J=[];M=[]
    from F107_no_transfer_p7_r25_complete_AB import table
    T={k:r for k,r in table().items()if k[-1]<=N};targets=[(8,19,35),(8,19,26),(8,18,35),(11,11,22)];
    for t in targets:T[t]+=1
    for R in db:
       if R.get('rank',999)>128 or R.get('commutative')or R.get('border')or not set(R.get('fields',[]))&{'Q','Z','ZT'}or not R.get('multiplications')or min(R['format'])<2 or max(R['format'])>cap:continue
       V=[]
       try:
          for t,u in enumerate(R['multiplications']):
             _,e=u.split('=',1);aa,bb=e.split(')*(');A=parse(aa.strip()[1:],'a');B=parse(bb.strip()[:-1],'b');V.append([A,B,{}])
          for s in R['elements']:
             nt,f=s.split('=',1);i,j=map(int,nt.strip()[1:]);Z=parse(f,'m')
             for u,v in Z.items():V[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
          a,b,c=max(int(i[-2])for i in [k for T1 in V for k in T1[0]]),max(int(k[-1])for T1 in V for k in T1[0]),max(int(k[-1])for T1 in V for k in T1[1])
          Q=(a,b,c);assert tuple(sorted(Q))==tuple(sorted(R['format']))
          U=[tuple((sum(1<<int(h)for h in {int(z[-2])-1 for z in W[j]}),sum(1<<int(h)for h in {int(z[-1])-1 for z in W[(j+2)%3]}))for j in range(3))for W in V]
       except (ValueError,AssertionError,IndexError):
          continue
       for o in permutations(range(3)):
          H=tuple(Q[i]for i in o);back=((o[0]-o[2])%3==2)
          U0=[tuple(W[i][::-1] if back else W[i] for i in o)for W in U]
          sig=H,tuple(sorted(U0))
          if sig in O:continue
          O.append(sig);i=len(J);J.append(dict(shape=H,rank=len(V),file=R['file'],orientation=o))
          M.append(' '.join(map(str,(*H,len(V),i))));M.extend(' '.join(str(t)for V in H1 for t in V)for H1 in U0)
    print('distinct labels',len(J),flush=True)
    FL='\n'.join(M)+'\n';txt=f'{N} {len(J)} {len(targets)}\n'+'\n'.join(' '.join(map(str,v))for v in targets)+'\n'+' '.join(str(T[a,b,c]) for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1))+'\n'+FL
    V=json.loads(subprocess.check_output([p.parent/'astra-E'/'F173_trace_B_leaves.run'],input=txt,text=True,stderr=subprocess.DEVNULL));R=[]
    for a,b,c,b0,n,j,A0,B0,C0,*K in V:
        P0=tuple(J[j]['shape']);d=(a,b,c);W=[(tuple(d[i]//P0[i]+int(bool(z&(1<<i)))for i in range(3)),k)for z,k in enumerate(K)if k];U=[(q,k,T[tuple(sorted(q))])for q,k in W];assert sum(k*r for q,k,r in U)==n
        x=dict(shape=d,rank=n,outer=J[j],masks=[A0,B0,C0],leaves=U);R.append(x);print(x,flush=True)
    (p/'B-E35-MIXED-HALF1-d17-TARGETED-OUTER-PROVENANCE.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(35,8,1)
