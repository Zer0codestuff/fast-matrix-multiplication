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
    T={K:int(r)for r,K in zip((p/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),((a,b,c)for a in range(1,Qn+1)for b in range(a,Qn+1)for c in range(b,Qn+1)),strict=True)}
    for nm in ['E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json']:
       for W in json.load(open(p/nm))['winners']:
          h,r=(tuple(W['shape']),W['gauged'])if isinstance(W,dict)else(tuple(W[:3]),W[4]);T[h]=min(T[h],r)
    for d in range(5,48):
       R=(8*d**3+54*d*d+76*d+9)//3
       for k in range(1,d-3):
          q=(2*d-k,2*d+1,2*d+1);r=R-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3
          T[q]=min(T[q],r)
    T={k:r for k,r in T.items()if k[-1]<=N}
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
    FL='\n'.join(M)+'\n'
    for q,r in [((8,19,35),3181),((8,19,26),2389),((8,18,35),2949),((11,11,22),1647)]:
        tabname='F05-BROAD-UNGROUPED-TABLE-cap96.txt' if q==(8,19,35) else '../astra-D/audit_E_F12_homogeneous_cap96.txt' if q==(8,18,35) else 'E48-rank-table-expanded_astra-adaptive-cap96.txt'
        B={K:int(v)for K,v in zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),(p/tabname).read_text().split(),strict=True)}
        B[q]=r+1
        txt=f'{N} {len(J)}\n'+' '.join(str(B[a,b,c]) for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1))+'\n'+FL
        Z=subprocess.run([str(p/'F397_F05_targeted.run'),*map(str,q)],input=txt,text=True,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,check=True)
        for a,b,c,prev,r,j,*ml in json.loads(Z.stdout):
          V=J[j];shape=V['shape'];dims=(a,b,c);profile=ml[3:]
          leaves=[(z0,tuple(sorted(dims[k]//shape[k]+((i>>k)&1)for k in range(3))))for i,z0 in enumerate(profile)if z0]
          print(q,r,V,ml[:3],[(count,u,B[u])for count,u in leaves],flush=True)
if __name__=='__main__':run(36,9,1)
