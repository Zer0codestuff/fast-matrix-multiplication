"""Frozen or fixedpoint broad exact comparator: all coordinate floor/ceil assignments."""
import sys,json,time,subprocess
from pathlib import Path
from itertools import permutations
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-E'))
from E45_adaptive_outer_scan import D
from verify_E33_rank48_seed_and_color_fusion import parse
p=HERE.parent/"astra-E"
def run(N,cap,rmax,x,y,z):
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
    T={K:int(r)for r,K in zip((p/'F05-BROAD-UNGROUPED-TABLE-cap96.txt').read_text().split(),((a,b,c)for a in range(1,Qn+1)for b in range(a,Qn+1)for c in range(b,Qn+1)),strict=True) if K[-1]<=N}
    K0=(x,y,z);stock=T[K0];T[K0]=10**8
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
    txt=f'{N} {len(J)} {x} {y} {z}\n'+' '.join(str(T[a,b,c]) for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1))+'\n'+'\n'.join(M)+'\n'
    cmd=(HERE/'B-F05-targeted-provenance.run')
    W=json.loads(subprocess.check_output([str(cmd)],input=txt,text=True,stderr=subprocess.DEVNULL))
    H=[]
    for a,b,c,prev,r,j,*ml in W:
        V=J[j];dims=(a,b,c);w0=[tuple(d//n+int((m>>h)&1)for h in range(n))for d,n,m in zip(dims,V['shape'],ml[:3],strict=True)];A0=[]
        for t,ct in enumerate(ml[3:]):
            if ct:
                p0=tuple(d//n+int((t>>h)&1)for h,(d,n)in enumerate(zip(dims,V['shape'])))
                A0.append((p0,ct,T[tuple(sorted(p0))]))
        assert sum(o*r for _,o,r in A0)==r
        H.append(dict(shape=dims,rank=r,stock=stock,source=V,widths=w0,leaves=A0))
    print(H,flush=True)
    (HERE/f'B-F05-TARGETED-ORDINARY-{x}x{y}x{z}.json').write_text(json.dumps(H,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
