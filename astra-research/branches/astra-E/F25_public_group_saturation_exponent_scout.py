"""Look for a public uniform common-factor saturation strong enough to improve local omega."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import json,re,sys,time,math,heapq
p=Path(__file__).parent
repo=p.parents[2]/'.local/ref/FastMatrixMultiplication/schemes'
def run(nmax):
    tm=time.perf_counter();A=[];K=[];known=set();n0=0;bad=0;scope=math.log(14180)/math.log(32);H=[]
    for f in repo.rglob('*.json'):
        m=re.match(r'(\d+)x(\d+)x(\d+)_m(\d+)',f.name)
        if not m:continue
        d=tuple(map(int,m.groups()[:3]));r=int(m.group(4));vol=math.prod(d)
        if min(d)<2 or max(d)>nmax or r>4000 or 'F2' in f.name or 'F3' in f.name or 'complex' in f.name:continue
        if 3*math.log(r)/math.log(vol)>3.22:continue
        try:T=json.load(open(f))
        except (ValueError,OSError):bad+=1;continue
        if T.get('z2') or 'uvw' in T or not all(k in T for k in ('u','v','w')) or any(len(T[k])!=r for k in ('u','v','w')):continue
        k=(d,r,T.get('invariant_f'),T.get('invariant_g'),f.name)
        if k in known:continue
        known.add(k);n0+=1
        for j,c in enumerate('uvw'):
            C=defaultdict2() if False else {}
            for V in T[c]:
               W=[(i,x)for i,x in enumerate(V)if x and x not in ('0','0/1')]
               if not W:break
               if all(isinstance(w,int)for _,w in W):
                   g=math.gcd(*(a for i,a in W));g=g if W[0][1]>0 else -g
                   key=tuple((u,x//g)for u,x in W)
               else:
                   z=F(str(W[0][1]));key=tuple((u,F(str(x))/z)for u,x in W if x)
               C[key]=C.get(key,0)+1
            else:
                g=math.gcd(*C.values())
                if g>1:
                   e=3*math.log(r/g)/math.log(vol/g);Q=dict(shape=d,rank=r,max_group=g,hist=Counter(C.values()),mode=j,e=e,source=str(f.relative_to(repo)))
                   A.append(Q)
                   if e<scope:print('SCOPE FRONTIER REQUIRES EXACT REPLAY',Q,flush=True)
                # Weighted fractional asymptotic diagnostic only, never a proof.
                ratio=sum(s**(scope/3)for s in C.values())/vol**(scope/3)
                if len(H)<25 or ratio<-H[0][0]:
                    heapq.heappush(H,(-ratio,n0,j,dict(shape=d,rank=r,hist=Counter(C.values()),source=str(f.relative_to(repo)),axis=j,heuristic_ratio=ratio)))
                    if len(H)>25:heapq.heappop(H)
        if n0%1000==0:print(n0,'sat',len(A),'best',min((q['e']for q in A),default=3),'sec',time.perf_counter()-tm,flush=True)
    A.sort(key=lambda q:q['e']);R=dict(nmax=nmax,scanned=n0,bad=bad,all_uniform=A,best_heuristic=[q[3]for q in sorted(H,reverse=True)],secs=time.perf_counter()-tm)
    (p/f'F25-PUBLIC-GROUP-SATURATION-EXPONENT-cap{nmax}.json').write_text(json.dumps(R,indent=2)+'\n')
    print(R['scanned'],len(A),A[:12],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
