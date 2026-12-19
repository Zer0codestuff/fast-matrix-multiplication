"""Balanced unequal-block outer identities using individual closed inner ranks."""
from pathlib import Path
from itertools import permutations,product
from collections import defaultdict,Counter
from fractions import Fraction as F
import sys,json,time,subprocess,re
from verify_E33_rank48_seed_and_color_fusion import parse
from compose_E20_exact_rectangular import permute,pack
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'astra-D'))
import audit_E35_closure_independent as D
def outer():
    db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'];O=[];seen=set();meta=[]
    ks={(2,2,2):7,(2,2,3):11,(2,3,3):15,(3,3,3):23,(3,3,4):29,(3,4,4):38,(4,4,4):48,(3,3,6):40}
    for R in db:
        g=tuple(sorted(R.get('format',[])))
        if R.get('rank')!=ks.get(g) or not set(R.get('fields',[]))&{'Q','Z','ZT'} or R.get('commutative') or R.get('border') or not R.get('multiplications'):continue
        X=[];rows=[]
        try:
            for t,u in enumerate(R['multiplications']):
                _,e=u.split('=',1);aa,bb=e.split(')*(');A=parse(aa.strip()[1:],'a');B=parse(bb.strip()[:-1],'b');X.append([A,B,{}])
            for s in R['elements']:
                n,f=s.split('=',1);i,j=map(int,n.strip()[1:]);Z=parse(f,'m');rows.append((i,j))
                for u,v in Z.items():X[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
        except (ValueError,AssertionError) as err:
            print('not supported',R.get('file'),err,flush=True);continue
        a,c0=map(max,zip(*rows));b=max(int(k[-1]) for x in X for k in x[0]);Q=(a,b,c0);assert tuple(sorted(Q))==g,(R['file'],Q,g)
        Y=[]
        for U in X:Y.append((F(1),tuple({(int(k[-2])-1)*Q[(j+1)%3]+int(k[-1])-1:v for k,v in W.items()} for j,W in enumerate(U))))
        Q,T=pack(Q,Y);N=defaultdict(F)
        for w,V in T:
            for (i,u),(j,v),(k,z) in product(*V):N[i,j,k]+=w*u*v*z
        N={k:z for k,z in N.items() if z};assert N=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))},R['file']
        key0=len(meta);meta.append(dict(shape=Q,rank=len(T),source=R['source'],file=R['file'],checks=len(N)))
        for pi in permutations(range(3)):
            K,TT=permute((Q,T),pi);L=[]
            for w,S in TT:
                X=[({i//K[(j+1)%3] for i,c in S[j]}, {i%K[(j+1)%3] for i,c in S[j]}) for j in range(3)]
                M=tuple((sum(1<<u for u in X[j][0]),sum(1<<u for u in X[(j+2)%3][1])) for j in range(3));L.append(M)
            sig=K,tuple(sorted(L)); 
            if sig not in seen:seen.add(sig);O.append((K,L,key0,pi))
    return O,meta
def base(N):
 D.N=N;D.seed_tables(True)
 for d in range(4,(D.N+3)//2+1):
  m=2*d
  D.A.put('E35-strong',(m,m+1,m+1),D.ro(d)-2*d*(d+1)-4*d-1)
  D.A.put('E35-strong',(m,m,m+1),D.ro(d)-4*d*(d+1)-6*d-2)
  for k in range(1,d-3):
    R=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)
    D.A.put('B+D-E38-combined',(m-k,m,m+1),R)
    for l in range(1,k+1):
      H=(m-k,m-l,m+1);Q=R-l*(6*d+1-2*k)-l*(l-1)
      if Q<=H[0]*H[1]*H[2]:D.A.put('E40-complete-AB',H,Q)
def run(N):
 t0=time.perf_counter();O,M=outer();print('outer exact seeds',len(M),'oriented support patterns',len(O),flush=True);base(N);A=D.run();print('base closed',len(A),round(time.perf_counter()-t0,1),flush=True)
 lines=[f'{N} {len(O)}',' '.join(str(A[a,b,c]) for a in range(1,N+1) for b in range(a,N+1) for c in range(b,N+1))]
 for Q,L,i,pi in O:
    lines.append(' '.join(map(str,(*Q,len(L),i))));lines.extend(' '.join(str(t) for a in q for t in a) for q in L)
 r=subprocess.run([str(p/'E45_adaptive_outer.run')],input='\n'.join(lines)+'\n',text=True,stdout=subprocess.PIPE,check=True)
 W=[]
 for a,b,c,b0,n,j,A0,B0,C0,*K in json.loads(r.stdout):
    D0,qa,qb,pi=O[j];d=[a,b,c];states=[tuple(((L//q)+(int((M>>i)&1))) for i in range(q)) for L,q,M in zip(d,D0,(A0,B0,C0))]
    M0=[]
    for z,cnt in enumerate(K):
        Q=tuple(sorted(d[i]//D0[i]+int(bool(z&(1<<i))) for i in range(3)))
        if cnt:M0.append(dict(shape=Q,count=cnt,rank=A[Q]))
    assert n==sum(q['count']*q['rank'] for q in M0)
    W.append(dict(shape=d,prior=b0,adaptive=n,savings=b0-n,outer=M[qb],ordered_outer=D0,outer_permutation=pi,partitions=states,leaves=M0,outer_id=j))
 W.sort(key=lambda q:(-q['savings'],q['shape']))
 for U in W:D.A.put('E45-first-adaptive-stage',U['shape'],U['adaptive'])
 B=D.run() if W else A;P0=[dict(shape=h,prior=r,after=B[h],savings=r-B[h]) for h,r in A.items() if B[h]<r];P0.sort(key=lambda q:(-q['savings'],q['shape']))
 out=dict(cap=N,outer_sources=M,oriented_support_patterns=len(O),direct=len(W),after_closure=len(P0),highest=W[:20],highest_closed=P0[:20],all=W,all_after=P0,elapsed=time.perf_counter()-t0)
 (p/f'E45-adaptive-outer-cap{N}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k not in ('outer_sources','highest','all','all_after','highest_closed')},flush=True);print('top seeds',W[:6],flush=True);print('top closed',P0[:6],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
