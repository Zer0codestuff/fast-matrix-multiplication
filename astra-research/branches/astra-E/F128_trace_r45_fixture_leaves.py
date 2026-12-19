"""Look up or recover exact adaptive recipe matches for residual r45 fixtures."""
from pathlib import Path
from itertools import product,permutations
import subprocess,sys,json,time
from E45_adaptive_outer_scan import D,base,outer
from F107_no_transfer_p7_r25_complete_AB import table
p=Path(__file__).parent
def run():
 N=37;tm=time.perf_counter();P=table();D.N=N;base(N)
 shapes=[(6,11,24),(6,12,24),(6,24,34),(6,24,35),(6,24,36),(5,5,12),(5,5,10),(6,12,20),(6,12,22),(6,11,18),(6,10,18),(6,18,31),(6,18,32),(6,10,17),(6,9,17),(6,17,28),(6,17,29)]
 targets={k:P[k]for k in shapes}
 for k in shapes:print(k,P[k],{s:b[k]for s,b in D.A.tables.items()if k in b},flush=True)
 O,Meta=outer();Nom={q:u if q not in targets else u+1 for q,u in P.items()if q[-1]<=N}
 Z=[f'{N} {len(O)}',' '.join(str(u)for u in Nom.values())]
 for Q,L,i,pi in O:
    Z.append(' '.join(map(str,(*Q,len(L),i))));Z.extend(' '.join(str(t) for a in q for t in a) for q in L)
 r=subprocess.run([p/'E45_adaptive_outer.run'],input='\n'.join(Z)+'\n',text=True,stdout=subprocess.PIPE,check=True)
 W=[]
 for a,b,c,b0,n,j,A0,B0,C0,*K in json.loads(r.stdout):
    D0,qa,qb,pi=O[j];d=[a,b,c];tg=tuple(sorted(d));
    if tg not in targets:continue
    states=[tuple(((L//q)+(int((M>>i)&1))) for i in range(q)) for L,q,M in zip(d,D0,(A0,B0,C0))]
    M0=[]
    for z,cnt in enumerate(K):
        Q=tuple(sorted(d[i]//D0[i]+int(bool(z&(1<<i))) for i in range(3)))
        if cnt:M0.append(dict(shape=Q,count=cnt,rank=Nom[Q]))
    assert n==sum(q['count']*q['rank'] for q in M0)
    W.append(dict(shape=d,prior=targets[tg],adaptive=n,outer=Meta[qb],ordered_outer=D0,outer_permutation=pi,partitions=states,leaves=M0,outer_id=j))
    print(W[-1],flush=True)
 P0={};J=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'))
 for j in J:
    if j['source']['rank']!=7:continue
    for (ia,(a,_)),(ib,(b,_)),(ic,(c,_)) in product(*[list(enumerate(x[1]))for x in j['flags']]):
       z=[0]*8
       for t in range(7):
          m=(1<<t);x=sum(1<<l for l,k in enumerate((a,b,c)) if not (k&m));z[x]+=1
       P0.setdefault(tuple(z),(j['source_id'],ia,ib,ic))
 Z=[f'{N} 10 {len(P0)}',' '.join(str(u)for u in Nom.values()),*[' '.join(map(str,(*v,*k)))for k,v in P0.items()]]
 r=subprocess.run([p/'E49_strassen_unbalanced.run'],input='\n'.join(Z)+'\n',text=True,stdout=subprocess.PIPE,check=True)
 K0=[z for z in json.loads(r.stdout)if tuple(sorted(z[:3])) in targets]
 for z in K0:print('gauged',z,flush=True)
 (p/'F128-R45-FIXTURE-LEAF-PROVENANCE.json').write_text(json.dumps(dict(direct_matches={str(k):{s:b[k]for s,b in D.A.tables.items()if k in b}for k in shapes},targets={str(k):v for k,v in targets.items()},adaptive=W,gauged_strassen=K0,seconds=time.perf_counter()-tm),indent=2)+'\n')
if __name__=='__main__':run()
