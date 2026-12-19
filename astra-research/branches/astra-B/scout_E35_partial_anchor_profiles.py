"""Finite partial-anchor price comparison against the same B/C deadline chart."""
from pathlib import Path
from random import Random
from itertools import product
import json,time,sys
from E35_joint_C_B_deadline_flow import optimal,optimal_partial_anchor,optimal_full_anchor
from E35_staircase_A_cohort_optimality import B_schedule

def compare(d,B,C):
 w=C[0];assert w<=2*d and len(C)>=len(B)
 R=[];old=B_schedule(B,d)[0]+d*(len(B)+w+int(w==2*d));lim=min(d-2,w//2)
 for u in range(1,lim+1):
    q=tuple(min(c,u)for c in C)
    if not any(q[1:]):continue
    V=optimal(d,B,q,u,u if w>2*u else u-1);m=V[0]+d*(len(B)+w+int(w==2*d))
    if m>old:old=m
    v=optimal_partial_anchor(d,B,q,u);R.append((v[0]+d*(len(B)+w+int(w==2*d)),u,v[1],v[2],v[3]))
 q=sum(z>=d for z in C)
 if q>=2:
    p,plan,a=optimal_full_anchor(d,B,(d,)*q);old=max(old,p+d*(len(B)+1))
 N=max(R)if R else (old,0,[],None,None)
 return old,max(old,N[0]),N

def brute_partial(d,B,C,u):
    def sched(seq,n,used=0,i=0):
        if i==len(seq):return 0
        return max([sched(seq,n,used,i+1)]+[v+sched(seq,n,used|1<<k,i+1)for k,v in seq[i]if not used>>k&1])
    val=0
    for a in range(1,len(C)):
      if not C[a]:continue
      for t in range(1,u+1):
        U=[('-',)if j==a else ('-',)+(('B','X')if j<len(B)and B[j]else())+(('C',)if j and C[j]else())for j in range(len(C))]
        for Q in product(*U):
            if Q.count('B')>d-3 or Q.count('C')>d-3 or Q.count('X')>1:continue
            BB=[];CC=[];m=C[a]+int(t<=C[a])if a<len(B)else 2*C[a]
            for j,h in enumerate(Q):
                c=C[j]
                if h=='B':
                    b=B[j];m+=b+int(b==d);BB.append([(k,b)for k in range(min(b,d-3))])
                elif h=='X':m+=B[j]
                elif h=='C':
                    inside=j<len(B);m+=c if inside else 2*c
                    CC.append([(k-1,c-int(not inside)+int(max(k,t)<=min(c,C[a])))for k in range(1,min(c,u)+1)if k!=t])
            val=max(val,m+sched(BB,d-3)+sched(CC,u))
    return val

def run(num=300):
    rr=Random(62052317);t0=time.monotonic();cases=[];N=[]
    for j in range(160):
        d=rr.randrange(5,9);u=rr.randrange(1,d-1);q=rr.randrange(2,7);W=rr.randrange(q+1)
        B=tuple(sorted((rr.randrange(d+1)for h in range(W)),reverse=True));C=(u,)+tuple(sorted((rr.randrange(1,u+1)for h in range(q-1)),reverse=True));v=optimal_partial_anchor(d,B,C,u)[0]
        assert v==brute_partial(d,B,C,u),(d,B,C,u,v)
    for j in range(num):
        d=8;w=rr.randrange(8,17);m=rr.randrange(3,10);W=rr.randrange(0,m+1)
        B=tuple(sorted((rr.randrange(d+1)for h in range(W)),reverse=True));C=(w,)+tuple(sorted((rr.randrange(1,min(w,d+1)+1)for h in range(m-1)),reverse=True));o,n,R=compare(d,B,C)
        if n>o:N.append(dict(d=d,B=B,C=C,old=o,new=n,gain=n-o,data=R))
    N.sort(key=lambda t:(-t['gain'],-t['new']))
    O=dict(cases=num,brute_controls=160,improved=len(N),examples=N,seconds=time.monotonic()-t0,scope='matched full/partial anchor, ordinary B/C deadline, and pure B baseline; absolute virtual packet rebate, not actual projected rank')
    Path('B-E35-PARTIAL-ANCHOR-PROFILES.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='examples'else v[:8]for k,v in O.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 300)
