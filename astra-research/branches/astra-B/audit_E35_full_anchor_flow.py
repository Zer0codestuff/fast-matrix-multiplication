"""Combinatorial independent exhaustive check of the full-lower anchor flow."""
from itertools import product
from random import Random
from pathlib import Path
import json,time
from E35_joint_C_B_deadline_flow import optimal_full_anchor

def exhaustive(d,B,C):
    def max_bonus(H,j=0,used=0):
        if j==len(H):return 0
        h=H[j]
        return max([max_bonus(H,j+1,used)]+[h+max_bonus(H,j+1,used|1<<i)for i in range(min(h,d-3))if not used>>i&1])
    ans=0
    for anchor in range(1,len(C)):
      opts=[('-',)if j==anchor else ('-',)+(('B','X')if j<len(B)and B[j]else())+(('C',)if 0<j<len(C)else())for j in range(max(len(B),len(C)))]
      for A in product(*opts):
        p=A.count('C')
        if p>d-1 or A.count('B')>d-3 or A.count('X')>1:continue
        H=[B[j]for j,m in enumerate(A)if m=='B']
        price=sum(h+int(h==d)for h in H)+max_bonus(H)
        price+=sum(B[j]for j,m in enumerate(A)if m=='X')
        price+=sum(2*d+2 if j<len(B)else 3*d+2 for j,m in enumerate(A)if m=='C')-int(p==d-1)
        ans=max(ans,2*d+2-d*int(anchor<len(B))+price)
    return ans

def run():
    t0=time.monotonic();rr=Random(62052312);n=0
    for d in range(5,9):
      for t in range(35):
        q=rr.randrange(2,8);w=rr.randrange(max(3,q+2))
        B=tuple(sorted((rr.randrange(d+1)for j in range(w)),reverse=True));C=(d,)*q
        r,s,a=optimal_full_anchor(d,B,C);test=exhaustive(d,B,C);assert r==test,(d,B,C,r,test)
        n+=1
    J=dict(exact_exhaustive_controls=n,interior_and_exterior=True,scope='uniform full-lower C and one anchor either interior or exterior to B; independent role subset and deadline matching; Gram and physical witnesses certified separately',seconds=time.monotonic()-t0)
    Path('B-E35-ANCHORED-C-B-FLOW-PILOT.json').write_text(json.dumps(J,indent=2)+'\n');print(J)
if __name__=='__main__':run()
