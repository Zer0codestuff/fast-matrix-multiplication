"""Exact gate census and signed 3-slot basis construction for replicated first reduction."""
from itertools import product
from collections import deque

def allowed(u,up,t,tp,b,bp,s,sp):
    return not any(x%2 for x in (u-up,t+tp,b-bp,s+sp,u+t*up,t*b,s*up,s*b+sp*bp))
fixed={}
for u in (0,1):
    states=[x for x in product((0,1),repeat=7) if allowed(u,*x)]
    fixed[u]=states
assert fixed[1]==[(1,1,1,0,0,0,0)]
for X in [(0,1,1,0,0,0,0),(0,0,0,0,0,0,0),(0,0,0,1,1,0,0),(0,0,0,1,1,1,1)]: assert X in fixed[0]
print("F2 gate states when inward",len(fixed[0]),"when outward",len(fixed[1]),fixed[1])

I=(1,0,0,0,1,0,0,0,1)
def trans(M,i,j,t):
    # A-column i with dual countereffect B-column j.
    A,B=M
    A=list(A);B=list(B)
    for h in range(3):
        A[3*h+i]+=t*A[3*h+j]
        B[3*h+j]-=t*B[3*h+i]
    if all(abs(q)<=1 for q in A+B):return tuple(A),tuple(B)
def col(A,i):return A[i::3]
todo=deque([((I,I),[])])
seen={(I,I)}
while todo:
    M,pp=todo.popleft()
    if col(M[0],0)==(1,1,1) and col(M[1],0)==(1,1,-1):
        break
    for i,j,t in product(range(3),range(3),(1,-1)):
        if i==j: continue
        Q=trans(M,i,j,t)
        if Q and Q not in seen:
            seen.add(Q);todo.append((Q,pp+[(i,j,t)]))
else:raise AssertionError("ternary signed GL3 bridge not found")
assert pp
cur=(I,I)
for step in pp:
    cur=trans(cur,*step)
    A,B=cur
    assert all(sum(A[3*i+k]*B[3*j+k] for k in range(3))==int(i==j) for i in range(3) for j in range(3))
print("signed ternary GL3 bridge",pp,"final A*,B*",col(cur[0],0),col(cur[1],0),"seen",len(seen))
