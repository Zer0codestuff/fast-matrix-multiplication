"""Independent exact delta check for E's extra single pair drop at d27."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,gzip,math,json
from collections import defaultdict
D=Path(__file__).resolve().parent
E=D.parent/'astra-E'
old=E/'49x54x53_m60290_Q_pairmerged.txt.gz';new=E/'49x54x53_m60289_Q_global_pair_drop.txt.gz'
def load(p):
    data=gzip.decompress(p.read_bytes());h,*r=data.splitlines();w=h.split();shape=tuple(map(int,w[1:-1]));assert int(w[-1])==len(r)
    return shape,r,hashlib.sha256(data).hexdigest()
def term(l):
    a=list(map(int,l.split()));w=Q(a[0],a[1]);r=[];j=2
    for _ in range(3):
        s=a[j];j+=1;r.append(list(zip(a[j:j+2*s:2],a[j+1:j+2*s:2])));j+=2*s
    assert j==len(a);return w,*r
s0,R,h=load(old);s1,T,h2=load(new)
assert s0==s1 and len(R)==len(T)+1
left=[0]
for i,r in enumerate(T):left.append(left[-1]+(R[i]==r))
right=[sum(R[i+1]==r for i,r in enumerate(T))]
for i,r in enumerate(T):right.append(right[-1]-(R[i+1]==r))
j=max(range(len(left)),key=lambda i:left[i]+right[i])
X=[(a,b) for i,b in enumerate(T) if (a:=R[i+(i>=j)])!=b]
wp,ap,bp,cp=term(R[j]);pp=dict(bp)
def compare(a,b):
    wa,aa,ba,ca=term(a);wb,ab,bb,cb=term(b)
    assert aa==ab and ca==cb
    u={i:wb*x for i,x in bb}
    for i,x in ba:u[i]=u.get(i,Q(0))-wa*x
    v=next(x for x in pp if pp[x]);s=u.get(v,Q(0))/pp[v]
    assert all(u.get(x,Q(0))==s*pp.get(x,0) for x in set(u)|set(pp))
    return s,aa,ca
U=[compare(a,b) for a,b in X]+[(-wp,ap,cp)]
den=math.lcm(*(w.denominator for w,*_ in U));A=defaultdict(int)
for w,G,H in U:
    c=int(w*den)
    for i,u in G:
        for j0,v in H:A[i,j0]+=c*u*v
assert not any(A.values())
o=dict(shape=list(s0),old_rank=len(R),new_rank=len(T),old_sha=h,new_sha=h2,
    old_dropped_index=j,modified_rows=len(X),tested_pair_terms=len(U),touched_pair_coordinates=len(A),mismatches=0)
(D/'audit_E27_pair_drop_result.json').write_text(json.dumps(o,indent=2)+'\n')
print(o)
