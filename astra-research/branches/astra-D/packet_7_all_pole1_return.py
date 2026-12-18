"""Look for a rank-seven integer form of 3*T_packet after D13's clean merge."""
from pathlib import Path
from fractions import Fraction as Q
import contextlib,io,json
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 import packet_287_270_construct as X
F=Path('FMM-D13-313-35-dirty-scheme.json');_,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
Q0=X.case
A0,B0,C0=X.A0,X.B0,X.C0
A6,B6,C6=X.A6,X.B6,X.C6
a=X.R(A6,A0,Q(1,3),Q(-1,3));b=X.R(B6,B0,Q(1,3),Q(-1,3))
assert all(q.denominator==1 for v in (a,b) for i,q in v)
a=[(i,int(q)) for i,q in a];b=[(i,int(q)) for i,q in b]
s=Q(1,3)
local=[T[i] for i in Q0 if i not in (65,71)]+[
    (-s,[A0,b,C0]),(-s,[a,B6,C0]),(-s,[A6,B6,X.C5])]
assert len(local)==8
# X.delta uses A36 rows; D13 is the same packet tensor as A36.
X.delta(Q0,local)
assert X.score(local)[:3]==[8,7,7]
X.final=local
import packet_8_exact_return as R
C=R.C
def go(depth=2):
    rows=[(C,())];N=0;seen={C};opts={};best=(8,7,7)
    for d in range(depth):
        todo=[]
        for G,path in rows:
            K=R.available(G)
            for e in R.lines(G):
                for H,p,ts,ax,s in R.one(G,e,K):
                    q=R.score(ts)
                    if q[0]==7 and q[-1]:
                        opts.setdefault(ts, (path,e,ax,s,p,tuple(map(str,H)),q))
                        v=(q[0],q[2],q[1])
                        if v<best:best=v;print('best',q,flush=True)
                if d+1>=depth:continue
                for s in (-3,-2,-1,Q(-1,2),Q(1,2),1,2,3):
                    t=tuple(sorted(R.shift(G,e,s)))
                    if t not in seen:
                        seen.add(t);todo.append((t,(*path,(e,str(s)))))
        rows=todo
        print('depth',d+1,'next',len(rows),'rank7',len(opts),flush=True)
    data=[dict(transcript=q,terms=[dict(weight=str(w),vectors=f) for w,f in map(R.actual,t)]) for t,q in opts.items()]
    r={'source_sha':h,'initial':X.score(local),'rank7_count':len(data),'results':data}
    Path('packet_7_all_pole1_return_result.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
    print('profiles',sorted(set(tuple(q[-1]) for q in opts.values())),flush=True)
if __name__=='__main__':go()
