"""Independent global E delta via exact sparse factor-coordinate elimination."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,gzip,math,json,sys
from collections import defaultdict,Counter
D=Path(__file__).resolve().parent
def load(p):
    data=gzip.decompress(Path(p).read_bytes());h,*r=data.splitlines();w=h.split();shape=tuple(map(int,w[1:-1]));assert int(w[-1])==len(r)
    return shape,r,hashlib.sha256(data).hexdigest()
def term(l):
    a=l.split();w=Q(int(a[0]),int(a[1]));r=[];j=2
    for _ in range(3):
        s=int(a[j]);j+=1;r.append(list(zip(map(int,a[j:j+2*s:2]),map(int,a[j+1:j+2*s:2]))));j+=2*s
    assert j==len(a);return w,*r
def pair_key(l):
    a=l.split();j=2;s=int(a[j]);A=a[j+1:j+1+2*s];j+=1+2*s
    j+=1+2*int(a[j]);s=int(a[j]);C=a[j+1:];assert 2*s==len(C)
    return b' '.join(A)+b'|'+b' '.join(C)
def lift(v,B,add=False):
    x=dict(v);co=defaultdict(Q)
    for p,(a,w) in B.items():
        s=x.get(p,0)
        if s:
            for j,u in a.items():
                z=x.get(j,0)-s*u
                if z:x[j]=z
                else:x.pop(j,None)
            for j,u in w.items():co[j]+=s*u
    if not x:return {k:v for k,v in co.items() if v}
    if not add:raise ArithmeticError('V-delta is outside span of removed output vectors')
    p=min(x);z=Q(x[p]);i=len(B)
    new={j:-u/z for j,u in co.items() if u};new[i]=1/z
    B[p]=({k:q/z for k,q in x.items()},new);co[i]=Q(1)
    return {k:v for k,v in co.items() if v and k==i}
def delta(a,b):
    wa,aa,ba,ca=term(a);wb,ab,bb,cb=term(b)
    assert aa==ab and ca==cb
    u={i:wb*x for i,x in bb}
    for i,x in ba:u[i]=u.get(i,Q(0))-wa*x
    return {i:x for i,x in u.items() if x},aa,ca
def verify(P,Q0):
    s0,R,h=load(P);s1,T,h2=load(Q0)
    assert s0==s1 and len(R)>=len(T)+1
    O={}
    for i,r in enumerate(R):
        k=pair_key(r)
        if k in O:raise ArithmeticError('duplicate old pair keys')
        O[k]=(i,r)
    D0=[];current=set();prev=-1
    for t in T:
        i,w=O[pair_key(t)];assert i not in current and i>prev
        current.add(i);prev=i
        if w!=t:D0.append(delta(w,t))
    assert len(current)==len(T)
    drop=[i for i in range(len(R)) if i not in current]
    B={};Rows=[]
    for i in drop:
        w,A,B0,C=term(R[i])
        x={k:-w*a for k,a in B0}
        lift(x,B,True)
        Rows.append((x,A,C))
    H=[(lift(v,B),a,c) for v,a,c in D0+Rows]
    d=[1]*len(B)
    for w,*_ in H:
        for i,k in w.items():d[i]=math.lcm(d[i],k.denominator)
    Z=[defaultdict(int) for _ in B]
    for w,f,g in H:
        for j,k in w.items():
            w0=int(d[j]*k);v=Z[j]
            for i,a in f:
                h0=w0*a
                for l,b in g:v[i,l]+=h0*b
    assert all(not any(a.values()) for a in Z)
    info=dict(shape=s0,old_rank=len(R),new_rank=len(T),old_sha=h,new_sha=h2,removed=len(drop),
        modified_rows=len(D0),V_rank=len(B),pair_coefficients_touched=sum(len(a) for a in Z),violations=0,old_drop_indices=drop)
    return info
if __name__=='__main__':
    Q0=verify(sys.argv[1],sys.argv[2]);print(Q0,flush=True)
    (D/'audit_E27_bulk_pair_drop_result.json').write_text(json.dumps(Q0,indent=2)+'\n')
