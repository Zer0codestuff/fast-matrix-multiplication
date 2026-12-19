#!/usr/bin/env python3
"""Replay integer identities, projective orbit counts, and symmetry witnesses. Standard library only."""
import argparse, collections, hashlib, json
from pathlib import Path
from math import gcd
from functools import reduce

HERE=Path(__file__).resolve().parent
DEFAULT=HERE.parent/"astra-A"/"FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json"
SHA="3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef"

def line(x):
    first=next(v for v in x if v)
    g=reduce(gcd,x)
    if first<0: g=-g
    return tuple(v//g for v in x)
def mat(v,a,b):
    return [v[t*b:(t+1)*b] for t in range(a)]
def flatten(v):
    return tuple(t for a in v for t in a)
def support(x):return sum(1<<j for j,z in enumerate(x) if z)
def rref(rows):
    # Primitive, sign-canonical integer Gauss-Jordan without fractions.
    rows=[list(r) for r in rows if any(r)]
    if not rows:return ()
    i=0
    for j in range(len(rows[0])):
        k=next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if k is None:continue
        rows[i],rows[k]=rows[k],rows[i]
        p=rows[i]
        for k,r in enumerate(rows):
            if k!=i and r[j]:
                t=[p[j]*v-r[j]*w for v,w in zip(r,p)]
                rows[k]=list(line(t)) if any(t) else t
        i+=1
        if i==len(rows):break
    return tuple(line(z) for z in rows[:i])
def rotate_line(u,v,w,a,b,c,k=1):
    uu=mat(u,a,b); vv=mat(v,b,c)
    return (line(flatten([r[-k:]+r[:-k] for r in uu])),line(flatten(vv[-k:]+vv[:-k])),w)
def mod2_line(x):return tuple(t%2 for t in x)
def axis(d,axis):
    a,b,c=(d["n"][(axis+i)%3] for i in range(3))
    u,v,w=(d["uvw"[(axis+i)%3]] for i in range(3))
    T=[(line(x),line(y),line(z)) for x,y,z in zip(u,v,w)]
    assert len(set(T))==len(T)
    S=set(T); R=len(T)
    # Exact one-step cyclic translation and closure, over Q.
    shift={rotate_line(x,y,z,a,b,c) for x,y,z in S}
    closure={rotate_line(x,y,z,a,b,c,k) for k in range(1,b+1) for x,y,z in S}
    # n-th translate must be identity, including exact projective signs.
    assert {rotate_line(x,y,z,a,b,c,b) for x,y,z in S}==S
    broken=len(S-shift)
    assert len(closure)>=a*b*c and (b-1)*broken>=a*b*c-R
    us=[mat(x,a,b) for x in u]; vs=[list(zip(*mat(y,b,c))) for y in v]
    um=[reduce(int.__or__,map(support,m)) for m in us]
    vm=[reduce(int.__or__,map(support,m)) for m in vs]
    def singleton(f):
        K=[f(z) for z in w]
        C=collections.Counter(K)
        return [i for i,z in enumerate(K) if C[z]==1]
    sel=singleton(mod2_line)
    U1=[{z.bit_length()-1 for row in rr if (z:=support(row)).bit_count()==1} for rr in us]
    V1=[{z.bit_length()-1 for row in rr if (z:=support(row)).bit_count()==1} for rr in vs]
    off={(i,j):sum(i in U1[h] or j in V1[h] for h in sel) for i in range(b) for j in range(b) if i!=j}
    assert min(off.values())>0
    # In characteristic !=2, every moved term under a sign cut is counted exactly.
    tab=[]
    for h in range(1,1<<(b-1)):
        dsgn=[(-1 if h>>j&1 else 1) for j in range(b)]
        moved=0
        for X,Y,Z in T:
            x=line(tuple(t*dsgn[k%b] for k,t in enumerate(X)))
            y=line(tuple(t*dsgn[k//c] for k,t in enumerate(Y)))
            moved+=((x,y,Z) not in S)
        tab.append((moved,h))
    # In characteristic 2, ternary public vectors are support vectors. A diagonal
    # reweighting can send one to another only when it fixes it projectively.
    cuts2=[(sum(any(z&h and z&~h for z in (x,y)) for x,y in zip(um,vm)),h) for h in range(1,1<<(b-1))]
    # Over Q, each candidate image must share W and the column space of its U
    # matrix and row space of its V. Singleton combinations force both factors fixed.
    keys=[(line(z),rref(list(zip(*ur))),rref(list(zip(*vc)))) for ur,vc,z in zip(us,vs,w)]
    cnt=collections.Counter(keys); selq=[h for h,z in enumerate(keys) if cnt[z]==1]
    def units(rows):
        # A pivot in RREF gives a coordinate unit in the span iff that pivot
        # row has no other nonzero coordinate.
        return {s.bit_length()-1 for row in rref(rows) if (s:=support(row)).bit_count()==1}
    uq=list(map(units,us)); vq=list(map(units,vs))
    qoff={(i,j):sum(i in uq[h] or j in vq[h] for h in selq) for i in range(b) for j in range(b) if i!=j}
    return {"role_order":"".join("ABC"[(axis+i)%3] for i in range(3)), "shape":[a,b,c],
            "cyclic":{"order":b,"displaced":broken,"completed_lines":len(closure),
                      "universal_displacement_lower_bound":(a*b*c-R+b-2)//(b-1)},
            "all_fields":{"singleton_output_by_support":len(sel),"nondiagonal_displacement_lower_bound":min(off.values())},
            "characteristic_zero":{"singleton_output_and_row_column_spaces":len(selq),
                        "nondiagonal_displacement_lower_bound":min(qoff.values())},
            "diagonal_exact":{"odd_or_zero_characteristic_min_displaced":min(tab)[0], "mask_witness":min(tab)[1],
                "characteristic_two_extension_min_displaced":min(cuts2)[0],"char2_mask_witness":min(cuts2)[1]}}
def check_tensor(d):
    a,b,c=d["n"]
    assert d["n"]==[7,7,9] and d["m"]==313 and all(len(d[x])==313 for x in "uvw")
    v=collections.Counter()
    for x,y,z in zip(d["u"],d["v"],d["w"]):
        assert tuple(map(len,(x,y,z)))==(a*b,b*c,c*a)
        assert all(t in (-1,0,1) for row in (x,y,z) for t in row)
        for i,s in enumerate(x):
            if s:
                for j,t in enumerate(y):
                    if t:
                        for k,h in enumerate(z):
                            if h:v[i,j,k]+=s*t*h
    assert {k:h for k,h in v.items() if h}=={(i*b+j,j*c+k,k*a+i):1 for i in range(a) for j in range(b) for k in range(c)}
    return a*a*b*b*c*c
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--source",type=Path,default=DEFAULT)
    args=p.parse_args()
    buf=args.source.read_bytes(); assert hashlib.sha256(buf).hexdigest()==SHA
    src=json.loads(buf)
    print(json.dumps({"input_sha256":SHA,"rank":313,"brent_equations":check_tensor(src),"audits":[axis(src,i) for i in range(3)]},indent=2))
if __name__=="__main__":main()
