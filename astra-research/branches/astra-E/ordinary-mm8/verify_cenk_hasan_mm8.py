#!/usr/bin/env python3
"""Replay Cenk–Hasan §4 eqs. (12), (13), (15) over integers."""
from pathlib import Path
from itertools import product
import json, hashlib, random
from verify_published_mm8 import linear, coefficients, add4, sub4, mul4, dense

def quadrants(v,n):
    h=n//2
    return tuple(tuple(v[(r*h+i)*n+(s*h+j)] for i,j in product(range(h),repeat=2)) for r,s in product(range(2),repeat=2))
def assemble(blocks,n):
    h=n//2
    return tuple(blocks[2*(i//h)+(j//h)][(i%h)*h+j%h] for i,j in product(range(n),repeat=2))
def algorithm(a,b,n,add,sub,mul):
    def plus(u,v):return tuple(add(i,j) for i,j in zip(u,v,strict=True))
    def diff(u,v):return tuple(sub(i,j) for i,j in zip(u,v,strict=True))
    def pack(v,n,right):
        if n==1:return v
        v0,v1,v2,v3=quadrants(v,n)
        f=lambda w:pack(w,n//2,right)
        if right:
            s4=diff(v3,v1);s5=diff(v1,v0)
            q0,q1,q3,q4,q5=f(v0),f(v2),f(s4),f(s5),f(v3)
            q6=diff(q5,q4)
            return q0+q1+diff(q6,q1)+q3+q4+q5+q6
        s3=diff(v0,v2);s4=plus(v2,v3)
        q0,q1,q2,q3,q4=f(v0),f(v1),f(v3),f(s3),f(s4)
        q6=diff(q3,q2)
        return q0+q1+q2+q3+q4+plus(q6,q1)+q6
    def unpack(v,n):
        if n==1:return v
        s=len(v)//7
        p0,p1,p2,p3,p4,p5,p6=(v[i*s:(i+1)*s] for i in range(7))
        r=lambda w:unpack(w,n//2)
        c0=r(plus(p0,p1))
        x=r(diff(p0,p6)); y=r(p3)
        z=plus(x,r(p4))
        c1=plus(z,r(p5))
        c2=plus(x,diff(y,r(p2)))
        c3=plus(z,y)
        return assemble((c0,c1,c2,c3),n)
    l=pack(a,n,False);r=pack(b,n,True)
    return unpack(tuple(mul(i,j) for i,j in zip(l,r,strict=True)),n)

def check(n):
    left=[];right=[];counts=[0,0]
    def a(x,y):counts[0]+=1;return linear(x,y)
    def s(x,y):counts[0]+=1;return linear(x,y,-1)
    def m(x,y):
        i=counts[1];counts[1]+=1;left.append(x);right.append(y);return {i:1}
    src=tuple({i:1} for i in range(n*n))
    out=algorithm(src,src,n,a,s,m)
    rows=[(left[i],right[i],{j:o[i] for j,o in enumerate(out) if i in o}) for i in range(counts[1])]
    checked,bad=coefficients(rows,n);assert not bad,(n,bad)
    assert all(v and set(v.values())<= {-1,1} for t in rows for v in t)
    levels=n.bit_length()-1
    assert counts==[4*7**levels+6**levels//2+2*5**levels-13*n*n//2,7**levels]
    rng=random.Random(222013107+n)
    for _ in range(8):
        A,B=(tuple(tuple(rng.randint(-3,3) for _ in range(4)) for i in range(n*n)) for _ in range(2))
        assert algorithm(A,B,n,add4,sub4,mul4)==dense(A,B,n)
    mutant=[tuple(v.copy() for v in row) for row in rows]
    key=next(iter(mutant[0][1]));mutant[0][1][key]*=-1
    _,wrong=coefficients(mutant,n);assert wrong
    return dict(n=n,integer_coefficients_checked=checked,mismatches=bad,add_sub=counts[0],products=counts[1],M2Z_fixtures=8,mutation_mismatches=wrong)
if __name__=="__main__":
    d={"source":"https://open.metu.edu.tr/bitstream/handle/11511/31534/index.pdf","equations":[12,13,15],
       "runs":[check(n) for n in (2,4,8)]}
    dst=Path(__file__).with_name("cenk_hasan_exact_replay.json")
    dst.write_text(json.dumps(d,indent=2)+"\n")
    print(dst, hashlib.sha256(dst.read_bytes()).hexdigest())
    print(json.dumps(d,separators=(",",":")))
