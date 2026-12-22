#!/usr/bin/env python3
"""Independent exact replay for published ordinary 8x8 matrix multiplication compositions."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse, ast, bz2, hashlib, json, math, random, re

def classic(a,b,add,sub,mul):
    del sub
    return tuple(add(mul(a[2*i],b[j]),mul(a[2*i+1],b[2+j])) for i,j in product(range(2),repeat=2))

def strassen(a,b,add,sub,mul):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    p=mul(add(a0,a3),add(b0,b3)); q=mul(add(a2,a3),b0)
    r=mul(a0,sub(b1,b3)); s=mul(a3,sub(b2,b0))
    t=mul(add(a0,a1),b3); u=mul(sub(a2,a0),add(b0,b1))
    v=mul(sub(a1,a3),add(b2,b3))
    return (add(sub(add(p,s),t),v),add(r,t),add(q,s),add(add(sub(p,q),r),u))

def bodrato(a,b,add,sub,mul):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    an=add(a1,a3); bn=add(b1,b3)
    ad=sub(a3,a2); bd=sub(b3,b2)
    s=sub(an,a2); t=sub(bn,b2)
    p1=mul(an,bn); p2=mul(ad,bd); p3=mul(s,t)
    p4=mul(sub(s,a0),b1); p5=mul(a1,b2)
    p6=mul(a2,sub(t,b0)); p7=mul(a0,b0)
    q=add(p3,p5); r=sub(p1,q)
    return (add(p5,p7),sub(sub(q,p2),p4),sub(r,p6),add(r,p2))

kernels={"classical":classic,"strassen":strassen,"bodrato-winograd":bodrato}

def linear(x,y,s=1):
    z=x.copy()
    for i,c in y.items():
        z[i]=z.get(i,0)+s*c
        if not z[i]: del z[i]
    return z

def base(name):
    left=[];right=[]; counts=[0,0]
    def a(x,y): counts[0]+=1; return linear(x,y)
    def s(x,y): counts[0]+=1; return linear(x,y,-1)
    def p(x,y):
        i=len(left); counts[1]+=1;left.append(x);right.append(y);return {i:1}
    src=tuple({i:1} for i in range(4))
    out=kernels[name](src,src,a,s,p)
    rows=[(left[i],right[i],{j:o[i] for j,o in enumerate(out) if i in o}) for i in range(len(left))]
    assert counts==({"classical":[4,8],"strassen":[18,7],"bodrato-winograd":[15,7]}[name])
    return rows,counts

def compose(outer,inner,a,b):
    def lift(x,y):
        z={}
        for i,k in product(x,y):
            r,s=divmod(i,a); u,v=divmod(k,b)
            z[(r*b+u)*(a*b)+s*b+v]=x[i]*y[k]
        return z
    return [tuple(lift(x,y) for x,y in zip(ol,il)) for ol,il in product(outer,inner)]

def expand(names):
    n=1;rows=[({0:1},{0:1},{0:1})]; A=0; M=1
    for name in reversed(names):
        r,(a,m)=base(name)
        rows=compose(r,rows,2,n)
        A=a*n*n+m*A; M*=m; n*=2
    assert len(rows)==M
    return rows,A,M

def coefficients(rows,n,scale=1):
    N=n*n
    values=[0]*(N**3)
    for x,y,z in rows:
        for i,j,k in product(x,y,z):
            values[(i*N+j)*N+k]+=x[i]*y[j]*z[k]
    expect=[0]*(N**3)
    for i,j,k in product(range(n),repeat=3):
        expect[((i*n+j)*N+(j*n+k))*N+(i*n+k)] = scale
    bad=sum(a!=b for a,b in zip(values,expect))
    return N**3,bad

def read_dps_q(path):
    raw=Path(path).read_bytes()
    if raw.startswith(b'BZh'):
        txt=bz2.decompress(raw).decode().split('LRP:=',1)[1]
        matrices=re.findall(r'Matrix\((\d+),\s*(\d+),\s*(\[\[.*?\]\])\)',txt,re.S)
        assert [(int(a),int(b)) for a,b,_ in matrices]==[(48,16),(48,16),(16,48)]
        decoded=[]
        for a,b,literal in matrices:
            literal=re.sub(r'-?\d+/\d+',lambda m:repr(m.group()),literal)
            matrix=[[Fraction(x) for x in row] for row in ast.literal_eval(literal)]
            assert len(matrix)==int(a) and all(len(row)==int(b) for row in matrix)
            decoded.append(matrix)
        U,V,W=decoded
        assert all(q.denominator==1 for M in (U,V) for a in M for q in a)
        # Author Maple input columns are column-major, output rows row-major.
        # Put denominators on the first leg so the verifier clears a single common scale.
        Z=[]
        for i in range(48):
            scale=math.lcm(*(W[j][i].denominator for j in range(16)))
            Z.append(({(j%4)*4+j//4:U[i][j]/scale for j in range(16) if U[i][j]},
                      {(j%4)*4+j//4:int(V[i][j]) for j in range(16) if V[i][j]},
                      {j:int(scale*W[j][i]) for j in range(16) if W[j][i]}))
        return Z,hashlib.sha256(raw).hexdigest()
    lines=raw.decode().splitlines()
    assert lines[0].split()==["FMMQ1","4","4","4","48"] and len(lines)==49
    rows=[]
    for line in lines[1:]:
        data=list(map(int,line.split()))
        w=Fraction(*data[:2]); i=2; factors=[]
        for j in range(3):
            s=data[i];i+=1
            v={data[i+2*t]:data[i+2*t+1] for t in range(s)}
            assert len(v)==s and all(0<=a<16 and b for a,b in v.items())
            i+=2*s
            if j==2: v={(k%4)*4+k//4:c for k,c in v.items()}
            factors.append({a:b*w for a,b in v.items()} if j==0 else v)
        assert i==len(data)
        rows.append(tuple(factors))
    return rows,hashlib.sha256(raw).hexdigest()

def content(row):
    g=math.gcd(*row.values())
    assert g>0
    return g,{k:v//g for k,v in row.items()}

def coefficients_scaled(rows,n):
    entries=[q for fac in rows for row in fac for q in row.values()]
    d=math.lcm(*(Fraction(q).denominator for q in entries))
    scaled=[({i:int(d*c) for i,c in U.items()},V,W) for U,V,W in rows]
    assert all(Fraction(q).denominator==1 for _,V,W in rows for row in (V,W) for q in row.values())
    term_weights=[]; num=[]
    for u,v,w in scaled:
        gu,pu=content(u);gv,pv=content(v);gw,pw=content(w)
        nrm=Fraction(gu*gv*gw,d)
        term_weights.append(nrm)
        num.append((pu,pv,pw))
    D=math.lcm(*(q.denominator for q in term_weights))
    downs=[({i:int(D*r*c) for i,c in u.items()},v,w) for r,(u,v,w) in zip(term_weights,num)]
    checked,bad=coefficients(downs,n,D)
    return {"minimum_common_denominator_of_the_individual_term_tensors":D,
            "non_integral_term_tensors":sum(q.denominator!=1 for q in term_weights),
            "scaled_equations_checked":checked,"mismatches":bad}

def add4(a,b): return tuple(x+y for x,y in zip(a,b))
def sub4(a,b): return tuple(x-y for x,y in zip(a,b))
def mul4(a,b): return tuple(a[2*i]*b[j]+a[2*i+1]*b[2+j] for i,j in product(range(2),repeat=2))
def recurse(a,b,n,levels):
    if n==1: return (mul4(a[0],b[0]),)
    h=n//2
    def split(v): return tuple(tuple(v[(r*h+i)*n+(s*h+j)] for i,j in product(range(h),repeat=2)) for r,s in product(range(2),repeat=2))
    def addv(x,y): return tuple(add4(s,t) for s,t in zip(x,y))
    def subv(x,y): return tuple(sub4(s,t) for s,t in zip(x,y))
    blocks=kernels[levels[0]](split(a),split(b),addv,subv,lambda x,y:recurse(x,y,h,levels[1:]))
    return tuple(blocks[2*(i//h)+(j//h)][(i%h)*h+j%h] for i,j in product(range(n),repeat=2))

def dense(a,b,n):
    out=[]
    for i,j in product(range(n),repeat=2):
        c=(0,0,0,0)
        for k in range(n):c=add4(c,mul4(a[i*n+k],b[k*n+j]))
        out.append(c)
    return tuple(out)

def report(path,dps):
    options=[("classical",)*3,("strassen",)*3,("bodrato-winograd",)*3]
    options.extend(("bodrato-winograd",)*d+("classical",)*(3-d) for d in (1,2))
    rng=random.Random(9203)
    fixtures=[(tuple(tuple(rng.randint(-3,3) for _ in range(4)) for i in range(64)),tuple(tuple(rng.randint(-3,3) for _ in range(4)) for i in range(64))) for j in range(8)]
    details=[]
    for names in options:
        rows,a,m=expand(names); n=8
        checked,bad=coefficients(rows,n)
        assert bad==0 and all(all(v and max(abs(i) for i in v.values())==1 for v in term) for term in rows)
        assert all(recurse(x,y,n,names)==dense(x,y,n) for x,y in fixtures)
        mutated=[tuple(v.copy() for v in t) for t in rows]; key=next(iter(mutated[0][0]));mutated[0][0][key]*=-1
        _,wrong=coefficients(mutated,n);assert wrong
        details.append(dict(recursion=list(names),coefficients_checked=checked,mismatches=bad,
                            additions_subtractions=a,products=m,noncommutative_M2Z_dense_fixtures=len(fixtures),
                            detected_mutant_mismatches=wrong))
    output={"kind":"ordinary exact bilinear, no search","integer_schemes":details}
    if dps:
        q,sha=read_dps_q(dps)
        qa=coefficients_scaled(q,4)
        rhs=compose(base("strassen")[0],q,2,4)
        qb=coefficients_scaled(rhs,8)
        assert qa["mismatches"]==qb["mismatches"]==0, (qa,qb)
        output["published_dyadic_48_tensor_and_ordinary_composition"]={"source_sha256":sha,"rank4":48,"rank8":336,"rank4_check":qa,"rank8_check":qb}
    path.write_text(json.dumps(output,indent=2)+"\n")
    print(path,hashlib.sha256(path.read_bytes()).hexdigest())
    print(json.dumps(output,separators=(",",":")))

if __name__=="__main__":
    arg=argparse.ArgumentParser()
    arg.add_argument("--out",type=Path,default=Path(__file__).with_name("published_mm8_replay.json"))
    arg.add_argument("--published-dyadic4",type=Path)
    a=arg.parse_args();report(a.out,a.published_dyadic4)
