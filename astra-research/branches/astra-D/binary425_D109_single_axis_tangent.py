"""Exact rectangular MM only: reduce 33 terms by one-axis coefficient updates and one dropped slot."""
from pathlib import Path
from collections import Counter
import argparse, itertools, json, subprocess, time
D=(8,10,20)
def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x^=y
def triple(t):
    return sum(1<<((i*D[1]+j)*D[2]+k) for i in bits(t[0]) for j in bits(t[1]) for k in bits(t[2]))
def calc(T):
    z=0
    for t in T:z^=triple(t)
    return z
target=sum(1<<(((i*2+j)*D[1]+j*5+k)*D[2]+k*4+i) for i in range(4) for j in range(2) for k in range(5))
def solve_lin(cols,y):
    base={};ker=[]
    for j,c in enumerate(cols):
        src=1<<j
        while c:
            d=c.bit_length()-1;q=base.get(d)
            if q is None:base[d]=(c,src);break
            c^=q[0];src^=q[1]
        else:ker.append(src)
    src=0
    while y:
        d=y.bit_length()-1;q=base.get(d)
        if q is None:return None,ker,len(base)
        y^=q[0];src^=q[1]
    return src,ker,len(base)
def update(t,mode,v):
    tx=list(t);tx[mode]^=v;return tuple(tx)
def sat_for(T,kill,prefix,lim,lock=None,replacement=None,free_lock_axis=None):
    excluded={k for k in (kill,lock) if k is not None}
    A=[(q,a,i) for q in range(len(T)) if q not in excluded for a,d in enumerate(D) for i in range(d)]
    Afig=list(T)
    if lock is not None:
        Afig[lock]=tuple(replacement)
        if free_lock_axis is not None:A.extend((lock,free_lock_axis,i) for i in range(D[free_lock_axis]))
    col=[triple(update(Afig[q],a,Afig[q][a]^(1<<i))) for q,a,i in A]
    rhs=calc(T)^target if kill is None else triple(T[kill])
    if lock is not None:rhs^=triple(T[lock])^triple(replacement)
    p,K,rank=solve_lin(col,rhs)
    info={'kill':kill,'linear_span_solvable':p is not None,'tangent_rank':rank,'nullity':len(K)}
    if p is None:return info
    v=len(A)+len(K);C=[];X=[];tags={}
    for j,(q,a,i) in enumerate(A,1):
        if (q,a) not in tags:v+=1;tags[q,a]=v
        C.append([-j,tags[q,a]])
    for q in range(len(T)):
        if q in excluded:continue
        for a,b in itertools.combinations(range(3),2):C.append([-tags[q,a],-tags[q,b]])
    dep=[[]for j in A]
    for i,c in enumerate(K,len(A)+1):
        for j in bits(c):dep[j].append(i)
    for j,z in enumerate(dep,1):
        if not z:C.append([j if p>>(j-1)&1 else -j])
        else:X.append([j if p>>(j-1)&1 else -j]+z)
    fn=Path(prefix+'.xcnf');S=Path(prefix+'.solver.log')
    with fn.open('w') as f:
        print('p cnf',v,len(C)+len(X),file=f)
        for c in C:print(*c,0,file=f)
        for c in X:print('x'+str(c[0]),*c[1:],0,file=f)
    with S.open('w') as f:
        try:r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),str(fn)],stdout=f,stderr=f,timeout=lim+5).returncode
        except subprocess.TimeoutExpired:r=0
    info['status']=r
    if r!=10:return info
    model={int(x) for l in S.read_text().splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
    out=list(T);modes={}
    if lock is not None:out[lock]=tuple(replacement)
    for j,(q,a,i) in enumerate(A,1):
        if j in model:
            if q not in modes:modes[q]=a
            assert modes[q]==a
            out[q]=update(out[q],a,1<<i)
    if kill is not None:out.pop(kill)
    out=[t for t in out if all(t)]
    assert calc(out)==target and len(out)<=32
    info.update({'rank':len(out),'terms':out,'changed':len(modes)})
    return info
def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--limit',type=float,default=3);p.add_argument('--max-inputs',type=int,default=2);p.add_argument('--linear-only',action='store_true');a=p.parse_args()
    J=json.loads(a.input.read_bytes());R=[]
    for e,record in enumerate(J['pool'][:a.max_inputs]):
        T=list(map(tuple,record['terms']));assert calc(T)==target and len(T)==33
        for j,t in enumerate(T):
            z=sat_for(T,j,str(a.output.with_suffix(''))+f'.s{e}',a.limit)
            z['seed']=e;R.append(z);print(z if 'terms' not in z else {k:v for k,v in z.items() if k!='terms'},flush=True)
            a.output.write_text(json.dumps({'shape':[4,2,5],'input':str(a.input),'results':R},indent=2)+'\n')
            if 'terms' in z:return
    print(Counter((z['linear_span_solvable'],z.get('status')) for z in R),flush=True)
if __name__=='__main__':main()
