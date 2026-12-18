"""Expand each one-helper repair to arbitrary nonzero rational scalings."""
import json,sys,subprocess
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from slp_tools import *
SCALE0=2
def key(x):
    c=next((v for v in x if v),None)
    return tuple(F(v,c) for v in x) if c else None
def ratio(x,y):
    k=next(i for i,v in enumerate(y) if v)
    return F(x[k],y[k])

def canon(x):
    return NEG(x) if next((a for a in x if a),0)<0 else x
def transformations(a,b):
    if a==b:
        x=tuple(2*y for y in a);yield canon(x),'2',1
    else:
        x=ADD(a,b);yield canon(x),'+',1 if canon(x)==x else -1
        x=SUB(a,b);yield canon(x),'-',1 if canon(x)==x else -1
def run(which,src=None):
    if src is None:src={'L':'sources/201_L.slp','R':'sources/201_R.slp','Pt':'201-Pt.slp'}[which]
    sl=parse(src,16,48);v,go=calc(sl);orig=info(sl)
    V=[canon(tuple(int(SCALE0*a) for a in x)) for x in v]
    assert all(all(F(b,SCALE0)==a or F(-b,SCALE0)==a for a,b in zip(u,z)) for u,z in zip(v,V))
    assert len(set(V))==len(V),len(set(V))
    ids={x:i for i,x in enumerate(V)};N=len(V)
    tar={ids[canon(tuple(int(SCALE0*a) for a in x))] for x in go}
    optional=[i for i in range(16,N) if i not in tar]
    def mixed(a,b):
        yield from transformations(a,b)
        if a==b and all(c%2==0 for c in a):
            z=tuple(x//2 for x in a)
            yield z,'/',1
    A=[];out_ops={};cand={};parallel=defaultdict(list)
    for i,x in enumerate(V):parallel[key(x)].append(i)
    for i,x in enumerate(V):
        for j,y in enumerate(V[:i+1]):
            for z,op,sign in mixed(x,y):
                if z in ids:
                    ii=ids[z]
                    if ii!=i and ii!=j:A.append((i,j,ii));out_ops[i,j,ii]=(op,sign)
                elif any(z):
                    dic=cand.setdefault(z,{})
                    dic[i,j,N]=op,sign
    for group in parallel.values():
        for i in group:
            for j in group:
                if i!=j:
                    A.append((i,i,j));out_ops[i,i,j]=(ratio(V[j],V[i]),1)
    candidates=[]
    for z,bld in cand.items():
        out={}
        for i,u in enumerate(V):
            for x,op,sign in mixed(z,u):
                if x in ids and ids[x]!=i and ids[x]>=16:
                    out[N,i,ids[x]]=op,sign
        for op,vec in (('2',tuple(2*x for x in z)),('/',tuple(F(x,2) for x in z))):
            if vec in ids and ids[vec]>=16:out[N,N,ids[vec]]=(op,1)
        for i in parallel.get(key(z),[]):
            bld[i,i,N]=(ratio(z,V[i]),1)
            if i>=16:out[N,N,i]=(ratio(V[i],z),1)
        if out:candidates.append((z,bld,out))
    buf=[f'{N} {len(optional)} {len(tar)} {len(candidates)} 16',' '.join(map(str,optional)),' '.join(map(str,sorted(tar))),str(len(A))]
    buf.extend(' '.join(map(str,x)) for x in A)
    for z,bld,out in candidates:
        buf.append(f'{len(bld)} {len(out)}')
        buf.extend(' '.join(map(str,x)) for x in bld)
        buf.extend(' '.join(map(str,x)) for x in out)
    rs=subprocess.run(['./repair_helpers.run'],input='\n'.join(buf)+'\n',stdout=subprocess.PIPE,text=True,check=True)
    lines=rs.stdout.splitlines();hdr=lines[0].split()
    out=dict(phase=which,source=src,baseline_ops=orig,mandatory_outputs=len(tar- set(range(16))),pool=len(candidates),
             result=hdr[0],machine_counts=list(map(int,hdr[1:])))
    if hdr[0]=='SOL':
        index=int(hdr[1]);WV=V if index<0 else V+[candidates[index][0]]
        ops=dict(out_ops)
        if index>=0:ops.update(candidates[index][1]);ops.update(candidates[index][2])
        nv=[('in',i,0) for i in range(16)];birth={i:i for i in range(16)}
        for i,j,z in (tuple(map(int,t.split())) for t in lines[1:]):
            op,s=ops[i,j,z]
            if isinstance(op,F) or op in ('/','2'):
                nv.append(('sca',birth[i],op if isinstance(op,F) else F(1,2) if op=='/' else F(2)))
            else:nv.append(('add',(birth[i],F(s)),(birth[j],F(s if op=='+' else -s))))
            birth[z]=len(nv)-1
        outs=[(birth[ids[canon(tuple(int(SCALE0*a) for a in x))]],F(1 if canon(x)==x else -1)) for x in go]
        ns=dict(nin=16,nodes=nv,outputs=outs)
        assert calc(ns)[1]==go
        out['found_ops']=info(ns)
        assert sum(info(ns).values())<sum(orig.values())
        Path('repair-general-'+which+'.slp').write_text(fmt(ns))
    Path('repair-general-result-'+which+'.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
if __name__=='__main__':
    for which in sys.argv[1:] or ['L','R','Pt']:run(which)
