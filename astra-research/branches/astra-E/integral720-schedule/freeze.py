#!/usr/bin/env python3
"""Freeze the lowest exact circuit found into a genuine plus/minus executable."""
from pathlib import Path
from itertools import product
import sys,json,random,hashlib

from linear import Tape
from build import HERE,SOURCES,sha
def actual_output(t,sgn):
    T=Tape(t['inputs'])
    index=[0]+[(j+1)*s for j,s in enumerate(sgn)]
    def x(w):return index[abs(w)]*(1 if w>=0 else -1)
    for a,b in t['gates']:index.append(T.add(x(a),x(b)))
    return T.prune([x(w)for w in t['outputs']])


def orientation(t,tries=18):
    """Minimize physical unary negations by changing the stored orientation of wires."""
    n=t['inputs'];g=t['gates'];out=t['outputs'];W=n+len(g)
    q=[(n+1+i,a,b) for i,(a,b) in enumerate(g)]+[(0,w,0)for w in out]
    dep=[[] for _ in range(W+1)]
    for i,cl in enumerate(q):
        for v in set(map(abs,cl)):
            if v>n:dep[v].append(i)
    rng=random.Random(921336+len(g))
    def score(i,sign):
        k,x,y=q[i]
        if not k:return int((1 if x>=0 else -1)*sign[abs(x)]<0)
        return int(sign[k]*sign[abs(x)]*(1 if x>0 else -1)<0 and
                   sign[k]*sign[abs(y)]*(1 if y>0 else -1)<0)
    best=None;bs=0
    for attempt in range(tries):
        s=[1]*(W+1) if best is None else best.copy()
        if attempt:
            for j in rng.sample(range(n+1,W+1),min(W-n,2+attempt)):s[j]*=-1
        status=[score(i,s)for i in range(len(q))]
        total=sum(status); stuck=0
        if best is None or total<bs:best=s.copy();bs=total
        for step in range(1900):
            if total==0:break
            bad=[i for i,x in enumerate(status) if x]
            i=rng.choice(bad)
            cand=[k for k in set(map(abs,q[i])) if k>n]
            if not cand:break
            cand.sort()
            rng.shuffle(cand)
            bestmove=None
            for v in cand:
                s[v]*=-1
                diff=sum(score(j,s)-status[j] for j in dep[v])
                s[v]*=-1
                if bestmove is None or diff<bestmove[0]:bestmove=diff,v
            d,v=bestmove
            if d>0 and rng.random()>.13:
                stuck+=1
                if stuck>120:break
                continue
            stuck=0;s[v]*=-1;total+=d
            for j in dep[v]:status[j]=score(j,s)
            if total<bs:best=s.copy();bs=total
        if bs==0:break
    return best,bs

def executable(t,sgn=None):
    n=t['inputs'];g=t['gates'];o=t['outputs']
    s=[1]*(n+len(g)+1) if sgn is None else sgn
    ref=list(range(n+1));add=[]
    def op(k,a,b):
        add.append((k,a,b));return n+len(add)
    applied=[]
    for j,(a,b) in enumerate(g,n+1):
        ua,ub=ref[abs(a)],ref[abs(b)]
        u=s[j]*s[abs(a)]*(1 if a>0 else -1)
        v=s[j]*s[abs(b)]*(1 if b>0 else -1)
        if u>0 and v>0:w=op('+',ua,ub)
        elif u>0:w=op('-',ua,ub)
        elif v>0:w=op('-',ub,ua)
        else:w=op('-',0,op('+',ua,ub))
        ref.append(w)
    for w in o:
        k=abs(w)
        sign=s[k]*(1 if w>=0 else -1)
        applied.append(ref[k] if sign>0 else op('-',0,ref[k]))
    return dict(inputs=n,gates=add,outputs=applied)


def freeze(t,groups,name,pin):
    allc=[]
    for group in groups:
        P=[]
        for file in group:
            data=json.loads(file.read_text())
            P.append((file,data))
        allc.append(P)
    candidates=[]
    for combo in product(*allc):
        L,R,O=[u['stages'][i] if 'stages' in u else u for i,(f,u) in enumerate(combo)]
        W=actual_output(O,[1 if u*v>0 else -1 for u,v in zip(L['outputs'],R['outputs'])])
        C=sum(len(t['gates'])for t in (L,R,W))
        ini=sum(i<0 for i in W['outputs'])
        candidates.append((C,ini,tuple(f.name for f,_ in combo),L,R,W))
    candidates.sort(key=lambda t:(t[0],t[1],t[2]))
    best=None
    for C,ini,files,L,R,W in candidates:
        if best and C>=best[0]:break
        sx,extra=orientation(W)
        la=executable(dict(L,outputs=list(map(abs,L['outputs']))))
        rb=executable(dict(R,outputs=list(map(abs,R['outputs']))))
        oc=executable(W,sx)
        assert len(oc['gates'])==len(W['gates'])+extra
        tot=sum(len(t['gates'])for t in (la,rb,oc))
        entry=(tot,[la,rb,oc],dict(files=files,output_sign_original=ini,output_sign_physical=extra,unsigned_addition_floor=C))
        if not best or tot<best[0]: best=entry
    ct,(la,rb,oc),detail=best
    detail.update(**pin)
    z=dict(kind='ordinary bilinear 8x12x12 over the integers',retained_scalar_products=t,
           linear_counts=[len(la['gates']),len(rb['gates']),len(oc['gates'])],linear_total=ct,
           detail=detail,stages={'A':la,'B':rb,'out':oc})
    f=HERE/name;obj=json.dumps(z,separators=(',',':'))+'\n';f.write_text(obj)
    print(f.name,hashlib.sha256(obj.encode()).hexdigest(),t,ct,z['linear_counts'],detail,flush=True)
    return z
def main():
    for t in map(int,sys.argv[1:] or [720,735]):
        candidates=[]
        for i in range(3):
            fs=[HERE/f'{m}-{t}.json' for m in ['flat','local-bases','structural','laurent','physical','two-parent']]
            fs += [HERE/f'{m}-{t}-leg{i}.json' for m in ['structural','laurent','physical','two-parent']]
            candidates.append([f for f in fs if f.exists()])
        p=SOURCES[t]
        freeze(t,candidates,f'executable-{t}.json',dict(source_file=p.name,source_sha256=sha(p)))
if __name__=='__main__':main()
