#!/usr/bin/env python3
"""Freeze the lowest exact circuit found into a genuine plus/minus executable."""
from pathlib import Path
from itertools import product
import sys,json,random,hashlib
from flat_baseline import actual_output,read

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

def main():
    loc=Path(__file__).resolve().parent
    num=int(sys.argv[1])if len(sys.argv)>1 else 1047
    rows,sha=read(num)
    paths=[loc/f'{m}-{num}-certified.json' for m in ['flat','block','cluster','shear','bank']]
    entries=[(f,json.loads(f.read_text())) for f in paths if f.exists()]
    assert all(x['source_sha']==sha for _,x in entries)
    candidates=[]
    for (lf,lp),(rf,rp),(of,op) in product(entries,repeat=3):
        L=lp['stages']['A'];R=rp['stages']['B'];O=op['stages']['output_logical']
        W=actual_output(O,[1 if u*v>0 else -1 for u,v in zip(L['outputs'],R['outputs'])])
        ct=sum(len(t['gates'])for t in (L,R,W))
        ini=sum(i<0 for i in W['outputs'])
        candidates.append((ct,ini,lf,rf,of,L,R,W))
    candidates.sort(key=lambda t:(t[0],t[1],t[2],t[3],t[4]))
    best=None;details=None
    for lb,ini,lf,rf,of,L,R,W in candidates:
        if best is not None and lb>=best[0]:break
        sx,extra=orientation(W)
        la=executable(dict(L,outputs=list(map(abs,L['outputs']))))
        rb=executable(dict(R,outputs=list(map(abs,R['outputs']))))
        oc=executable(W,sx)
        assert len(oc['gates'])==len(W['gates'])+extra
        c=sum(len(t['gates']) for t in (la,rb,oc))
        if best is None or c<best[0]:
            best=(c,la,rb,oc)
            details=dict(linear_sources=[f.name for f in (lf,rf,of)],
                input_certificate_sha256=[hashlib.sha256(f.read_bytes()).hexdigest() for f in (lf,rf,of)],
                output_sign_original=ini,output_sign_physical=extra,mixed_circuit_unsigned_base=lb)
            print(c,details,flush=True)
    ct,la,rb,oc=best
    details.update(source_file=next(f for i,f in __import__('flat_baseline').DATA.items()if i==num),source_sha256=sha)
    z=dict(kind='ordinary bilinear MM8 over Z; output wire 0 is literal zero',
           retained_scalar_products=336,linear_counts=[len(t['gates'])for t in (la,rb,oc)],linear_total=ct,
           detail=details,stages={'A':la,'B':rb,'out':oc})
    f=loc/f'executable-{num}.json'
    s=json.dumps(z,separators=(',',':'))+'\n';f.write_text(s)
    print(f,hashlib.sha256(s.encode()).hexdigest(),ct,z['linear_counts'])
if __name__=='__main__':main()
