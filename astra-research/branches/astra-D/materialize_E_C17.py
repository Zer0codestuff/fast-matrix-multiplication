"""Generate exact finite E+C combinations; no file changes outside this branch."""
from pathlib import Path
from fractions import Fraction as Q
import math,json,sys,gzip,hashlib
import numpy as np
from audit_E_six_sum import S,T,C,E,D,Cut,axis,coord,mode,tagify
def eval_Q(q,x):
    a=q.numer.evaluate(0,x);b=q.denom.evaluate(0,x)
    v=a/b;return Q(int(v.numerator),int(v.denominator))
def slot(idx,d):
    k,v=divmod(idx,d)
    return (k,v if v<5 else 5 if v==d-1 else v+1)
def combine(A,vals):
    h={}
    for F,q in zip(A,vals,strict=True):
        if q:
            for i,v in F.items():
                k=h.get(i,0)+q*v
                if k:h[i]=k
                else:h.pop(i,None)
    return h
def mk(U,V,W):
    fs=[]
    q=Q(1)
    for X in (U,V,W):
        assert X
        l=math.lcm(*(v.denominator for v in X.values()))
        A=sorted((i,int(l*v)) for i,v in X.items())
        g=math.gcd(*(v for _,v in A))
        fs.append([(i,v//g) for i,v in A])
        q*=Q(g,l)
    return q,fs
def emit(work,d,rem,level):
    step_ids=list(map(int,work.ids));m=d-6
    labels=T.labels(d);keep=set([0,14,15,16,23])
    I={labels[i][2][0]:j for j,i in enumerate(step_ids) if labels[i][:2]==('boundary',(2,)) and labels[i][2][0] in keep}
    assert keep-set(I) in (set(),{0})
    def raw(off,ax):
        p,q=rem[ax],rem[(ax+1)%3];tag=('boundary',(2,),off);F={}
        for i,k in enumerate(p):
            x=slot(k,d)
            for j,l in enumerate(q):
                y=slot(l,d)
                h=S.co(level,ax,tag,x,y)
                if h:
                    w=eval_Q(h,m)
                    if w:F[i*len(q)+j]=w
        return F
    def check_raw(off,F):
        c=Q(1)
        if off not in I:
            assert not all(F)
            return
        for ax,x in enumerate(F):
            num=work.factors[ax][I[off]].ravel()
            ii=np.flatnonzero(num)
            assert set(ii)==set(x)
            h=x[int(ii[0])]/int(num[int(ii[0])])
            assert all(x[int(i)]==h*int(num[int(i)]) for i in ii)
            c*=h
        assert c==work.weights[I[off]],(off,c,work.weights[I[off]])
    raws={off:[raw(off,ax) for ax in range(3)] for off in keep}
    for k,F in raws.items():check_raw(k,F)
    A0,U,Z=raws[0]
    A14,F,X=raws[14]
    A16,H,X1=raws[16]
    A15,G,Y=raws[15]
    A23,J,Y1=raws[23]
    assert X==X1==combine([Y,Z],[1,1]) and Y==Y1
    assert U==combine([F,H],[1,-1])
    v=combine([A15,A23],[1,1])
    assert v==combine([A14,A16],[-1,-2])
    fresh=[
        mk(combine([A14,A16],[-1,-1]), combine([H,F],[1,-2]),X),
        mk(A15,combine([G,J],[1,-1]),Y),
        mk(v,combine([J,U],[1,1]),Y)]
    if Z:fresh.append(mk(combine([v,A0],[1,1]),U,Z))
    assert len(I)-len(fresh)==1
    out_n=work.rank-1
    shape=tuple(map(len,rem));assert work.shape==shape
    p=D/('x'.join(map(str,shape))+f'_m{out_n}_Q_E{level}_C17.txt.gz')
    removed=set(map(int,I.values()))
    with p.open('wb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0,compresslevel=6) as z:
        def line(xx):z.write((' '.join(map(str,xx))+'\n').encode())
        def wr(q,x):
            Q0=[q.numerator,q.denominator]
            for a in x:
                Q0.append(len(a));Q0.extend(v for qa in a for v in qa)
            line(Q0)
        line(['FMMQ1',*shape,out_n])
        for k,q in enumerate(work.weights):
            if k not in removed:
                fp=[w[k].ravel() for w in work.factors]
                wr(q,[[(i,int(w[i])) for i in np.flatnonzero(w)] for w in fp])
        for q,a in fresh:wr(q,a)
    x=hashlib.sha256(gzip.decompress(p.read_bytes())).hexdigest()
    d=dict(file=p.name,rank=out_n,shape=shape,sha256=x,ids=I);print(d,flush=True)
    return d
if __name__=='__main__':
    d=int(sys.argv[1]) if len(sys.argv)>1 else 19;n=2*d
    recipe=next(E.glob(f'{n-5}x{n}x{n}_m*_Q_orbit_transport.recipe.json'))
    r=json.load(recipe.open())
    base=T.construct.square(T.construct.read_lita(T.ROOT/'.local/ref/lita.py'),n)
    work=T.replay.build(base,r)
    Nold=T.construct.square # manifest all outputs have source ID order from replay
    lab=T.labels(d)
    R0=list(range(n))
    for op in r['steps']:
        if 'cut' in op:assert op['cut'][0]==0; R0.pop(op['cut'][1])
    rem=[R0,list(range(n)),list(range(n))]
    A=[emit(work,d,rem,5)]
    tags={tagify(x) for x in C['pivot_tags']}
    piv=[int(x) for x in work.ids if T.symbolic(lab[int(x)],d) in tags]
    assert len(piv)==n
    x=d+(d-1);w,_=work.cut(2,x,'col',piv)
    assert w.rank==work.rank-(2*d+3),(w.rank,work.rank)
    rem[2].pop(x)
    A.append(emit(w,d,rem,6))
    (D/f'materialize_E_C17_d{d}_result.json').write_text(json.dumps(A,indent=2)+'\n')
