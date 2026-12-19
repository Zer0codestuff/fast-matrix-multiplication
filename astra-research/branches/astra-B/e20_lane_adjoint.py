"""Fuse middle-layer product weights with the exact d13 E20 adjoint."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import json,random,sys
from e12_circuit import circuit,Tape
from splice_e20_d13 import trace_map

def synth(C,out,W,mode,zero_outputs=()):
    """Propagate a factored rational channel through a reverse node if that is cheaper."""
    A=Tape(len(W));z=A.zero;M=[None]*len(C.code)
    def inc(i,q,v):
        if not i or not v.x:return
        j=abs(i);T=M[j]
        if T is None:T={};M[j]=T
        T[q]=T.get(q,z)+(v if i>0 else -v)
    for r,(i,q) in enumerate(zip(out,W,strict=True)):
        inc(i,abs(q),A.atom(r)*(1 if q>0 else -1))
    def score(p):return (max(p.numerator,p.denominator),p.numerator+p.denominator,p)
    for i in range(len(C.code)-1,C.n,-1):
        m=M[i]
        if m is None:continue
        L=[(q,v) for q,v in m.items() if v.x]
        if not L:continue
        h=F(1)
        if mode=='one':
            if len(L)==1:h=L[0][0]
        elif mode=='small':
            if 1 not in m:h=min((q for q,v in L),key=score)
        elif mode=='max':
            if 1 not in m:h=max((q for q,v in L),key=score)
        elif mode=='always':
            h=min((q for q,v in L),key=score)
        elif mode=='target':
            k,x,y=C.code[i]
            if k=='S' and 1/y in dict(L):h=1/y
            elif 1 not in m:h=min((q for q,v in L),key=score)
        else:raise ValueError(mode)
        v=sum(v*(q/h) for q,v in L)
        k,x,y=C.code[i]
        if k=='A':
            inc(x,h,v);inc(y,h,v)
        else:inc(x,h*y,v)
    R=[]
    for i in range(1,C.n+1):
        m=M[i]
        if m is None:
            assert i-1 in zero_outputs,(i-1,zero_outputs);R.append(z.x);continue
        assert i-1 not in zero_outputs,(i-1,zero_outputs)
        R.append(sum(v*q for q,v in m.items()).x)
    return A,R

def load_manifest(name):
 D=json.loads(Path(name).read_text());shape,T,out,W,*_=circuit(13,variant='e20')
 assert D['format']==shape and D['rank']==len(W)
 X=[];O=[];R=[];AA=SS=0
 for p,(c,slot,tag) in enumerate(zip(T,D['slots'],D['choices'],strict=True)):
    opt=next(q for q in reversed(slot['gauge_options']) if q['tag']==tag)
    Z,oo,g=trace_map(slot,opt,c.n,shape[0]);X.append(Z);O.append(oo)
    R.append([F(a)/h for a,h in zip(D['reference_ratios'][p],g,strict=True)])
    if p<2:AA+=opt['additions'];SS+=opt['scalars']
 V=[w*a*b*c for w,a,b,c in zip(W,*R,strict=True)]
 return D,shape,X,O,V,AA+SS

def run(name):
 D,shape,X,O,V,base=load_manifest(name);QQ={}
 for mode in ('one','small','max','always','target'):
    A,OO=synth(X[2],O[2],V,mode);_,P=A.live(OO);t=base+sum(P.values())
    QQ[mode]=dict(cost=t,output_add_sub=P['A'],output_scalars=P['S'])
    print(mode,QQ[mode],flush=True)
 x=min(QQ,key=lambda x:QQ[x]['cost']);A,OO=synth(X[2],O[2],V,x)
 g=random.Random(63113);L=X[2].live(O[2])[0]
 for it in range(3):
    i0=[[F(g.randint(-5,5),g.randint(1,7)) for _ in range(c.n)] for c in X[:2]]
    med=[a*b for a,b in zip(X[0].evaluate(i0[0],O[0]),X[1].evaluate(i0[1],O[1]),strict=True)]
    A0,B,C=shape;ref=[sum(i0[0][i*B+j]*i0[1][j*C+k] for j in range(B)) for k in range(C) for i in range(A0)]
    assert A.evaluate(med,OO)==ref
    assert X[2].transpose([u*w for u,w in zip(med,V,strict=True)],O[2],L)==ref
 data=dict(best=x,linear=QQ[x]['cost'],shape=shape,products=D['rank'],modes=QQ,dense_output_checks=3*shape[0]*shape[2],certificate=name)
 print(data,flush=True)
 p=Path(Path(name).stem+'-LANE-ADJOINT.json');p.write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
