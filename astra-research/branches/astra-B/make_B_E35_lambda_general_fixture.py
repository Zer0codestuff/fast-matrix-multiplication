"""Deterministic proof endpoints for the generalized λ-only rectangles."""
from pathlib import Path
import json,sys

def run(d,raw,q,w,both=False):
 a=2*d;c=a+1;assert w<=d-2
 labels=[i for i in range(1,d)if i!=3];head=labels[:w];Q=set(head)
 if both:
    assert q>=2 and q<2*d-1
    p=(q-2)//2;assert p>=w;R=set(labels[:p]);U=R|{0};L=R|{d+i for i in U}|{0}
    if len(L)<q:L.add(d+next(i for i in labels if i not in R));assert len(L)==q
    gain=d*q+(2*p+1)*w+2*w*w
 else:
    if q<=w:l=q;p=0;e=0
    elif q<=2*w:l=w;p=q-w;e=0
    else:l=min(d-1,q-w);p=min(l,q-l);e=q-l-p
    R=set(labels[:l]);assert len(R)==l;U=set(labels[:p]);L=R|{d+i for i in U}|({d}if e else set());assert len(L)==q and e in (0,1)
    gain=2*q*w+(w-1)*min(q,2*w)
 S={d+i for i in Q}
 maskL=list(range(c-q,c));maskS=list(range(a-w,a));assert q==len(L)and w==len(S)
 def order(R,n):return sorted(set(range(n))-R)+sorted(R)
 f=f'B-E35-LAMBDA-GENERAL-d{d}-q{q}-w{w}'+('-B'if both else '')
 cover=dict(shape=[a,c,c],A_holes=[],B_holes=[a*c+i for i in maskL]if both else [],C_holes=[i*a+j for i in maskL for j in maskS]);rec=dict(rank=raw-gain,order_short=order(S,a),order_long=order(L,c),bound=gain,theorem='lambda-only-plus-B'if both else 'lambda-only-general')
 Path(f+'-mask-certificate.json').write_text(json.dumps(cover,indent=2)+'\n');Path(f+'-recipe.json').write_text(json.dumps(rec,indent=2)+'\n');return f
if __name__=='__main__':print(run(*map(int,sys.argv[1:5]),both='--B' in sys.argv[5:]))
