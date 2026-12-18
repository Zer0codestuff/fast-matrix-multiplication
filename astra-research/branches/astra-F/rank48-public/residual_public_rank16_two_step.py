#!/usr/bin/env python3
'''Compose new rational germs from non-base rational points on the four exact local rank16 families.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,time,numpy as np
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_formal_curves import PRIMES,coeff,crt
from residual_public_rank16_verify_rational_curves import ev,rat,verify,evaluate,score
from residual_public_rank16_dyadic_curves import normalize,range_term

def decode(v):return [[[tuple(tuple(map(F,p)) for p in R) for R in f] for f in U] for U in v]
def flat(W):return [q for T in W for f in T for q in f]
def fcoord(i):return (i//24,(i%24)//8,i%8)
def test_at(W,K,H,par,o):
    kp=[q for q in K if q[0]in H and q!=par];kp.append(par)
    C=[]
    for h,k,t in kp:
        C.append([W[h][(k+1)%3][z[(k+1)%3]]*W[h][(k+2)%3][z[(k+2)%3]] if z[k]==t else F(0) for z in product(range(8),repeat=3)])
    D0=[];pp=[]
    for p in PRIMES[:5]:
        if any(q.denominator%p==0 for q in flat(W)):continue
        J0=np.array([[mod(x,p) for x in t] for t in C],dtype=np.int64).T.copy();J=J0.copy();R=np.eye(512,dtype=np.int64)
        q,U,rows=eliminate(J,p,R)
        if q!=len(kp)-1 or U!=list(range(q)):return {'obstacle':'natural chart projection not invertible','rank':q}
        S=[np.array([[[mod(x,p) for x in q] for q in t] for t in W],dtype=np.int64)]
        for d in range(1,o+1):
            b=coeff(S,d,p,True);Z=np.zeros(len(kp),dtype=np.int64)
            if d==1:Z[-1]=1
            x=(R@((-b-J0@Z)%p))%p
            if np.any(x[q:]):return {'obstacle':'modular obstruction','p':p,'order':d}
            Z[:q]=x[:q];S0=np.zeros((16,3,8),dtype=np.int64)
            for k,v in zip(kp,Z):j,m,i=k;S0[j,m,i]=v
            S.append(S0)
        D0.append(np.array([x.reshape(-1) for x in S]));pp.append(p)
    if len(pp)<3:return {'obstacle':'too few CRT primes'}
    try:T=[[crt([x[d,j] for x in D0],pp) for d in range(o+1)] for j in range(384)]
    except ValueError:return {'obstacle':'CRT reconstruction insufficient'}
    for a,b in ((2,2),(3,3),(4,4),(5,5),(6,6)):
        if a+b>o:continue
        U=[rat(x,a,b) for x in T]
        if all(v is not None for v in U):
            Y=[[[U[24*h+8*m+j] for j in range(8)] for m in range(3)] for h in range(16)]
            return {'curves':Y,'degrees':[a,b],'finite_coefficients':len(U)}
    return {'obstacle':'Padé did not fit','max_fits':sum(rat(x,o//2,o//2) is not None for x in T)}

def scan(Z,best,Q,depth=12):
    out=None;closed=0;bad=0;visited=0
    for rc in (0,1):
        NR=normalize(Z,rc);R=[(0,rc)]
        while R:
            r,k=R.pop();visited+=1
            C=[range_term(v,r,k) for v in NR];U=[max(-hi,0) for lo,hi in C];LB=(sum(x>0 for x in U),max(U),sum(U))
            if LB>=best[1:4]:closed+=1;continue
            for r0 in (r,r+(1<<k)):
                if rc and not r0:continue
                x=F(1,r0) if rc else F(r0)
                G=evaluate(Z,x)
                if G:
                    sc=score(G)
                    if sc<best:
                        best=sc;out=[str(x),sc,G];print('TWO-STEP improvement',str(x),sc,flush=True)
            if k>=depth:bad+=1;continue
            R.append((r,k+1));R.append((r+(1<<k),k+1))
    Y=out[2] if out else None
    if Y:
        A=[(F(q),tuple(f)) for q,f in Y]
        assert [sum(q*A[i]*B[j]*C[k] for q,(A,B,C) in A) for i,j,k in product(range(8),repeat=3)]==Q
    return {'best_score':best,'new_best':out,'closed':closed,'pending':bad,'visited':visited}

def main(cap):
    n='4x4x4_48_201';W,C,K=chart(n);Q=list(map(F,json.loads((D/(n+'_residual_8cube.json')).read_text())['residual']))
    A=json.loads((D/(n+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(n+'_public_rank16_verified_rational_curves_20.json')).read_text())
    D0=json.loads((D/'public_rank16_rational_local_tangent_support.json').read_text());S=next(q['spaces'] for q in D0 if q['name']==n)
    N=[tuple(x['parameters'][0]) for x in S];pars=list(map(fcoord,[26,4,1,52]));best=(16,16,2,32,16,194,4)
    out=[];schemes=set();axis={}
    for z in A:axis.setdefault(tuple(z['direction']),z)
    count=0
    for x in (F(1),F(-1),F(2),F(1,2),F(-2),F(-1,2),F(3),F(1,4)):
        for i,k in enumerate(N):
            if k not in axis:continue
            z=axis[k];Y=decode(z['curves']);Z=[];ok=True
            for t in Y:
                T=[]
                for f in t:
                    W1=[]
                    for p,q in f:
                        v=ev(q,x)
                        if not v:ok=False;break
                        W1.append(ev(p,x)/v)
                    if not ok:break
                    T.append(W1)
                if not ok:break
                Z.append(T)
            if not ok:continue
            tag=tuple(flat(Z))
            if tag in schemes:continue
            schemes.add(tag)
            for j in range(4):
                if j==i:continue
                count+=1
                R=test_at(Z,K,set(S[j]['changed_terms']),pars[j],10)
                if 'curves' not in R:
                    print('axes',i,j,'first',str(x),'unverified',R,flush=True);out.append({'axes':[i,j],'first':str(x),'result':R});continue
                G=R['curves'];eq,dd=verify(G,Q)
                if not eq:print('axes',i,j,'first',str(x),'Padé guess failed polynomial verification',flush=True);continue
                print('VERIFIED two-step curve axes',i,j,'first',str(x),'degree',dd,flush=True)
                val=scan(G,best,Q);best=val['best_score'];print('dyadic scan',val['best_score'],'pending cells',val['pending'],flush=True)
                out.append({'axes':[i,j],'first':str(x),'degrees':R['degrees'],'proof_degree':dd,'scan_result':val,'coefficients':[[[[[str(x0) for x0 in p] for p in y] for y in f] for f in t] for t in G]})
                (D/'public_rank16_two_step_201.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
                if count>=cap:return
    (D/'public_rank16_two_step_201.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 18)
