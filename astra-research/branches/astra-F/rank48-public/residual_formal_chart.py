#!/usr/bin/env python3
"""Exact elimination for a four-variable formal chart of the rank-16 rational residual."""
from residual_linear_curves import *
from collections import defaultdict
Z=(0,)*4
E=list(zip(*([int(i==j) for j in range(4)] for i in range(4))))
def powers(n,d=4):
    if d==1:yield (n,);return
    for i in range(n+1):
        for u in powers(n-i,d-1):yield (i,)+u
def addtuple(a,b):return tuple(x+y for x,y in zip(a,b))
def split(f):
    dd={}
    for i,x in f.items():
        if x:dd.setdefault(i//8,{})[i%8]=x
    return dd
def initialflat(T):
    return {24*i+8*m+j:F(x) for i,t in enumerate(T) for m,f in enumerate(t) for j,x in enumerate(f) if x}
def err_acc(A,B,C,S):
    for k in range(0,48,3):
        if k not in A or k+1 not in B or k+2 not in C:continue
        for i,x in A[k].items():
            for j,y in B[k+1].items():
                q=x*y;l=64*i+8*j
                for h,z in C[k+2].items():
                    r=l+h;v=S.get(r,0)+q*z
                    if v:S[r]=v
                    else:S.pop(r,None)
def order_errors(C,deg):
    Q={u:{} for u in powers(deg)}
    I={d:[(u,C[u]) for u in C if sum(u)==d] for d in range(deg)}
    # All choices for three mode degrees, excluding the unknown linear terms.
    for a in range(deg):
        for b in range(deg):
            c=deg-a-b
            if c<0 or c>=deg:continue
            for u,dt in I[a]:
                for v,et in I[b]:
                    uv=addtuple(u,v)
                    for w,ft in I[c]:
                        err_acc(dt,et,ft,Q[addtuple(uv,w)])
    return Q
def save(p,name,degree,cf,oq,support):
    r={'variant':name,'stopped_degree':degree,'support_history':support,
        'chart':{','.join(map(str,u)):emit(v) for u,v in cf.items()},
        'obstruction':{','.join(map(str,u)):emit(v) for u,v in oq.items() if v}}
    p.write_text(json.dumps(r,separators=(',',':'))+'\n')
def main(name,maxdeg):
    D0,T,V=load(name)
    J=J_of(T);P,K=elim(J,keep=True)
    # P's selected columns yield a unique dependent part, and gluing the
    # directions V onto it uses a transversal to gauge at the initial point.
    N={Z:initialflat(T),**{u:v for u,v in zip(E,V)}}
    C={u:split(v) for u,v in N.items()}
    path=D/(name+'_residual_formal_chart.json')
    support=[]
    for d in range(2,maxdeg+1):
        t=time.monotonic();Q=order_errors(C,d);O={};NN={}
        for u,err in Q.items():
            R,X=push(err,P)
            if R:O[u]=R
            else:
                Y=scaled(X,F(-1));assert lin_apply(J,X)==err
                NN[u]=Y
        s={'degree':d,'monomials':len(Q),'failed_monomials':len(O),
            'obstruction_coefficient_rank':len(elim(list(O.values()))[0]),
            'obstruction_nonzero_entries':sum(len(v) for v in O.values()),
            'total_nonzero_corrections':sum(len(v) for v in NN.values())}
        support.append(s);print(s,'elapsed',round(time.monotonic()-t,3),flush=True)
        if O:
            save(path,name,d,N,O,support);break
        N.update(NN);C.update({u:split(v) for u,v in NN.items()})
        save(path,name,d,N,O,support)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 4)
