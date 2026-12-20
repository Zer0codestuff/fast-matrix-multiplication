"""Exact rational Horn closure in compact coordinates, residual width-five packets."""
import argparse,collections,glob,itertools,json,time
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
deadline=time.monotonic()+a.seconds
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
U=[sp.Matrix(O[k])for k in 'uvw'];B=[];P=[]
for M in U:
    L,J=M[I,:].rref();B.append(tuple(J));P.append(M-M[:,list(J)]*L[:len(J),:])
def compact(S,k):
    Q=P[k][S,:];_,D=Q.rref()
    E=U[k][S,list(B[k])]
    return E,Q[:,list(D)]
def retract(A,Q,S):
    if not S:return A
    X=Q[S,:];Y=A[S,:]
    if X.row_join(Y).rank()!=X.rank():return None
    M=X.gauss_jordan_solve(-Y)[0];M=M.subs({v:0 for v in M.free_symbols})
    T=A+Q*M
    assert not any(T[S,:]);return T
def sector(K,Ao,Cp,Cr,h):
    if not Ao.cols or not K.nullspace():return []
    ann=K.nullspace();L=[]
    for j in ann:
        W=sp.diag(*list(j))*Cp
        L.extend((W.T*Ao).tolist())
    E=sp.Matrix(L);F=[]
    for v in E.nullspace():
        q=Ao*v
        for u in (sp.diag(*list(q))*Cr).T.tolist():F.append(u)
    return F
def rc(S):
    N=[compact(S,k)for k in range(3)];h=len(S);out=[]
    for b,(A0,Q)in enumerate(N):
        if Q.cols!=4:continue
        z=Q.T.nullspace()[0];b0=A0.T*z
        K=sp.zeros(0,h)if any(b0)else z.T
        C0=[];a,c=[k for k in range(3)if k!=b]
        A,QA=N[a];C,QC=N[c]
        RA={};RC={}
        for mask in range(1<<h):
            J=[j for j in range(h)if mask>>j&1];U=[j for j in range(h)if not mask>>j&1]
            X=retract(A,QA,J)
            if X is None:continue
            Y=retract(C,QC,U)
            if Y is not None:C0.append((mask,X,Y))
        cert=[]
        while True:
            d=K.rows;D=[]
            for mask,X,Y in C0:
                D.extend(sector(K,QA,Y,C.row_join(QC),h))
                D.extend(sector(K,QC,X,A.row_join(QA),h))
            if not D:break
            R,J=K.col_join(sp.Matrix(D)).rref();K=R[:len(J),:]
            if K.rows==d:break
            cert.append(dict(rank=K.rows,rows=K.tolist()))
            if any(b0) and K.col_join(z.T).rank()==K.rows:break
        W=bool(any(b0)and K.col_join(z.T).rank()==K.rows)
        out.append(dict(mode=b,relation=list(z),constant=list(b0),valid_splits=len(C0),
                        forced_kernel=K.tolist(),branch_steps=cert,excluded=W))
        if W:return True,out
    return False,out
old=json.load(open('FMM-A928-widthfive-rational-batch-horn.json'))['result']
for R in old['horn_closed'][:8]+old['open'][:4]:
    hit,_=rc(R['helpers']);assert hit==(R in old['horn_closed'])
H={tuple(z['helpers'])for z in old['horn_closed']+old['open']}
M={tuple(z['helpers'])for f in glob.glob('FMM-A931-rational-widthfive-multi-mark-offset*.json')for z in json.load(open(f))if z['evidence']}
D={tuple(z['helpers'])for z in json.load(open('FMM-A933-primitive-helper-packets-and-direct-sums.json'))['results']if z['combined_closed']}
F=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))['open']
out=[]
for d in F:
    S=d['helpers']
    if tuple(S)in H|M|D:continue
    if time.monotonic()>deadline:break
    hit,R=rc(S)
    out.append(dict(helpers=S,profiles=R,closed=hit))
    if hit:print('closed',S,'mode',R[-1]['mode'],'steps',len(R[-1]['branch_steps']),flush=True)
with Path('FMM-A935-widthfive-fast-horn.json').open('x')as file:
    json.dump(out,file,indent=2,default=str);file.write('\n')
print('TOTAL',len(out),sum(d['closed']for d in out),flush=True)
