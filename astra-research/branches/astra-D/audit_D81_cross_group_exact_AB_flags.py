"""Globally exact paired A/B width/gauge optimizer at one fixed p7 cross-group transfer and width profile."""
import time,sys,subprocess,json
from collections import Counter
from sympy import Matrix
from audit_D79_integral_cross_group_price import D,E,J,S,Q,r,At,High,T,C,base,closure,loop,shape
from audit_D38_multilevel_outer_flags import flags
from audit_D69_integral_compact_channel_factorization import basis
from audit_D65_joint_all_axes_coordinate_descent import prices

def raw(h):
    return [Matrix(Q[e],Q[(e+1)%3],lambda a,b:T[h][e].get((a,b),0))for e in range(3)]

def prepare(news=True,integer=True):
    X=[]
    for g,(i,j) in enumerate(J['groups']):
        _,B0,C0=raw(i);_,B1,C1=raw(j);A=At[g];k=S['new_ranks'][g] if news else 0
        L=[B0,B1];R=[C0,C1]
        if k:
            P,R0=basis(High[g]);assert P.cols==k
            for z in range(k):
                L.append(Matrix(4,r,lambda i,j:P[i*r+j,z]));R.append(Matrix(r,2,lambda i,j:R0[z,2*i+j]))
        X.append((A,Matrix.hstack(*L),Matrix.vstack(*R)))
    F=[]
    for j in [0,1]:
        f,meta=flags(X,j,tuple(range(1,Q[j])),unit_primes=() if integer else None);Y=[]
        for m,G in f:
            z=tuple(next((q for q,w in enumerate(m)if not (w>>i&1)),Q[j]-1)for i in range(len(X)))
            if integer:assert abs(Matrix(G).det())==1 and all(v.q==1 for v in Matrix(G))
            Y.append((z,G))
        F.append(Y);print('axis',j,integer,meta,'Pareto',len(Y),flush=True)
    return X,F

def verify(X,G,W):
    I=[Matrix(g).inv()for g in G];A,B=map(Matrix,G);out=[]
    for a,b,c in X:
        a=I[0]*a*B;c=c*A;b=I[1]*b
        x=min(max(W[0][i]for i in range(2)if any(a[i,:])),max(W[0][i]for i in range(2)if any(c[:,i])))
        y=min(max(W[1][i]for i in range(4)if any(a[:,i])),max(W[1][i]for i in range(4)if any(b[i,:])))
        out.append((x,y))
    return out

def intprices():
    Z=loop(loop(base,False)[0],True)[0]
    for name in ('audit_D59_integral_joint_ragged_result.json','audit_D60_integral_group_p4_budget_result.json','audit_D79_integral_cross_group_price_result.json'):
      for z in json.loads((D/name).read_text())['cases']:q=tuple(z['shape']);Z[q]=min(Z[q],z['rank'])
    for W in json.loads((D/'audit_D62_price_strong_p7_flags_result.json').read_text())['results']:
      if W['ring']=='Z':
        for z in W['cases']:q=tuple(z['shape']);Z[q]=min(Z[q],z['rank'])
    return closure(Z)

def best(A,B,n,q,h,X,V,P,integer):
    assert n==7*q+5*h;rows=[];cols=[];t=time.time()
    hv=[2*q+h*v for v in S['new_ranks']];GL2,GL4=V
    for s in range(1,A//2+1):
        for m,gm in GL2:
            w0=[A-s,s];k=[w0[v]for v in m]
            F=[[P[shape((a,b,c))]for b in range(1,B+1)]for a,c in zip(k,hv,strict=True)]
            rows.append(' '.join(map(str,(B,4,23,len(GL4),*(v for V0 in F for v in V0),*(v for m,g in GL4 for v in m)))))
            cols.append((k,w0,gm,F))
    Rs=subprocess.check_output([D/'audit_D43_exact_axis_budget_dp.run'],input='\n'.join(rows)+'\n',text=True).splitlines();w,j=min((tuple(map(int,x.split())),j)for j,x in enumerate(Rs));rank,i4,*w4=w
    k,w2,g2,F=cols[j];m4,g4=GL4[i4];z4=[w4[i]for i in m4];assert rank==sum(v[w-1]for v,w in zip(F,z4,strict=True))
    G=[g2,g4];W=[w2,w4,[q+h]*5+[q]*2];U=verify(X,G,W);assert U==list(zip(k,z4,strict=True));L=Counter((a,b,c)for (a,b),c in zip(U,hv,strict=True));
    O=dict(shape=shape((A,B,n)),orientation=[A,B,n],q=[q,h],rank=rank,ring='Z'if integer else'Q',base_closed=P[shape((A,B,n))],p7_det=str(C.det()),p7_gauge=[[str(v)for v in s]for s in C.tolist()],gauges=G,partitions=W,high_ranks=S['new_ranks'],leaves=[(k,v,P[shape(k)])for k,v in sorted(L.items())],N_p2=len(GL2),N_p4=len(GL4),tested_exact_p4_budget_subproblems=len(cols)*len(GL4),seconds=time.time()-t)
    print(O,flush=True);return O

if __name__=='__main__':
    integer=sys.argv[1]=='Z';P=intprices() if integer else prices;X,F=prepare(True,integer);out=[]
    for spec in sys.argv[2:]:
        a,b,n=map(int,spec.split(','))
        for h in range(1,(n-7)//5+1):
            if (n-5*h)%7==0:
                q=(n-5*h)//7;out.append(best(a,b,n,q,h,X,F,P,integer));(D/f'audit_D81_cross_group_exact_AB_flags_{sys.argv[1]}_result.json').write_text(json.dumps(out,indent=2)+'\n')
