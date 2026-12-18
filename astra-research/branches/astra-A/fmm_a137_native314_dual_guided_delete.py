"""Grow a mixed-axis deletion neighborhood using exact F3 dual witnesses."""
from fmm_a133_native314_mixed_donor import *
import numpy as np

def left_chart(U):
    Q=[]
    for F0 in U:
       M=np.asarray(F0,dtype=np.int64)%3;n,d=M.shape;B=Span();J=[]
       for j,w in enumerate(M.T):
           if B.add(w):J.append(j)
           if len(J)==n:break
       assert len(J)==n
       P=matinv([list(map(F,r)) for r in M[:,J].tolist()])
       P=np.asarray([[a.numerator*pow(a.denominator,-1,3)%3 for a in b] for b in P],dtype=np.int64)
       assert np.array_equal(M[:,J]@P%3,np.eye(n,dtype=np.int64))
       Q.append((J,P))
    return Q
def solve_here(Y,A,D,V,U):
    E=Trit();L=list(columns(D,V))
    for k,j in L:E.addbasis(j)
    t=Trit.enc((flat(index,D),A[index[0]][index[1]][index[2]]) for index in product(*map(range,D)))
    u=E.reduce(t)
    if not any(u):return True,len(E.R),None,[],None
    w=E.witness(t);assert all(E.dot(w,s)==0 for k,s in L)
    M=np.zeros(prod(D),dtype=np.int64)
    for i,c in E.dec(*w):M[i]=c
    A0=M.reshape(D);K=left_chart(Y)
    W=[]
    for k,(J,P) in enumerate(K):
        Z=np.asarray([u[k] for u in U],dtype=np.int64)%3
        W.append((Z[:,J]@P)%3)
    values=np.zeros((len(U),3),dtype=np.int64)
    for k in range(3):
        F0=np.moveaxis(A0,k,0)
        if k==1:F0=np.swapaxes(F0,1,2)
        i,j=(k+1)%3,(k+2)%3
        z=np.einsum('abc,pb,pc->pa',F0,W[i],W[j],optimize=True)%3
        values[:,k]=np.count_nonzero(z,axis=1)
    return False,len(E.R),list(E.dec(*w)),values.tolist(),[(i,P.tolist()) for i,P in K]
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('source',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--donor-limit',type=int,default=45);p.add_argument('--slots',type=int,default=6)
  a=p.parse_args()
  sh,T=data(a.input);J=json.loads(a.source.read_bytes());U,Q,S=old_terms(T)
  K=J['results'];X=sorted(K,key=lambda q:-F(q['envelope_rank'],prod(q['ambient'])))
  seen=set();W=[]
  for u in [*K[:3],*X]:
     if u['slot'] not in seen:seen.add(u['slot']);W.append(u)
     if len(W)==a.slots:break
  start=time.monotonic();R=[];win=None
  for x in W:
     if time.monotonic()-start>a.seconds:break
     j=x['slot'];I=list(x['donors']);order={i:k for k,(_,_,i) in enumerate(donor_keys(U,S,j))}
     report=dict(slot=j,steps=[]);R.append(report)
     while len(I)<=a.donor_limit and time.monotonic()-start<a.seconds:
        Y,A,D,V=compact_target(T,U,Q,j,I)
        ok,r,dual,z,P=solve_here(Y,A,D,V,U)
        h=dict(slot=j,donors=len(I),ambient=D,rank=r,compatible=ok);report['steps'].append(h)
        if ok:
            b,tags=solve(A,D,V,False,14)
            h['integer_solver']=b['status']
            if b['status']=='sat':win=construct(sh,T,U,Q,Y,j,I,V,b,tags,a.output);h['scheme']=win
            print(h,flush=True)
            break
        assert all(not any(z[i]) for i in I)
        other=[i for i in range(len(T)) if i not in I and i!=j and any(z[i])]
        h['omitted_violators']=len(other)
        if not other:
           h['full_global_dual']=dual;h['projection_chart']=P;h['verified_all_other_slots']=True
           print('GLOBAL',h,flush=True)
           break
        dif=sorted(other,key=lambda i:(order[i]-2*sum(z[i]),-sum(z[i]),i))
        room=a.donor_limit-len(I)
        if not room:break
        d0=dif[:min(room,4)];I.extend(d0);h['new_donors']=d0
        print(h,flush=True)
     report['final_donors']=I
     if win:break
  with a.output.open('x') as q:json.dump(dict(format=sh,rank=len(T),results=R,scheme=win,
      scope='Iteratively grow exact mod3 tangent donor envelope guided by its sparse dual. Non-global rejected prefixes do not bound every deletion.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
