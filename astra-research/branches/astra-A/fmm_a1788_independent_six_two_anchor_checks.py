"""Independent exact replay for the A1787 pair frontier and six physical forms."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,json,collections as co
import sympy as sp
from flint import fmpq_mat
P=((0,3),(1,4),(2,5))
def read(p):return json.loads(Path(p).read_text())
def sparse_to_dense(U):
 V=[Q(0)]*36
 for j,a in U:V[j]=Q(a)
 return V
def rq(V):
 if not V:return 0
 return fmpq_mat([[str(z)for z in U]for U in V]).rref()[1]
def main():
 B=read('FMM-A1538-inner-sequential-v2-3-r153.json')['formula'];H=read('FMM-A1724-six-parameter-shared-contact-family-result.json')['hits']
 S=[[sparse_to_dense(V)for V in W]for W in B]
 slots=[[i for j in I for i in H[j]]for I in P];target=set(sum(slots,[]))
 E=[i for i in range(len(S))if i not in target]
 frame=[];Q0=[]
 for h in range(3):
    R,k=fmpq_mat([[str(z)for z in S[i][h]] for i in sorted(target)]).rref();assert k==18
    D=[[Q(str(z))for z in U]for U in R.tolist()[:k]];pv=[next(j for j,z in enumerate(U)if z)for U in D]
    frame.append(D);data={}
    for i in E:
       U=S[i][h];W=[z-sum(F[j]*U[q]for F,q in zip(D,pv))for j,z in enumerate(U)]
       data[i]=[W[j]for j in range(36)if j not in set(pv)]
    Q0.append(data)
 stop=[]
 for i,j in it.combinations(E,2):
    a=b=0
    for h in range(3):
       p,q=Q0[h][i],Q0[h][j];r=rq([p,q])
       a+=r>int(any(q));b+=r>int(any(p))
    if a<2 and b<2:stop.append([i,j])
 U=read('FMM-A1777-simultaneous-multi-pin-lift-result.json')[0]['cases']
 assert sorted(stop)==sorted(row['I']for row in U)
 tuples=[]
 for row in U:
    J=row['I'];D=row['winner']
    if not D:continue
    for h in range(3):
       for j,v in enumerate(D['read']):
          if v!=h:continue
          assert rq([Q0[h][i]for i in J])>rq([Q0[h][i]for i in J if i!=J[j]])
       V=[S[i][h]for i,v in zip(J,D['kill'])if v==h]
       assert rq([*frame[h],*V])==18+rq(V)
    tuples.append(J)
 P0=read('FMM-A1780-six-minimal-interface-targets-result.json')
 A=[]
 for row in P0:
    i,j=row['I'];k=row['component'];G=slots[k];assert set(row['full_I'])==set([i,j,*G])
    R=[[S[i][h]for i in G]for h in range(3)]
    H=[h for h in range(3) if rq([*R[h],S[i][h],S[j][h]])==9]
    assert len(H)==1;h=H[0]
    h1,h2=(h+1)%3,(h+2)%3
    if rq([*R[h1],S[i][h1]])>6 and rq(R[h1])==6:i,j=j,i
    if rq([*R[h1],S[i][h1]])>rq(R[h1]):i,j=j,i
    assert rq([*R[h1],S[i][h1]])==rq(R[h1]) and rq([*R[h1],S[j][h1]])==rq(R[h1])+1
    assert rq([*R[h2],S[i][h2]])==rq(R[h2])+1 and rq([*R[h2],S[j][h2]])==rq(R[h2])
    q=Q0[h][i];r=Q0[h][j];t=next(v/w for v,w in zip(q,r)if w)
    assert t and all(v==t*w for v,w in zip(q,r))
    a=[w-t*v for w,v in zip(S[i][h],S[j][h])]
    assert any(a) and rq([*R[h],a])==8
    for d in range(3):
       G0=[G+[i,j]]+[X for g,X in enumerate(slots)if g!=k]
       assert rq([S[x][d]for X in G0 for x in X])==sum(rq([S[x][d]for x in X])for X in G0)
    A.append(dict(I=row['I'],ordered=[i,j],axis=h,t=str(t),within_a=[str(v)for v in a]))
 print('pairs',len(E)*(len(E)-1)//2,'stopping',len(stop),'double charge',len(tuples),'exact models',len(A),flush=True)
 with Path('FMM-A1788-independent-six-two-anchor-checks-result.json').open('x')as file:json.dump(dict(stopping=stop,double_charge=tuples,forms=A),file,indent=2)
if __name__=='__main__':main()
