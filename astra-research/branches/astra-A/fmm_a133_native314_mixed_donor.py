"""Constructive deletion of one native rank-314 slot via mixed-axis integral donors."""
from fmm_a118_axis_choice import *
from math import sqrt

def old_terms(T):
    U=[];Q=[];S=[]
    for t in T:
       P=list(map(primitive,t));Z=[v[0] for v in P]
       U.append(Z);Q.append(P[0][1]*P[1][1]*P[2][1]);S.append([frozenset(i for i,x in enumerate(z) if x) for z in Z])
    assert all(x.denominator==1 for x in Q)
    return U,Q,S

def isolation(B,D):
    # A coordinate seen in one product and in no donor's pair support gives
    # a deletion obstruction even if every remaining slot varies one axis.
    G=[[0]*x for x in D]
    for i,sp in enumerate(B):
       for d,s in enumerate(sp):
           for j in s:G[d][j]|=1<<i
    W={}
    for i,t in enumerate(B):
        q=1<<i
        for a,b,c in product(*t):
            x,y,z=G[0][a],G[1][b],G[2][c]
            if ((x&y)|(y&z)|(x&z))==q:
               W[i]=[a,b,c];break
    return W

def donor_keys(U,S,j):
    tar=U[j];s=S[j]
    R=[]
    for i,v in enumerate(U):
      if i==j:continue
      Z=S[i];p=[];same=0
      for k in range(3):
         eq=int(tar[k]==v[k]);same+=eq
         H=s[k]&Z[k];o=len(H)
         dot=abs(sum(tar[k][a]*v[k][a] for a in H))
         # Reward signed alignments and clean proportionality, but preserve
         # some overlap donors where signed sums cancel.
         p.append(eq*5+F(2*o+dot,len(s[k])+len(Z[k])))
      r=max(p[a]+p[b] for a,b in combinations(range(3),2))
      R.append((r,same,i))
    return sorted(R,reverse=True)

def compact_target(T,U,Q,i,donors):
    Y,_=mk_compact(T,[i,*donors]);D=list(map(len,Y))
    P=[[coord(Y[k],U[j][k]) for k in range(3)] for j in [i,*donors]]
    assert all(all(all(x.denominator==1 for x in w) for w in t) for t in P)
    V=[[tuple(map(int,x)) for x in v] for v in P]
    a,b,c=V[0];A=[[[int(Q[i])*u*v*w for w in c] for v in b] for u in a]
    return Y,A,D,V[1:]
def check_mod3(A,D,V):
    E=Trit();L=list(columns(D,V))
    for k,j in L:E.addbasis(j)
    t=Trit.enc((flat(index,D),A[index[0]][index[1]][index[2]]) for index in product(*map(range,D)))
    return (not any(E.reduce(t)),len(E.R))
def construct(sh,T,U,Q,Y,i,ids,V,res,tags,out):
    R=[[list(x) for x in v] for v in V]
    for (j,k,p),x in zip(tags,res['witness']):
        if k==res['axis_choices'][j]:R[j][k][p]=int(Q[ids[j]])*V[j][k][p]+x
    E=[tuple(mix(Y[k],t[k]) for k in range(3)) for t in R if all(any(v) for v in t)]
    assert len(E)<=len(ids)
    f=out.with_name(out.stem+'-FULL-scheme.json')
    render(sh,[t for j,t in enumerate(T) if j not in ids and j!=i]+E,f)
    return str(f)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--donors',type=int,default=16);p.add_argument('--seconds',type=int,default=55);p.add_argument('--max-slots',type=int,default=120)
  a=p.parse_args()
  sh,T=data(a.input);D=[sh[k]*sh[(k+1)%3] for k in range(3)]
  U,Q,S=old_terms(T);I=isolation(S,D);print('isolated deletion certificate',len(I),flush=True)
  W=[]
  for j in range(len(T)):
     if j in I:continue
     K=donor_keys(U,S,j)
     # Highest local overlap/contact subject to small compact donor dimension.
     score=sum(z[0] for z in K[:5])-F(sum(len(s) for s in S[j]),12)
     W.append((score,j,[i for _,_,i in K[:a.donors]]))
  W.sort(reverse=True);R=[];Z=[];win=None;start=time.monotonic()
  for _,j,ids in W[:a.max_slots]:
     if time.monotonic()-start>=a.seconds:break
     Y,A,D,V=compact_target(T,U,Q,j,ids)
     ok,r=check_mod3(A,D,V)
     R.append(dict(slot=j,donors=ids,ambient=D,envelope_rank=r,mod3_tangent_member=ok))
     if ok:
        z,_=solve(A,D,V,True,7);R[-1]['one_axis_mod3']=z['status']
        if z['status']=='unsat':
            print(j,ids,D,'full tangent fits; axis choice fails',flush=True)
            continue
        x,tags=solve(A,D,V,False,12)
        R[-1]['one_axis_integer']=x['status']
        print(j,ids,D,z['status'],x['status'],flush=True)
        if x['status']=='sat':
           win=construct(sh,T,U,Q,Y,j,ids,V,x,tags,a.output);R[-1]['scheme']=win;break
     if len(R)%10==0:print('checked slots',len(R),time.monotonic()-start,flush=True)
  with a.output.open('x') as q:json.dump(dict(format=sh,rank=len(T),isolated_slot_certificates=I,checked=len(R),results=R,scheme=win,
     scope='Direct rank-reduction search deleting an old term and repairing by integral correction along one mode in each donor. Local candidate selection is not exhaustive.'),q,indent=2);q.write('\n')
  print(dict(checked=len(R),isolated=len(I),tangent=sum(x['mod3_tangent_member'] for x in R),exact=bool(win)),flush=True)
if __name__=='__main__':main()
