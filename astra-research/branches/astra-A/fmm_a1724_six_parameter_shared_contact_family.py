"""Combine six disjoint shared-contact transfers; enumerate all exact new finite
literal equal-ray contacts in the six-parameter rational family."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,roots
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor,pairtrim
def add(*C):
 D={}
 for a,z in C:m.add(D,a,z)
 return D
def make():
 _,O=read('FMM-A1457-full-r153-core-variant-0.json')
 _,B=read('FMM-A1538-inner-sequential-v2-3-r153.json')
 Z=json.loads(Path('FMM-A1710-six-glues-exact-normal-form-and-robust-rank-result.json').read_text())['gauges']
 H=[];J=set()
 for j,g in enumerate(Z):
    I,A=g['I'],g['axes']
    assert not J.intersection(I)
    E=[[add((O[I[i]][A[h]],Q(g['scales'][h][i])))for h in range(3)]for i in range(4)]
    x,y,cl=E[0];p,bz,_=E[1];ap,byz,c=E[2];q,z,d=E[3]
    a=add((ap,1),(p,1));b=add((bz,1),(z,1));l=add((cl,1),(c,-1))
    u=next(i for i,T in enumerate(B[132:],132)if m.ray(T[A[0]])==m.ray(a) and m.ray(T[A[1]])==m.ray(b))
    assert u not in J;J.update(I);J.add(u)
    e,f=min(a),min(b)
    W=B[u];s=W[A[0]][e]/a[e]*W[A[1]][f]/b[f];k=add((W[A[2]],s))
    # Entries are projective affine vectors; scalar denominators are restored when evaluating.
    V=[[(x,add((x,1),(p,1),(a,-1))),(y,{}),(cl,{})],
       [(p,a),(bz,{}),(add((cl,1),(d,1)),d)],
       [(ap,{}),(byz,{}),(c,add((l,-1)))],
       [(q,a),(z,{}),(d,{})],
       [(a,{}),(b,{}),(k,add((d,-1)))]]
    H.append(dict(j=j,I=tuple(I)+(u,),axis=A,V=V))
 assert len(J)==30
 return B,H
def eval(B,H,t):
 X=[[V.copy()for V in W]for W in B]
 for g,s in zip(H,t):
    assert s!=-1
    for pos,(i,U) in enumerate(zip(g['I'],g['V'])):
       Y=[add((w,1),(v,s))for w,v in U]
       if pos in (0,1,2):Y[0]=add((Y[0],Q(1)/(1+s)))
       assert all(Y)
       for k,h in enumerate(g['axis']):X[i][h]=Y[k]
 return X
def contact(u,v):
 i,a,b=u;j,c,d=v
 if not b and not d:return
 if not b:
    q=coordinate_target([c,d],a)
    if q is None or not q.get(0):return
    t=q.get(1,Q(0))/q[0]
    if t!=-1:return ('fixed',[(j,t)])
    return
 if not d:return contact(v,u)
 P=pivots([a,b,c,d])
 if len(P)==4:return
 if len(P)==3:
    _,H=dependencies([a,b,c,d]);assert len(H)==1
    e=H[0]
    if not e.get(0)or not e.get(2):return
    s=e.get(1,Q(0))/e[0];t=e.get(3,Q(0))/e[2]
    if -1 in (s,t)or (i==j and s!=t):return
    return ('fixed',sorted(dict(((i,s),(j,t))).items()))
 assert len(P)==2
 x=coordinate_target([c,d],a);y=coordinate_target([c,d],b)
 assert x is not None and y is not None
 w=[x.get(1,Q(0)),y.get(1,Q(0)),x.get(0,Q(0)),y.get(0,Q(0))]
 if i!=j:return ('mobius',[i,j,*w])
 R=roots([(w[0],w[1]-w[2],-w[3])])
 if R is None:return ('same',[])
 return ('self',[(i,s)for s in R if s!=-1 and w[2]+s*w[3]])
def main():
 B,H=make();V=[[(None,T[h],{})for h in range(3)]for T in B]
 for g in H:
    for i,W in zip(g['I'],g['V']):
       for h,(a,b)in zip(g['axis'],W):
          if b and not residue(b,pivots([a])):b={}
          assert a
          V[i][h]=(g['j'],a,b)
 P=[];C=co.Counter()
 for h in range(3):
    for i,j in it.combinations(range(153),2):
       u,v=V[i][h],V[j][h]
       q=contact(u,v)
       if q is None:continue
       typ,T=q
       if typ=='self':
          if not T:continue
          for j0,s in T:P.append(dict(h=h,I=[i,j],kind='fixed',params=[[j0,str(s)]]));C['fixed']+=1
       elif typ=='fixed' and any(s for _,s in T):
          P.append(dict(h=h,I=[i,j],kind=typ,params=[[j,str(s)]for j,s in T]));C[typ]+=1
       elif typ=='mobius':
          P.append(dict(h=h,I=[i,j],kind=typ,params=[*T[:2],*map(str,T[2:])]));C[typ]+=1
       elif typ=='same':C['identical projective trajectory']+=1
 print('new nonzero contacts',dict(C),flush=True)
 for g in P[:32]:print(g,flush=True)
 S0=tensor(B)
 X=eval(B,H,[Q(1),Q(-2),Q(1,2),Q(2),Q(3,2),Q(-3)])
 assert tensor(X)==S0 and m.brent(X)==36**3
 Y=pairtrim(X);assert tensor(Y)==S0
 m.dump_tape('FMM-A1724-six-parameter-composite-r153.json',X,dict(parameters=['1','-2','1/2','2','3/2','-3']))
 R=[]
 for g in P:
    h=g['h'];i,j=g['I'];T=g['params'];w=[Q(0)]*6
    if g['kind']=='fixed':
       for j0,z in T:w[j0]=Q(z)
    else:
       k,n,*Q0=T;c,d,a,b=[Q(x)for x in Q0]
       for s in (Q(1),Q(-2),Q(2),Q(0),Q(3)):
          if not a+b*s:continue
          t=(c+d*s)/(a+b*s)
          if t==-1:continue
          w[k],w[n]=s,t;break
       else:raise AssertionError(T)
    A=eval(B,H,w)
    assert m.ray(A[i][h])==m.ray(A[j][h])
    R.append([i,j,h,list(map(str,w))])
 with Path('FMM-A1724-six-parameter-shared-contact-family-result.json').open('x')as file:json.dump(dict(tally=C,contacts=P,replays=R,width=len(Y),hits=[g['I']for g in H]),file,indent=2)
if __name__=='__main__':main()
