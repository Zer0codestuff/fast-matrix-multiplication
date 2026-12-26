#!/usr/bin/env python3
"""Exact whole-block homogeneous transfer, affine grouped Schur selection,
sparse selected-label compiler. Standard library and replay.py field helpers.
Gaussian preimages and simple polynomial products here, not asymptotic timings.
"""
import replay as R
from collections import defaultdict
import itertools,random,json,math
def plus(F,a,b):return [F.add[x][y]for x,y in zip(a,b)]
def scale(F,a,c):return [F.mul[x][c] for x in a]
def monomial(d,j):return [int(i==j)for i in range(d+1)]
def prod(F,polys):
 p=[1]
 for f in polys:p=F.poly(p,f)
 return p
def linear(F,a):return [1,0]if a==F.q else[F.neg[a],1]
def powers(F,A,v,n):
 out=[]
 for _ in range(n):out.append(v);v=F.mv(A,v)
 return out
def lincomb(F,cols,c,n):return F.lin(cols,c,n)
def solve(F,A,b):
 # canonical linear right inverse on image (free variables zero), true actual base field.
 n=len(A[0]);rr,p=F.rref([row+[z]for row,z in zip(A,b)])
 if n in p:return None
 x=[0]*n
 for i,j in enumerate(p):x[j]=rr[i][-1]
 assert F.mv(A,x)==b
 return x
class Module:
 def __init__(self,F,blocks,k):
  self.F,self.blocks,self.k=F,blocks,k
  self.offsets=[];self.lengths=[0]*k;self.dim=0;self.gen=[]
  for g,ty,A,orig in blocks:
   self.offsets.append(self.dim);self.dim+=len(A);self.lengths[g]+=len(A)
  self.gen=[[0]*self.dim for _ in range(k)]
  for (g,ty,A,orig),off in zip(blocks,self.offsets):self.gen[g][off]=1
 def ev(self,p,v):
  out=[];d=len(p)-1;F=self.F
  for (g,ty,A,orig),off in zip(self.blocks,self.offsets):
   z=v[off:off+len(A)];bank=powers(F,A,z,d+1)
   out+=lincomb(F,bank,p if ty=='F'else p[::-1],len(A))
  return out
 def pre(self,a,v):
  out=[];F=self.F
  for (g,ty,A,orig),off in zip(self.blocks,self.offsets):
   I=R.eye(len(A))
   if ty=='F':L=I if a==F.q else F.sub(A,F.scale(I,a))
   else:L=A if a==F.q else F.sub(I,F.scale(A,a))
   x=solve(F,L,v[off:off+len(A)])
   if x is None:return None
   out+=x
  assert self.ev(linear(F,a),out)==v
  return out
 def supports(self,g):
  return [a for a in range(self.F.q+1)if self.pre(a,self.gen[g]) is None]
 def restrict(self,v):
  return [v[off+i]for (g,ty,A,orig),off in zip(self.blocks,self.offsets)for i in range(orig)]
def zeros(n,m):return R.zeros(n,m)
def select_cols(rows,idx):return [[r[i]for i in idx]for r in rows]
def subrows(A,idx):return [A[i]for i in idx]
def combine(F,base,coef,c):
 out=[r[:]for r in base]
 for C,x in zip(coef,c):
  if x:out=[plus(F,r,scale(F,s,x))for r,s in zip(out,C)]
 return out
def restrict_group(group,rows):
 B,CC,hh,b0=group
 return subrows(B,rows),[subrows(C,rows)for C in CC],hh,b0
def inner(F,B,CC,hh,stats):
 N=sum(hh);assert len(B)==N
 if not hh:return []
 if len(hh)==1:
  assert CC[0]==R.eye(N),('identity',N,CC[0])
  for c in range(F.q):
   if F.rank(combine(F,B,CC,[c]))==N:
    stats['pivot_block_width']+=N
    stats['scalar_pivot_tests']+=c+1
    return[c]
  raise AssertionError('all coefficients singular')
 j=min(range(1,len(hh)),key=lambda a:abs(2*sum(hh[:a])-N));h=sum(hh[:j])
 assert all(not any(x for row in M for x in row[:h])for M in CC[j:])
 left=inner(F,[r[:h]for r in B[:h]],[[r[:h]for r in C[:h]]for C in CC[:j]],hh[:j],stats)
 X=combine(F,B,CC[:j],left)
 P=F.mm([r[:h]for r in X[h:]],F.inverse([r[:h]for r in X[:h]]))
 def sc(D):return F.sub([r[h:]for r in D[h:]],F.mm(P,[r[h:]for r in D[:h]]))
 stats['inner_schur']+=1
 return left+inner(F,sc(X),[sc(M)for M in CC[j:]],hh[j:],stats)
def outer(F,groups,stats):
 sizes=[z[3]+sum(z[2])for z in groups];N=sum(sizes)
 if not groups:return []
 if len(groups)==1:
  B,CC,hh,b0=groups[0]
  assert [r[:b0]for r in B]==[r[:b0]for r in R.eye(N)]
  assert all(not any(x for r in C for x in r[:b0]) for C in CC)
  return[inner(F,[r[b0:]for r in B[b0:]],[[r[b0:]for r in C[b0:]]for C in CC],hh,stats)]
 j=min(range(1,len(groups)),key=lambda a:abs(2*sum(sizes[:a])-N));s=sum(sizes[:j])
 left=outer(F,[restrict_group(z,range(s))for z in groups[:j]],stats)
 A=[combine(F,z[0],z[1],c)for z,c in zip(groups[:j],left)]
 X=[[a for m in A for a in m[r]]for r in range(N)]
 P=F.mm(X[s:],F.inverse(X[:s]))
 def sc(D):return F.sub(D[s:],F.mm(P,D[:s]))
 stats['outer_schur']+=1
 right=outer(F,[(sc(B),[sc(C)for C in CC],hh,b0)for B,CC,hh,b0 in groups[j:]],stats)
 return left+right

def homogeneous(F,blocks,k,stats):
 q=F.q;M=Module(F,blocks,k);D=M.dim
 if not k:return [],[]
 now=M.lengths[:]
 assert D<=q*k
 # Predetermine greedy donor/receiver whole-block transfers, adding padding to last donor.
 schedule=[]
 for j in [i for i in range(k)if now[i]<q]:
  while now[j]<q:
   donor=next((i for i in range(k)if now[i]>q),None)
   if donor is None:break
   h=min(now[donor]-q,q-now[j]);schedule.append([donor,j,h])
   now[donor]-=h;now[j]+=h
  if not any(a>q for a in now):break
 if schedule and now[schedule[-1][1]]<q:
  i,j,h=schedule[-1];delta=q-now[j];schedule[-1][2]+=delta
  # Append nilpotent capacity to the last donor's infinity component.
  ix=next((l for l,(g,ty,A,n) in enumerate(blocks)if g==i and ty=='I'),None)
  blocks=blocks[:]
  if ix is None:blocks.append((i,'I',R.nil(delta),0))
  else:
   g,ty,A,n=blocks[ix];blocks[ix]=(g,ty,R.nil(len(A)+delta),n)
  M=Module(F,blocks,k);stats['padding']+=delta
 lengths=M.lengths[:];guards={};records=defaultdict(list);donor_records=defaultdict(list);prefix=[[1]for _ in range(k)]
 for i,j,h in schedule:
  a,b=lengths[i],lengths[j];assert 0<h<=min(a-q,q-b)
  if j not in guards:guards[j]=[x for x in range(q+1)if x not in M.supports(j)][:q+1-b]
  chosen=guards[j][:h];guards[j]=guards[j][h:]
  assert len(chosen)==h and len(guards[j])==q+1-b-h
  L=prod(F,[linear(F,x)for x in chosen]);m=linear(F,guards[j][0])
  p=prod(F,[linear(F,x)for x in guards[j]]+[m]*(a-b-h-len(guards[j])))
  gs=[prod(F,[m]*b+[linear(F,x)for x in chosen if x!=y])for y in chosen]
  dp=[prod(F,[prefix[i],p,g])for g in gs]
  t=dict(i=i,j=j,h=h,L=L,p=p,prefix=prefix[i],chosen=chosen,gs=gs,dp=dp)
  records[j].append(t);donor_records[i].append(t);prefix[i]=F.poly(prefix[i],L)
  lengths[i]-=h;lengths[j]+=h
 assert all(lengths[i]==q for i in set(records)|set(donor_records))
 assert M.dim<=D+q if schedule else M.dim==D
 base=[];slot=[]
 for i,a0 in enumerate(M.lengths):
  own=[]
  if i in donor_records:
   fs=[]
   for t in donor_records[i]:
    t['slots']=list(range(len(base)+len(fs),len(base)+len(fs)+t['h']))
    fs+=t['dp']
   fs += [F.poly(prefix[i],monomial(q-1,j))for j in range(q)]
  else:
   fs=[monomial(a0-1,j)for j in range(a0)]
   own=list(range(len(base),len(base)+len(fs)))
  assert len(fs)==a0
  base += [M.ev(p,M.gen[i])for p in fs];slot.append(own)
 assert F.rank(base,M.dim)==M.dim
 Bi=F.inverse(R.tr(base))
 groups=[];genaf=[];who=[];allrows=[]
 for i,ts in records.items():
  b0=M.lengths[i];vecs=[M.gen[i]];fs=[];forms=[t['L']for t in ts]
  baseforms=[F.poly(prod(F,forms),monomial(b0-1,j))for j in range(b0)]
  pos=slot[i][:]
  for j,t in enumerate(ts):
   new=[]
   for v in vecs:
    for a in t['chosen']:
     v=M.pre(a,v);assert v is not None
    new.append(v)
   vecs=new+[M.ev(F.poly(t['prefix'],t['p']),M.gen[t['i']])]
   # Check guard on each affine component after each transfer.
   consumed=sum(z['h']for z in ts[:j+1])
   keep=[x for x in range(q+1)if x not in M.supports(i)][:q+1-b0][consumed:]
   for v in vecs:
    for a in keep:assert M.pre(a,v) is not None;stats['guard_tests']+=1
   fs+=[F.poly(prod(F,forms[j+1:]),g)for g in t['gs']]
   pos+=t['slots']
  polys=baseforms+fs;assert len(polys)==q and len(pos)==q
  Bs=[F.mm(Bi,R.tr([M.ev(p,v)for p in polys]))for v in vecs]
  groups.append((Bs[0],Bs[1:],[t['h']for t in ts],b0));allrows+=pos
  genaf.append(vecs);who.append(i)
 stats['transfers']+=len(schedule);stats['modified_groups']+=len(set(records)|set(donor_records))
 stats['affine_columns']+=sum((1+len(z[1]))*q for z in groups)
 sels=outer(F,[restrict_group(g,allrows)for g in groups],stats)
 new=M.gen[:]
 for i,p in enumerate(prefix):
  if i in donor_records:new[i]=M.ev(p,M.gen[i])
 for i,vecs,cc in zip(who,genaf,sels):
  v=vecs[0]
  for w,c in zip(vecs[1:],cc):v=plus(F,v,scale(F,w,c))
  new[i]=v
 final=[M.ev(monomial(a-1,j),v)for v,a in zip(new,lengths)for j in range(a)]
 assert F.rank(final,M.dim)==M.dim
 # Select q labels for modified groups only; pure groups choose len labels including their roots.
 selected=[];out=[M.restrict(v)for v in new];orbit=[]
 for i,a in enumerate(lengths):
  if i in records or i in donor_records:labels=list(range(q))
  else:
   roots=[a for a in M.supports(i)if a<q]
   labels=(roots+[x for x in range(q)if x not in roots])[:a]
  assert len(labels)==a
  for lam in labels:
   pol=prod(F,[linear(F,x)for x in range(q)if x!=lam])
   orb=M.restrict(M.ev(pol,new[i]));orbit.append(orb);selected.append((i,lam))
 assert F.rank(orbit,D)==D
 assert len(selected)==M.dim
 stats['selected_labels']+=len(selected);stats['homogeneous_cells']+=len(orbit)*D;stats['homogeneous_checks']+=1
 return out,selected

def fixture(F,spec,stats):
 q=F.q;d=defaultdict(int);b=defaultdict(int);desc=[];fb=[];ib=[];D=0
 for t,a,e in spec:
  if t=='J':
   d[a]+=1
   if e==1:desc.append(('simple',a,e,None));continue
   group=b[('J',a)];b[('J',a)]+=1;D+=e-1
   J=R.nil(e-1)
   if a==q:desc.append(('inf',a,e,len(ib)));ib.append((group,'I',J,e-1));continue
   for i in range(e-1):J[i][i]=a
   desc.append(('base',a,e,len(fb)));fb.append((group,'F',J,e-1))
  else:
   f=F.irreducible(a);p=[1]
   for _ in range(e):p=F.poly(p,f)
   C=R.companion(F,p);group=b[('P',a)];b[('P',a)]+=1;D+=a*e
   desc.append(('nonbase',None,a*e,len(fb)));fb.append((group,'F',C,a*e))
 k=max([math.ceil(D/q),0]+list(b.values()))
 bank,labels=homogeneous(F,fb+ib,k,stats)if k else([],[])
 foffset=[];ioffset=[];s=0
 for g,ty,C,orig in fb:foffset.append(s);s+=len(C)
 for g,ty,C,orig in ib:ioffset.append(s);s+=len(C)
 assert s==D
 U=[]
 for z in bank:
  out=[]
  for t,a,e,idx in desc:
   if t=='simple':out+=[0];continue
   if t=='inf':
    f=ioffset[idx];v=z[f:f+e-1];J=ib[idx][2]
    # G0 infinity, independently via explicit product and closed form check.
    w=v[:]
    for mu in range(q):w=F.mv(F.sub(R.eye(e-1),F.scale(J,mu)),w)
    v2=plus(F,v,scale(F,powers(F,J,v,q)[-1],F.neg[1]));assert w==v2
    out+=w+[0]
   elif t=='base':
    f=foffset[idx];v=z[f:f+e-1];T=fb[idx][2];w=v[:]
    for mu in range(q):
     if mu!=a:w=F.mv(F.sub(T,F.scale(R.eye(e-1),mu)),w)
    v2=plus(F,powers(F,R.nil(e-1),v,q)[-1],scale(F,v,F.neg[1]));assert w==v2
    out+=[0]+w
   else:
    f=foffset[idx];v=z[f:f+e];T=fb[idx][2];w=v[:]
    for mu in range(q):w=F.mv(F.sub(T,F.scale(R.eye(e),mu)),w)
    v2=plus(F,powers(F,T,v,q+1)[-1],scale(F,F.mv(T,v),F.neg[1]));assert w==v2
    out+=w
  U.append(out)
 A,B,rr,cc,k0,D0=R.make(F,spec);assert k0==k and D0==D
 n=len(A);ker=F.null(B,n);basis=R.Basis(F,n);Xs=[];Ys=[];tag=[]
 # Include all actual base eigenspaces first, then only selected label/control preimages.
 for lam in range(q):
  for x in F.null(F.sub(A,F.scale(B,lam)),n):
   y=F.mv(B,x)
   if basis.add(y):Xs.append(x);Ys.append(y);tag.append(lam)
 for i,lam in labels:
  x=solve(F,F.sub(A,F.scale(B,lam)),U[i]);assert x is not None
  y=F.mv(B,x)
  if basis.add(y):Xs.append(x);Ys.append(y);tag.append(lam)
 assert len(basis)==n-len(ker)
 rem=[]
 for z in ker:
  y=F.mv(A,z)
  if basis.add(y):Xs.append(z);Ys.append(y);tag.append(q)
  else:rem.append((z,y))
 for z,y in rem:
  for u in U:
   v=plus(F,y,u)
   if basis.add(v):Xs.append(z);Ys.append(v);tag.append(q);break
  else:raise AssertionError('infinity')
 assert len(basis)==n
 Xt=F.inverse(R.tr(Xs));atoms=[(1,0,y,x)if a==q else(a,1,y,x)for a,y,x in zip(tag,Ys,Xt)]
 Ac=[[F.sum(F.mul[F.mul[t[0]][t[2][i]]][t[3][j]] for t in atoms)for j in range(n)]for i in range(n)]
 C=F.sub(A,Ac);B0,piv=F.rref(C);assert len(piv)==k
 atoms += [(1,0,y,x)for y,x in zip([[row[j]for row in C]for j in piv],B0[:k])]
 stats['ordered_coeffs']+=R.verify(F,A,B,rr,cc,k,atoms);stats['terms']+=len(atoms);stats['fixtures']+=1

def main():
 rng=random.Random(3881419);outs=[]
 for p,d,mod in [(2,1,[]),(3,1,[]),(2,2,[1,1]),(5,1,[]),(7,1,[]),(2,3,[1,1,0]),(3,2,[1,0]),(11,1,[]),(17,1,[]),(31,1,[])]:
  F=R.Field(p,d,mod);q=F.q;S=defaultdict(int)
  tests=[[('J',a,2)for a in range(q+1)] if q<12 else [('P',2,4),('J',q,1)],
        [('P',2,2*q+1)if q<10 else ('P',2,6),('J',q,2)],
        [('J',q,2*q+2)if q<12 else ('J',q,5),('J',0,2)],
        [('P',2,2),('P',2,1),('J',0,2),('J',q,3)],
        [('J',0,1),('J',q,1)]]
  for _ in range(16):
   spec=[]
   for _ in range(rng.randint(1,5)):
    t=rng.choice('JJP');spec.append((t,rng.randrange(q+1)if t=='J'else rng.choice([2,3]),rng.randint(1,5)if t=='J'else rng.randint(1,3)))
   tests.append(spec)
  for spec in tests:fixture(F,spec,S)
  S['q']=q;outs.append(dict(S));print(json.dumps(S,sort_keys=True),flush=True)
 sums={k:sum(x.get(k,0)for x in outs)for k in set(k for x in outs for k in x)if k!='q'}
 print(json.dumps(dict(status='PASS',**sums),sort_keys=True))
if __name__=='__main__':main()
