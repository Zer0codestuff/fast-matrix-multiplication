"""Force a prescribed Smith-optimal direction in a rank-two group over Z[1/3]."""
from fmm_a31_contact_census import *

def egcd(a,b):
    if b==0:return (abs(a),1 if a>=0 else -1,0)
    d,x,y=egcd(b,a%b)
    return d,y,x-(a//b)*y

def force(T,k,ids,side,direction,j0):
    e,B,C,d,g=block(T,k,ids,side)
    assert len(B)==2;xi=coord(B,direction)
    x,y=xi;dx,s,t=egcd(x,y);assert dx==1
    gap=e[1]-e[0];assert gap>=0
    q=3**gap
    if j0==0:
       assert y%q==0
       V=[[x,-t],[y,s]]
    else:
       z=(s*pow(y,-1,q))%q if q>1 else 0
       if 2*z>q:z-=q
       V=[[t+z*x,x],[-s+z*y,y]]
    assert V[0][0]*V[1][1]-V[0][1]*V[1][0]==1
    assert (V[1][0]%q)==0 and V[0][j0]==x and V[1][j0]==y
    U=[[V[1][1],-V[0][1]],[-V[1][0],V[0][0]]]
    X=[mix([tuple(map(F,b)) for b in B],[V[u][j] for u in range(2)]) for j in range(2)]
    Y=[mix([sc(tuple(map(F,w)),F(g[n],d)) for n,w in enumerate(C)],u) for u in U]
    w=primitive(T[ids[0]][k])[0]
    other=({0,1,2}-{k,side}).pop()
    T0=list(T)
    for r,x,y in zip(ids,X,Y):
       t=[None]*3;t[k]=tuple(map(F,w));t[side]=x;t[other]=y;T0[r]=tuple(t)
    return T0,V

def full_candidates(T):
    R=fresh(T);D=lcm(*(x[1].denominator for x in R if x));e=v3(D)
    if D!=3**e:return []
    O=[]
    for k in range(3):
       i,j=(k+1)%3,(k+2)%3;n,m=len(T[0][i]),len(T[0][j])
       group=defaultdict(list)
       for u,x in enumerate(R):
          if x:group[x[0][k]].append(u)
       for b,ids in group.items():
          if len(ids)<2:continue
          M=[[0]*m for j0 in range(n)]
          for u in ids:
             v,c=R[u];w=int(c*D)
             for i0,b0 in enumerate(v[i]):
                if not b0:continue
                for j0,c0 in enumerate(v[j]):
                   if c0:M[i0][j0]+=w*b0*c0
          inv=rank_parts(M,3,e)
          original=[sum(v3(R[u][1].denominator)>=e-s for u in ids) for s in range(e)]
          assert all(x<=y for x,y in zip(inv,original))
          if inv!=original:
             O.append(dict(mode=k,ids=ids,old=original,new=inv,score=(original[-1]-inv[-1],sum(original)-sum(inv))))
    return sorted(O,key=lambda z:(z['score'],z['new']),reverse=True)

def score(T):
  R=count(T);return (len(T)-R[1],sum(v*v3(d) for d,v in R.items()),max(abs(x) for t in T for v in t for x in v)),R

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('--census',type=Path)
  a=p.parse_args()
  s,T=data(a.input);S,D=score(T);best=(S,T,[],None,D);rows=[]
  if a.census is None:Q=[(None,T)]
  else:
    C0=json.loads(a.census.read_bytes());Q=[(None,T)]
    for x in C0['smith_optimal_contacts']:
       if len(x['group'])!=2:continue
       for j in x['assignment']:
          U,V=force(T,x['mode'],x['group'],x['side'],x['direction'],j)
          row=dict(**x,basis=V,column=j)
          Q.append((row,U))
  for contact,V in Q:
     init,den=score(V); assert init[:2]==S[:2]
     steps=[]
     for _ in range(8):
        O=full_candidates(V)
        if not O:break
        g=O[0];V,W=apply(V,g['mode'],g['ids']); steps.append(dict(**g,smith=W))
     final,den=score(V)
     assert final[:2]<=S[:2]
     if final<best[0]:best=(final,V,steps,contact,den)
     rows.append(dict(contact=contact,steps=steps,denominator_count=den,score=[final[0],final[1],str(final[2])]))
  final,V,steps,contact,den=best
  fn=a.out.with_name(a.out.stem+'-scheme.json');render(s,V,fn)
  ans=dict(format=s,rank=len(T),before=[S[0],S[1],str(S[2])],after=[final[0],final[1],str(final[2])],
           denominator_count=den,contact=contact,steps=steps,cases=rows)
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(ans['before'],ans['after'],contact,steps,flush=True)
if __name__=='__main__':main()
