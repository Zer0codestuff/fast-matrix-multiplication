"""Steer rational flips by the exact missing residue contractions, not by random walk length."""
from fmm_a50_ambient_witness import *
from fmm_a39_mod3_small_circuits import rank
from fmm_a33_simultaneous_contacts import done
from fmm_a04_bfs import key

def replace_packet(T,sh,packet):
    ids=packet['local_packet'];L=[]
    dims=[sh[k]*sh[(k+1)%3] for k in range(3)]
    for x in packet['terms']:
      y=[]
      for d,t in zip(dims,x['vectors']):
        v=[F(0)]*d
        for i,z in t:v[i]=F(z)
        y.append(tuple(v))
      y[2]=sc(y[2],F(x['weight']));L.append(tuple(y))
    assert len(ids)==len(L)
    U=list(T)
    for i,x in zip(ids,L):U[i]=x
    return U

def val(q):return v3(q.numerator)-v3(q.denominator)
memo={}
def get(v):
    u=memo.get(id(v))
    if u is None:
       x,q=primitive(v);u=(v,x,q);memo[id(v)]=u
    return u[1:]
def variants(T,k,p,q,l):
   i,j=(k+1)%3,(k+2)%3
   U,V=list(T[p]),list(T[q])
   a,ap=get(U[k]);b,bp=get(U[i])
   c,cp=get(V[k]);d,dp=get(V[i])
   assert a==c
   U[k]=V[k]=tuple(map(F,a));U[i]=add(b,d,b=l);V[i]=tuple(map(F,d))
   U[j]=sc(U[j],ap*bp)
   V[j]=add(V[j],U[j],cp*dp,-l)
   return tuple(U),tuple(V)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('witness',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--packet',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--depth',type=int,default=4);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  O=json.loads(a.witness.read_bytes())['results'];S=[];C=[];mask=[]
  for row in O:
     V=[z['sparse_coefficients'] for z in row['ambient_functionals']]
     S.append(V);C.append([pack(v) for v in zip(*(f['tensor_contraction'] for f in row['ambient_functionals']))]);mask.append((1<<len(V))-1)
  def pdata(t):
     P=[get(v) for v in t];q0=P[0][1]*P[1][1]*P[2][1];v=val(q0)
     J=[]
     for k in range(3):
       i,j=(k+1)%3,(k+2)%3;u,w=P[i][0],P[j][0]
       J.append(pack([sum(u[x]*w[y]*r for x,y,r in z)%3 for z in S[k]]))
     return (int(v<0),max(0,-v),J,max(abs(x) for v in t for x in v))
  def aggregate(P):
     B=[[z[2][k] for z in P if z[2][k][0] or z[2][k][1]] for k in range(3)]
     ds=[rank(B[k]+C[k],mask[k])-rank(B[k],mask[k]) for k in range(3)]
     return (sum(ds),sum(z[0] for z in P),sum(z[1] for z in P),max(z[-1] for z in P)),ds
  starts=[('A33',T)]
  if a.packet:
    D=json.loads(a.packet.read_bytes())
    assert D['source_sha']==hashlib.sha256(a.input.read_bytes()).hexdigest()
    starts.append(('D bridge',replace_packet(T,sh,D)))
  Q=[];seen=set()
  for name,U in starts:
     P0=[pdata(t) for t in U];sc0,ds=aggregate(P0);Q.append((sc0,U,P0,[name],ds));seen.add(key(U))
  best=min(Q,key=lambda z:z[0]);pole=min(Q,key=lambda z:(z[0][1],z[0][2],z[0][0],z[0][3]));records=[]
  print('initial residue deficits',[(v[3],v[4]) for v in Q],flush=True)
  assert Q[0][4]==[2,5,2]
  for depth in range(a.depth):
    todo=[];ct=Counter()
    for rank0,U,P0,log,ds in Q:
      if time.monotonic()-start>a.seconds:break
      Ag=[defaultdict(list) for _ in range(3)]
      for i,t in enumerate(U):
         for k,v in enumerate(t):Ag[k][get(v)[0]].append(i)
      current=[]
      for k in range(3):
        for rr in Ag[k].values():
          for i,j in combinations(rr,2):
            for x,y in [(i,j),(j,i)]:
              for l in (F(1),F(-1),F(2),F(-2),F(3),F(-3),F(1,3),F(-1,3),F(2,3),F(-2,3)):
                X,Y=variants(U,k,x,y,l)
                if not all(any(z) for z in X+Y):continue
                dx,dy=pdata(X),pdata(Y); N=list(P0);N[x],N[y]=dx,dy
                sc0,info=aggregate(N);ct['tested']+=1
                if sc0[1]>38 or sc0[2]>49 or sc0[3]>200:continue
                if sc0>best[0] and sc0[0]>rank0[0]+1:continue
                W=list(U);W[x],W[y]=X,Y
                J=log+[[k,x,y,str(l)]]
                item=(sc0,W,N,J,info)
                if sc0<best[0]:
                  best=item;print('potential',sc0,info,J,flush=True)
                if (sc0[1],sc0[2],sc0[0],sc0[3])<(pole[0][1],pole[0][2],pole[0][0],pole[0][3]):
                   pole=item;print('pole result',sc0,info,J,flush=True)
                current.append(item)
      current.sort(key=lambda t:(t[0],t[4]))
      for item in current[:20]:
         h=key(item[1])
         if h not in seen:
            seen.add(h);todo.append(item)
      ct['beam_proposals']+=len(current)
    records.append(dict(ct))
    print(depth,ct,'best',best[0],best[4],flush=True)
    if not todo:break
    Q=sorted(todo,key=lambda t:(t[0],t[4]))[:5]
  s,V,P,seq,ds=best
  f=a.out.with_name(a.out.stem+'-scheme.json');render(sh,V,f)
  h0,V0,P0,log0,ds0=pole
  f0=a.out.with_name(a.out.stem+'-pole-scheme.json');render(sh,V0,f0)
  rep=dict(pole_best=[h0[0],h0[1],h0[2],str(h0[3])],pole_lineage=log0,pole_missing_contraction_ranks=ds0,format=sh,rank=len(T),score=[s[0],s[1],s[2],str(s[3])],missing_contraction_ranks=ds,sequence=seq,rounds=records,
      scope='Necessary residue-pattern rank improvement only; not a certificate of integrality or rank reduction.')
  with a.out.open('x') as q:json.dump(rep,q,indent=2);q.write('\n')
  print(rep)
if __name__=='__main__':main()
