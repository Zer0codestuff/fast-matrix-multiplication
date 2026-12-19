"""Addition-only compiler: favor reusable residual directions when selecting an exact signed forest."""
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np,argparse,heapq,json,math,time
from fmm_a234_integer_additive_dag import cse,forest,transpose,check

def askey(q):
 J=np.flatnonzero(q)
 if not len(J):return b''
 return (q if q[J[0]]>0 else -q).tobytes()

def graph(A,width):
 m,n=A.shape;rows=np.sum(np.abs(A),axis=1);C={};N=Counter();E=[];root=m
 for i in range(m):
    z=askey(A[i]);C[(i,root,1)]=(int(rows[i]),z);N[z]+=1
    p=np.sum(np.abs(A-A[i]),axis=1);q=np.sum(np.abs(A+A[i]),axis=1);rank=np.argsort(np.minimum(p,q),kind='stable')[:width+1]
    for j in rank:
       j=int(j)
       if i==j:continue
       r,s=sorted((i,j));
       for t in (1,-1):
          q0=(r,s,t)
          if q0 in C:continue
          c=int(p[j] if t==1 else q[j]);
          if c>min(int(p[j]),int(q[j]))+4:continue
          z=askey(A[r]-t*A[s]);C[q0]=(c,z);N[z]+=1
 for (i,j,t),(c,z) in C.items():E.append((i,j,t,c,N[z]));
 return E

def edge_noise(i,j,s,seed):
 mask=(1<<64)-1
 h=((i+1)*0x9E3779B97F4A7C15^(j+1)*0xBF58476D1CE4E5B9^(s+2)*0x94D049BB133111EB^seed)&mask
 h=((h^(h>>30))*0xBF58476D1CE4E5B9)&mask
 h=((h^(h>>27))*0x94D049BB133111EB)&mask
 return (h^(h>>31))/2**64
def build(A,E,alpha,jitter,seed):
 m,n=A.shape;adj=[[]for _ in range(m+1)];root=m
 for i,j,s,c,w in E:
    g=(max(c-1,0)/(w**alpha)+(1 if j!=root and c else 0)) + jitter*edge_noise(i,j,s,seed);
    adj[i].append((g,j,s));adj[j].append((g,i,s))
 current=[False]*(m+1);current[root]=True;q=[(g,i,s,root)for g,i,s in adj[root]];heapq.heapify(q);P=[None]*m;L=[];B=A.copy();
 while q and len(L)<m:
    g,i,s,j=heapq.heappop(q)
    if current[i]:continue
    current[i]=True;P[i]=(j,s);L.append(i)
    if j!=root:B[i]=A[i]-s*A[j]
    for w,k,b in adj[i]:
       if not current[k]:heapq.heappush(q,(w,k,b,i))
 assert len(L)==m;n,G,Z=cse(B)
 for i in L:
    j,s=P[i]
    if j==root:continue
    u,v=Z[i],s*Z[j]
    if not u:Z[i]=v
    elif v:G.append((u,v));Z[i]=n+len(G)
 return n,G,Z

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--incumbent',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--widths',type=int,nargs='+',default=[10,18,32]);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=[np.array(Z[k],dtype=np.int16)for k in 'uvw'];T[2]=T[2].T;m=Z['m'];rng=np.random.default_rng(863255);start=time.monotonic();D=[];Q=[]
 prev=None
 if a.incumbent:
    p0=json.loads(a.incumbent.read_bytes());prev=next((x for x in p0['schemes']if Path(x['source']).resolve()==a.source.resolve()),None)
 for i,A in enumerate(T):
    if prev:
       old=prev['stages'][i];r=(old['source_inputs'],[tuple(t)for t in old['gates_signed_binary_adds']],old['outputs_signed_refs']);name=old['method']
    else:
       ref=[('forest',forest(A)),('transpose-pairs',transpose(cse(A.T))),('pairs',cse(A)),('transpose-forest',transpose(forest(A.T)))];name,r=min(ref,key=lambda q:len(q[1][1]));
    check(A,r);D.append((name,r));
 for width in a.widths:
    for stage,A in enumerate(T):
       for mode in (0,1):
          if time.monotonic()-start>a.seconds:break
          B=A if not mode else A.T;E=graph(B,width);n0=len(D[stage][1][1]);seen=0
          for k,alpha in enumerate((.11,.22,.35,.50,.70,.9,1.15,.42,.55,.72)):
             if time.monotonic()-start>a.seconds:break
             r=build(B,E,alpha,(0 if k<6 else .15),863255+width*1000+stage*100+mode*20+k);r=r if not mode else transpose(r);seen+=1
             if len(r[1])>=len(D[stage][1][1]):continue
             check(A,r);D[stage]=(f'reuse-weighted-{width}-{mode}-a{alpha}',r);print(dict(stage=stage,width=width,mode=mode,alpha=alpha,before=n0,now=len(r[1]),elapsed=time.monotonic()-start),flush=True)
          Q.append(dict(stage=stage,width=width,transposed=bool(mode),recipes=seen))
       if time.monotonic()-start>a.seconds:break
    if time.monotonic()-start>a.seconds:break
 Y=[]
 for i,(name,(n,G,R))in enumerate(D):check(T[i],(n,G,R));Y.append(dict(stage=i,method=name,additions=len(G),source_inputs=n,gates_signed_binary_adds=G,outputs_signed_refs=R));
 R=dict(source=str(a.source),multiplications=m,naive_direct_additions=sum(int(np.abs(w).sum())-len(w)for w in T),linear_additions=sum(q['additions']for q in Y),stages=Y)
 print(dict(total=R['linear_additions'],stages=[x['additions']for x in Y],elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(schemes=[R],model='Every gate is one addition/subtraction. Forest edges are selected using an amortized estimate for reusable exact signed difference expressions, then raw DAGs are coefficient-expanded independently.',recipe_counts=Q,matched_edge_priority_seed=863255,widths=a.widths),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
