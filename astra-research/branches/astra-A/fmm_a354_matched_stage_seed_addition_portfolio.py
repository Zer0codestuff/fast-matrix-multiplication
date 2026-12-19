"""Deterministic tie-permutation portfolio for signed addition/subtraction DAGs."""
from pathlib import Path
import argparse, json, time, numpy as np
from fmm_a234_integer_additive_dag import cse,forest,transpose,check

def remap(D,P,Q):
 n,G,Z=D;assert len(P)==n and len(Q)==len(Z)
 def f(x):
    s=1 if x>0 else -1;j=abs(x)
    if not j:return 0
    if j<=n:return s*(int(P[j-1])+1)
    return x
 H=[(f(a),f(b))for a,b in G];Y=[0]*len(Q)
 for i,v in enumerate(Z):Y[int(Q[i])]=f(v)
 return n,H,Y

def main():
 p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('schemes',type=Path,nargs='+');p.add_argument('--rounds',type=int,default=22);p.add_argument('--seconds',type=int,default=100);p.add_argument('--seed',type=int,default=491504);a=p.parse_args();start=time.monotonic();rng=np.random.default_rng(a.seed);A=[];H={};L=[]
 for b in a.schemes:
    Z=json.loads(b.read_bytes());T=[np.array(Z[k],dtype=np.int64) for k in 'uvw'];T[2]=T[2].T;J=[]
    for i,w in enumerate(T):
       k=(w.shape,w.tobytes());J.append(k);H.setdefault(k,dict(matrix=w,refs=[]))['refs'].append((str(b),i))
    A.append((b,Z['m'],J,int(sum(np.abs(v).sum()-len(v)for v in T))))
 methods=[('direct-pairs',cse),('direct-forest-pairs',forest),('transpose-pairs',lambda T:transpose(cse(T.T))),('transpose-forest-pairs',lambda T:transpose(forest(T.T)))];
 for h in H.values():
    v=h['matrix'];p0=np.arange(v.shape[1]);q0=np.arange(v.shape[0]);
    vals=[(len(C[1]),s,C)for s,m in methods for C in [m(v)]];c,n,C=min(vals,key=lambda q:q[0]);check(v,C);h.update(best=(c,n,C,0),P=p0,Q=q0,baseline=[[c,s]for c,s,C in vals],seen=4)
 rounds_done=0
 for r in range(1,a.rounds+1):
    rounds_done=r
    for h in H.values():
       if time.monotonic()-start>a.seconds:break
       v=h['matrix'];stage=h['refs'][0][1];rr=np.random.default_rng(np.random.SeedSequence([a.seed,stage,r]));p0=rr.permutation(v.shape[1]);q0=rr.permutation(v.shape[0]);V=v[np.ix_(q0,p0)];
       winners=[(s,m)for s,m in methods if any(t==s and c<=min(w[0]for w in h['baseline'])+30 for c,t in h['baseline'])];
       for s,m in winners:
          C=m(V);c=len(C[1]);h['seen']+=1
          if c>=h['best'][0]:continue
          D=remap(C,p0,q0);check(v,D);h['best']=(c,s,D,r);h['P']=p0;h['Q']=q0;print(dict(refs=h['refs'],new_cost=c,method=s,round=r,elapsed=time.monotonic()-start),flush=True)
    if time.monotonic()-start>a.seconds:break
 for b,m,J,direct in A:
    Y=[]
    for i,k in enumerate(J):
       z=H[k];c,n,(d,G,R),r=z['best'];Y.append(dict(stage=i,method=n,additions=c,source_inputs=d,gates_signed_binary_adds=G,outputs_signed_refs=R,round=r,input_permutation=list(map(int,z['P'])),output_permutation=list(map(int,z['Q'])),baseline_methods=z['baseline'],compiled_candidates=z['seen']))
    L.append(dict(source=str(b),multiplications=m,naive_direct_additions=direct,linear_additions=sum(q['additions']for q in Y),stages=Y))
 with a.out.open('x') as q:json.dump(dict(schemes=L,model='Every gate is one addition/subtraction of previously available values. Signed references and aliases are free. Identical seeded permutations per stage/round regardless of scheme or portfolio order vary greedy tie order; every circuit re-expanded exactly in original coordinates.',seed=a.seed,completed_rounds=rounds_done),q,separators=(',',':'));q.write('\n')
 print([(x['source'],x['linear_additions'],[q['additions']for q in x['stages']])for x in L],flush=True)
if __name__=='__main__':main()
