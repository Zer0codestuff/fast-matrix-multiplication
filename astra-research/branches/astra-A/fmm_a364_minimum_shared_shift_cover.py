"""Optimize which exact orbit checks can eliminate the common surviving shift for the last triple."""
from pathlib import Path
import argparse,json,collections,z3,time

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=10);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=Z['representatives'];K=[[set()for _ in range(128)]for _ in range(2)];
 for i,q in enumerate(T):
    for j,c in q['orbit']:K[j][c%128].add(i)
 assert all(K[j][c]for j in range(2)for c in range(1,128));
 O=z3.Optimize();O.set(timeout=a.seconds*1000);X=[z3.Bool('p'+str(j))for j in range(len(T))];C0={i for i,q in enumerate(T)if q['verified']};
 for i in C0:O.add(X[i]);
 for z in range(1,128):O.add(z3.Or(z3.And([X[i]for i in K[0][z]]),z3.And([X[i]for i in K[1][z]])))
 h=O.minimize(z3.Sum([z3.If(v,1,0)for i,v in enumerate(X)if i not in C0]));t=O.check();
 if t==z3.sat:
    M=O.model();P={i for i,v in enumerate(X)if z3.is_true(M.eval(v,model_completion=True))};assert all(K[0][i]<=P or K[1][i]<=P for i in range(1,128));
    lb=str(O.lower(h));ub=str(O.upper(h));
 else:P=set(range(len(T)));lb=None;ub=None
 hit=collections.Counter();zcount=collections.Counter();R=[]
 for z in range(1,128):
    for j in range(2):
       if K[j][z]<=P:
          zcount[j]+=1
          for i in K[j][z]-C0:hit[i]+=1
 for i in P-C0:
    Q=T[i];R.append(dict(rep=Q['rep'],orbit_index=i,orbit_size=len(Q['orbit']),zero_span_rank=Q['zero_span_rank'],rank1_in_image=Q['rank1_in_image'],necessary_z_hits=hit[i]));
 R.sort(key=lambda q:(-q['zero_span_rank'],-q['necessary_z_hits'],-q['orbit_size']))
 print(dict(status=str(t),uncovered_before=len(T)-len(C0),needed=len(R),lower=lb,upper=ub,covered_by_direction=dict(zcount),common_requirements=len({i for z in range(1,128)for i in K[0][z]&K[1][z]})),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),status=str(t),lower=lb,upper=ub,already_proved=len(C0),selected=R,coverage=[dict(z=z,branch0=sorted(K[0][z]),branch1=sorted(K[1][z]))for z in range(1,128)],scope='If each selected orbit is ruled out, then whichever projection branch is covered at each shared z rules out the last triple. This is a verified sufficient proof plan, not an actual rank certificate for unfinished orbits.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
