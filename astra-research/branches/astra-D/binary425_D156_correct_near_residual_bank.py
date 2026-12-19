from binary425_D109_single_axis_tangent import *
from pathlib import Path
import collections,json,sys,time,itertools
def best_tapes(path):
 L=path.read_text().splitlines();i=0
 while i<len(L):
    z=L[i].split();i+=1
    if not z or z[0]not in ('APPROX','SUCCESS'):continue
    if z[0]=='SUCCESS':
       Q=[tuple(map(int,x.split()))for x in L[i:i+32]]
       assert len(Q)==32 and calc(Q)==target
       yield -1,-1,0,Q;break
    j,k,w,r=map(int,z[1:]);Q=[tuple(map(int,x.split()))for x in L[i:i+r]];i+=r
    if len(Q)!=r:continue
    assert (calc(Q)^target).bit_count()==w
    yield j,k,w,Q
def main():
 P=Path('binary425-D156-local-near-residual-bank.log')
 G={}
 for j,k,w,T in best_tapes(P):G.setdefault(tuple(sorted(T)),(j,k,w,T))
 H=sorted(G.values(),key=lambda z:(z[2],z[0],z[1]))
 t0=time.time();out=[];lim=int(sys.argv[1])if len(sys.argv)>1 else len(H)
 print('near states',len(H),collections.Counter(x[2]for x in H),'scope',lim,flush=True)
 with open('binary425-D156-exact-near-residual-sat-results.jsonl','w')as f:
  for i,(j,k,w,T) in enumerate(H[:lim]):
    z=sat_for(T,None,'binary425-D156-near-residual-current',3.0)
    z.update({'seed':j,'omitted':k,'initial_syndrome_weight':w,'order':i})
    print(json.dumps(z,separators=(',',':')),file=f,flush=True);out.append(z)
    if 'terms'in z:
       Path('binary425-D156-RANK32-EXACT-NEAR-FIBER.json').write_text(json.dumps({'shape':[4,2,5],'input_near':T,'result':z},indent=2)+'\n')
       print('EXACT RANK',z['rank'],'seed',j,'order',i,'time',time.time()-t0,flush=True);return
    if i%50==49:print('tested',i+1,collections.Counter((r['linear_span_solvable'],r.get('status'))for r in out),round(time.time()-t0,3),flush=True)
 print('done',len(out),collections.Counter((r['linear_span_solvable'],r.get('status'))for r in out),round(time.time()-t0,3),flush=True)
if __name__=='__main__':main()
