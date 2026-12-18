"""Compact factor geometry of every native parity packet, with coverage costs."""
from fmm_a179_verify_parity_partition import *
def bits0(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
def main():
  import sys
  m,a,o=map(Path,sys.argv[1:]);Z=json.loads(m.read_bytes());T=Z['column_directions'];S=json.loads(a.read_bytes());N=[]
  for W in S['results']:
     for P in W['packet_certificates']:
        I=P['indices'];n=P['anchor'];d=[rowrank(bits0(T[i][j]) for i in I) for j in range(3)]
        H=dict(source=W['last_source'],d=d,anchor=n,old_columns=len(I),packet_rank=P['rank'],ids=I,
            minimum_one_mode_scan=2**min(d)-1,Segre_size=prod(2**h-1 for h in d))
        N.append(H)
  for z in [s for s in N if (s['anchor']>=3 and s['source']==S['results'][-1]['last_source'])]:
        print({k:v if not isinstance(v,list) or k=='d' else len(v) for k,v in z.items()},flush=True)
  with o.open('x') as q:json.dump(dict(source=str(m),packet_certificates=str(a),geometry=N),q,indent=2);q.write('\n')
if __name__=='__main__':
  from math import prod
  main()
