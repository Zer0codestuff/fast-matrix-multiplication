from pathlib import Path
from itertools import product
import argparse,json,collections
from fmm_a495_native_escape_depth_two_three_independent import eliminate,matrix,normal,target
from fmm_a494_native_escape_two_outside_dyads import reconstruct

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('log',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(z)for z in d['cores'][3]['canonical_slots']];E=target(T);A={matrix(u,w):(u,w)for u,w in product(range(1,64),repeat=2)};B=eliminate(matrix(u,w)for u,v,w in T);L=a.log.read_text().splitlines();Ws=[];
 for i,l in enumerate(L):
  if not l.startswith('WIN '):continue
  h,dim,k=map(int,l.split()[1:]);Q=list(map(int,L[i+1].split()));V=reconstruct(Q,E);W=[(A[y][0],v,A[y][1])for y,v in zip(Q,V)];assert len(W)==15 and target(W)==E and sum(bool(normal(y,B))for y in Q)==8;Ws.append(dict(h=h,grade=dim,scheme=W));
 print('verified',len(Ws),'repeated output recipes',sum(len({v for u,v,w in r['scheme']})<15 for r in Ws),flush=True);
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),log=str(a.log),solutions=Ws,scope='Multiple exact rank15 core algorithms at minimum native-pair escape distance 8, collected by varying bases of positively certified transverse lifts. All verified from full local coefficients.'),fp,separators=(',',':'));fp.write('\n')
if __name__=='__main__':main()
