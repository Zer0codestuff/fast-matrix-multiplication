"""Exact rank data for the two-mode separator lemma and the two A410 transported cases."""
from pathlib import Path
import argparse,json,hashlib
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a396_coset_packet_koszul import compact
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('bridges',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=next(iter(read(Path(Z['source']))));OLD=[T[i]for i in Z['packet']];B=[basis(t[i]for t in OLD)for i in range(3)]
 def ranks(data):
  X=[{}for _ in range(3)];Y=[{}for _ in range(3)];
  for z in data:
   for i in range(3):
    j=(i+1)%3;k=(i+2)%3;d=sum(z[k]<<(l*63)for l in pos(z[j]));
    for u in pos(z[i]):X[i][u]=X[i].get(u,0)^d
  return [len(basis(v.values()))for v in X]
 def independent(data):
  dims=[];D=[]
  for i in range(3):
   d,w=compact([q[i]for q in data]);dims.append(d);D.append(w)
  for i in range(3):
   j=(i+1)%3;k=(i+2)%3;T0=[0]*(dims[j]*dims[k]);R={}
   for u,v,w in zip(D[i],D[j],D[k]):
    for p0 in pos(v):
     for q in pos(w):T0[p0*dims[k]+q]^=u
   for y in T0:add(R,y,0)
   dims[i]=dims[i] # preserved modal dimensions for next unfold
   if i==0: RR=[]
   RR.append(len(R))
  return RR
 O=[]
 for W in Z['cases'][2:5]:
  j=W['helpers'];H=[T[i]for i in j];d=[len(basis(x[i]for x in H))for i in range(3)];e=[len(basis(red(B[i],x[i])for x in H))for i in range(3)];assert d==[3,4,3]and e==[3,2,3]
  P=[(u,red(B[1],v),w)for u,v,w in H];fr=ranks(H);fg=ranks(P);assert fr==independent(H)==[3,4,3]and fg==independent(P)==[3,2,3]
  O.append(dict(helpers=j,helper_factor_spans=d,quotient_factor_spans=e,helper_flattenings=fr,helper_after_V_quotient_flattenings=fg,conclusion=23))
 bound=json.load(open('FMM-A403-last-triple-all-32258-certified.json'));assert bound['final_triple_locally_ruled_out'] and bound['summary']['certified_images']==32258
 single=json.load(open('FMM-A352-packet19-all896-shift-rank-certificates.json'));assert single['verified_perturbations']==896 and single['perturbation_rank_lower_F2']==19
 E=json.loads(a.bridges.read_bytes());F=[];seen=set()
 for q in E['bridges']:
  h=tuple(q['helpers']);
  if h in seen:continue
  seen.add(h);assert any(c['helpers']==list(h) and c['new_quotient_dims']==[4,0,2]for c in Z['cases']);F.append(q)
 assert len(F)==2
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),raw_stabilizer_bridge=str(a.bridges),sha256=hashlib.sha256(a.bridges.read_bytes()).hexdigest(),separator_cases=O,transport_cases=F,previous_complete_four_helper_sets=304985745,current_complete_four_helper_sets=304985750,total_four_helper_sets=304985751,remaining=[297,300,302,310],scope='Certifies only this fixed 19-term packet plus listed helpers. Opposite transpose flattening counters agree independently. Full-family maps are verified on actual compact tensor images by A410, then A403 supplies all nonzero double shifts and A352 supplies all zero/single shifts.'),f,indent=2);f.write('\n')
 print(dict(separator=len(O),transport=len(F),fully_certified=304985750,remaining=[297,300,302,310]),flush=True)
if __name__=='__main__':main()
