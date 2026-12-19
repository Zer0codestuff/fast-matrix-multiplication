"""Recognize full exact local MM cores inside the saturated seam packet component partition."""
from pathlib import Path
import argparse,json,subprocess,collections
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a498_exact_offdiagonal_grade_lifts import word
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor
from fmm_a526_packet_component_cover_budget import matroid
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a495_native_escape_depth_two_three_independent import eliminate

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('core',type=Path);p.add_argument('inputs',type=Path);p.add_argument('previous',type=Path);p.add_argument('out',type=Path);a=p.parse_args();S=sorted(set(next(iter(read(a.source)))));T=list(next(iter(read(a.base))));P=sorted(set(S)&set(T));A=sorted(set(S)-set(P));J=sorted(i for i,t in enumerate(T)if t not in P);B=sorted(T[i]for i in J);Z=[compress([z[i]for z in A+B])for i in range(3)];d=[len(D)for D,G in Z];R=[];core=json.loads(a.core.read_bytes());C7=[set(q['slots'])for q in core['cores']];P0=json.loads(a.previous.read_bytes());
 for name in ['wu','uv','vw']:
  i,j=map('uvw'.index,name);k=3-i-j
  if d[i]>d[j]:i,j=j,i
  f=a.inputs.with_name(a.inputs.stem+f'-{name}.txt');
  with f.open()as fp:rr=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,check=True,timeout=36)
  L=rr.stdout.splitlines();D=[tuple(map(int,x.split()))for x in L[:-1]];T0=[word(u,w,d[i])for u,w in D];K=matroid(T0);res=[];W=sum(len(eliminate(T0[j]for j in q))for q in K.values());assert W==len(eliminate(T0));
  for l,Q in sorted(K.items(),key=lambda z:len(z[1])):
   D2={D[b]for b in Q};u0=[t for t in A if (cv(t[i],Z[i][1]),cv(t[j],Z[j][1]))in D2];J0=[p for p in J if (cv(T[p][i],Z[i][1]),cv(T[p][j],Z[j][1]))in D2];v0=[T[z]for z in J0];assert coeff(u0,49,63,63)==coeff(v0,49,63,63)
   true=[i0 for i0,C in enumerate(C7)if set(J0)==C];prev=next(q for r in P0['results']if r['pair']==name for q in r['components']if q['component']==l);
   s=dict(component=l,size=len(Q),new_terms=len(u0),old_terms=len(v0),old_indices=J0,original_core=true,earlier=prev['rank_status']);
   if true:
    q=core['cores'][true[0]];D3=q['lift_columns'];
    def move(z):return tuple(xor(D3[k][i]for i in pos(z[k]))for k in (2,1,0));
    canonical=[move(z)for z in q['canonical_slots']];assert coeff(canonical,49,63,63)==coeff(v0,49,63,63);assert all(len(D3[k])==len(eliminate(D3[k]))for k in range(3));s['lower']=15
   elif prev['rank_status'].startswith('unsat'):s['lower']=len(u0)
   else:s['lower']=len(eliminate([xor(word(cv(x[i],Z[i][1]),cv(x[j],Z[j][1]),d[i])for x in u0 if x[k]>>t&1)for t in range([49,63,63][k])]))
   res.append(s)
  R.append(dict(pair=name,components=res,exact_lower=sum(z['lower']for z in res)));print(name,[(q['size'],q['old_terms'],q['original_core'],q['lower'])for q in res],flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),core=str(a.core),inputs=str(a.inputs),results=R,rank15_primary='https://doi.org/10.1515/dma-2026-0015',scope='Actual pair spans split directly by fundamental circuits. Matrix multiplication components independently reexpand exact original ambient coefficients from their injective canonical core coordinate maps. Rank-15 theorem is over any field. Remaining 5-product component uses prior complete quotient flags. Only dictionary-scoped rank lower bounds; allowing crossing dyads can evade them.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
