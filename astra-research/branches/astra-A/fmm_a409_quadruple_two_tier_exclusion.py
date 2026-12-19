"""Two independent rank-outsides for the first two genuinely coupled quadruples."""
from pathlib import Path
import argparse,hashlib,json,subprocess
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a396_coset_packet_koszul import compact

def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('quotient',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=52);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=next(iter(read(Path(Z['source']))));S=[T[i]for i in Z['packet']];known=json.loads(a.quotient.read_bytes());F=Path(known['input']);X=list(map(int,F.read_text().split()));m,n,r,k=X[:4];assert (m,n,r,k)==(7,7,13,0);rows=X[4:];assert len(rows)==r
 def basis(x):
  B={}
  for v in x:add(B,v,0)
  return B
 def red(B,x):
  for j in sorted(B):
   if x>>j&1:x^=B[j][0]
  return x
 C=[basis(t[i]for t in S)for i in range(3)];assert list(map(len,C))==[7,14,8];Q=[]
 for rec in Z['cases'][:2]:
  J=rec['helpers'];U,V,W=[[T[j][i]for j in J]for i in range(3)];Uq,Vq,Wq=[[red(C[i],T[j][i])for j in J]for i in range(3)];Urel=[h for h in range(1,16)if xor(Uq[j]for j in pos(h))==0];assert len(Urel)==1;Urel=Urel[0];alpha=xor(U[j]for j in pos(Urel));assert alpha and in_span(C[0],alpha);Vd,v=compact(Vq);assert Vd==3
  allowed=[];bad=[];nonzero_indices=set()
  for beta in range(8):
   a0=[];a1=[]
   for h in range(16):
    p0=[xor(W[j]for j in pos(h)if v[j]>>k&1)for k in range(3)];
    if beta:
     w0=p0[(beta&-beta).bit_length()-1];legit=all(z==(w0 if beta>>k&1 else 0)for k,z in enumerate(p0))
    else:legit=not any(p0)
    if legit:(a1 if (h&Urel).bit_count()%2 else a0).append(h)
   allowed.append(dict(beta=beta,alpha_bit_zero=a0,alpha_bit_one=a1));
   if not a1:continue
   assert beta and a0==[0] and len(a1)==1 and a1[0].bit_count()==1;nonzero_indices.update(pos(a1[0]));
  assert nonzero_indices
  op=next(q for q in rec['proof_options']if q['first_projection']=='u' and q['then_projection']=='v'and q['last_projection']=='w');killed=op['best']['killed'];wid=[J.index(j)for j in killed];assert len(wid)==2 and len(basis(Wq[j]for j in wid))==2
  projected=[]
  for i,q in enumerate(Wq):
   masks=[h for h in range(4)if xor(Wq[wid[j]]for j in pos(h))==q];assert len(masks)==1;x=W[i]^xor(W[wid[j]]for j in pos(masks[0]));assert in_span(C[2],x);projected.append(x)
  d=int(known['projection_direction'],16);assert d==T[293][2];assert set(projected)=={0,d} and all(projected[i]==0 for i in nonzero_indices);Q.append(dict(helpers=J,U_old_relation=Urel,alpha=hex(alpha),v_quotient_codes=v,pattern_tables=allowed,possible_nonzero_helper_images=[J[i]for i in sorted(nonzero_indices)],projection_killed=killed,projected_w=list(map(hex,projected)),projection_direction=hex(d)))
 # Replay transpose on an independently pivoted row basis; exact 18-term upper drops old slot 293.
 H=[]
 for x in rows:H.append(sum(1<<(j*m+i)for i in range(m)for j in range(n)if x>>(i*n+j)&1))
 assert len(basis(H))==r;f=a.out.with_suffix('.txt');
 with f.open('x')as fp:print(n,m,r,0,file=fp);print(*H,file=fp)
 with f.open()as fp:res=subprocess.run(['tmp/fmm_a365_packet19_low_rank_triple_factorization_flags',str(a.seconds)],stdin=fp,capture_output=True,text=True,timeout=a.seconds+7,check=True)
 a.out.with_suffix('.log').open('x').write(res.stdout+res.stderr);lines=res.stdout.strip().splitlines();primary=a.quotient.with_suffix('.log').read_text().splitlines();assert primary[-1].startswith('DONE 1 1 1 ')and not any(x.startswith('WIN ')for x in primary)
 assert any(x.startswith('threshold 13 ')for x in primary);assert d and len(S)==19
 ok=bool(lines and lines[-1].startswith('DONE 1 1 1 ')and not any(x.startswith('WIN ')for x in lines));
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),primary=str(a.quotient),input=str(f),primary_sha=hashlib.sha256(a.quotient.with_suffix('.log').read_bytes()).hexdigest(),proved=ok,quadruples=Q,primary_end=primary[-1],recheck_end=lines[-1],scope='Rank≤22 would allow U projection eliminating 3 terms. Outside V flattening rank≥2 then eliminates ≥2 more, contradicting quotient rank 18: the W quotient kills all helper images and the old slot 293, and is independently shown not rank≤17 by exact 4-flag audits. If outside V rank≤1, exhaustive four-bit patterns force exactly one projected U helper image nonzero and its W image zero; eliminate one V factor and use W projection (not quotient) to recover original rank-19 packet with ≤18 terms. This closes only the two listed helper quadruples.'),fp,indent=2);fp.write('\n')
 print(dict(proved=ok,primary=primary[-1],independent=lines[-1]),flush=True)
if __name__=='__main__':main()
