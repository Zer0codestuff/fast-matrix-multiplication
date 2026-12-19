"""Verify exact local inside-span replacement certificates for small exterior supports."""
from pathlib import Path
import argparse,json,subprocess
from fmm_a396_coset_packet_koszul import compact
from fmm_a384_dyad_dictionary_bruteforce_audit import add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--sizes',nargs='+',type=int,default=[2,3,4]);p.add_argument('--cap',type=int,default=10);a=p.parse_args();Z=json.loads(a.source.read_bytes());Y=[int(x,16)for x in Z['dyads']];P=Z['pairs'];S=Z['exterior_start'];d,A=compact(Y);assert d<64;R=[];exceptions=[];dependencies=[]
 for k in a.sizes:
  stem=a.out.with_name(a.out.stem+f'-size{k}');f=stem.with_suffix('.txt');
  with f.open('x')as fp:
   print(S,len(Y)-S,k,a.cap,10000000,file=fp)
   print(*A[:S],file=fp)
   for q,z in zip(P[S:],A[S:]):print(*q,z,file=fp)
  with f.open()as fp:r=subprocess.run(['tmp/fmm_a406_exterior_support_absorption'],stdin=fp,capture_output=True,check=True,text=True,timeout=a.cap+6)
  with stem.with_suffix('.log').open('x')as q:q.write(r.stdout+r.stderr)
  T=r.stdout.splitlines();assert T[-1].startswith('DONE ');h=T.pop().split();C=dict(zip(h[2::2],h[3::2]));C={i:int(v)if i!='elapsed' else float(v)for i,v in C.items()};C['complete']=h[1]=='1';C['size']=k;R.append(C)
  cl=0;dep=0
  for l in T:
   q=l.split();
   if q[0]=='DEP':
    z=[int(j)for j in q[1:]];B={}
    for j in z:add(B,Y[S+j],0)
    assert len(B)<len(z)==k;dependencies.append(z);dep+=1
   else:
    assert q[0]=='ABS' and q[k+1]=='|';z=[int(j)for j in q[1:k+1]];v=[int(j)for j in q[k+2:]];B={}
    for j in v:assert j<S;add(B,Y[j],0)
    assert len(v)<=k and all(in_span(B,Y[S+z[0]]^Y[S+j])for j in z[1:]);exceptions.append(z);cl+=1
  assert cl==C['absorbed'] and dep==C['dependent'];print(C,flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),candidate=Z['candidate'],exterior_count=len(Y)-S,stats=R,absorbable_supports=exceptions,dependent_supports=dependencies,scope='For a fixed exterior support A, zero total coefficient word implies its contribution lies in the span of pair differences to one exterior anchor. If that difference span is covered by ≤|A| old rank-one dyads, absorb A without increasing term count. A dependent exterior support cannot appear in a minimum cover. C++ quotient criterion exact for an independent A and ≥one room above rank |A|−1; all positive witnesses verified independently in actual ambient coords.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
