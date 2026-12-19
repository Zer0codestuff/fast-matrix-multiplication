"""Verify every signed integer search result, lifting any macro ≤60 to the actual exact problem."""
from pathlib import Path
import argparse,json,subprocess,hashlib
from fmm_a507_integer_macro_linear_lift_independent import expand

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('lift',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed',type=int,default=509);p.add_argument('--runs',type=int,default=12000);p.add_argument('--max-rank',type=int,default=65);a=p.parse_args();d=json.loads(a.source.read_bytes());b=json.loads(a.lift.read_bytes());M=[x['seed']for x in d['verified_seeds'] if x['rank']==63];assert M;f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(len(M),file=fp)
  for X in M:
   print(len(X),file=fp)
   for T in X:print(1,*[z for v in T for z in v+[0]*(27-len(v))],file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a512_integer_live_output_line_beam',str(a.seconds),str(a.seed),str(a.runs),str(a.max_rank)],stdin=fp,capture_output=True,text=True,timeout=a.seconds+10,check=True);
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();Z=json.loads(Path(b['source']).read_bytes());O=json.loads(Path(b['base']).read_bytes());P0=set(i for q in Z['cores']for i in q['slots']);assert len(P0)==60;D=[[[int(p)for p in x]for x in r]for r in b['global_lift']];
 def mv(C,x):return [sum(a*b for a,b in zip(u,x))for u in zip(*C)]
 def lift(T):return [(mv(D[2],w),mv(D[1],v),mv(D[0],u))for u,v,w in T]
 original=list(zip(*(O[x]for x in 'uvw')));M0=expand(M[0]);w=[];R=[]
 for j,l in enumerate(L):
  if not l.startswith(('WIN ','NEW_MIXED ','RANK_MAX_MIXED ')):continue
  length=int(l.split()[1]);X=[];
  for p0 in L[j+1:j+1+length]:
   x=list(map(int,p0.split()));assert len(x)==82; X.append((x[1:25],x[28:55],[x[0]*t for t in x[55:79]]));
  assert all(all(any(y)for y in z)for z in X) and expand(X)==M0
  B1={}
  for uu,vv,ww in X:
   V=tuple(vv);C=B1.setdefault(V,{})
   for i,x in enumerate(uu):
    if not x:continue
    for k,y in enumerate(ww):
     if y and i//6!=k//6:C[i,k]=C.get((i,k),0)+x*y
  live=sum(any(x.values())for x in B1.values())
  R.append(dict(kind=l.split()[0],length=length,nonzero_output_line_balances=live,max_coeff=max(abs(h)for x in X for y in x for h in y)))
  if length>60:continue
  Y=lift(X)+[z for i,z in enumerate(original)if i not in P0];assert expand(Y)==expand(original);H=a.out.with_name(a.out.stem+f'-RANK{len(Y)}-EXACT-{len(w)}.json');
  with H.open('x')as fp:json.dump(dict(n=O['n'],m=len(Y),**{c:[z[i]for z in Y]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  w.append(dict(path=str(H),total_rank=len(Y),max_abs=max(abs(v)for t in Y for z in t for v in z),sha256=hashlib.sha256(H.read_bytes()).hexdigest()));
 G=dict(source=str(a.source),lift=str(a.lift),pool=len(M),outcome=[l for l in L if l.startswith(('DONE ','PROFILE '))],verified_states=R,lifted=w,scope='Signed integer plus-and-flip with content/sign normalization and exact reductions. Search starts from true cross-output dependent bridge gadgets and scores irreducible output-line grade balances rather than repeated same-output bridged matrices. Every saved state reexpands the same compact integer tensor; any ≤60 also verified on all raw coefficients of the complete multiplication.'),
 print(G[0]['outcome'],G[0]['lifted'],flush=True)
 with a.out.open('x')as f:json.dump(G[0],f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
