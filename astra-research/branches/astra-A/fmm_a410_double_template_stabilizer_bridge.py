"""Try exact full-family transport of four-helper double shifts into A403."""
from pathlib import Path
from itertools import combinations
import argparse,json,subprocess
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a342_quadruple_projection_reduction import xor,reduce_coeff

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('quotient',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=30);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=next(iter(read(Path(Z['source']))));C=[basis(T[i][j] for i in Z['packet'])for j in range(3)];G=json.loads(a.quotient.read_bytes());S=[int(w,16)for w in G['image_rows']];assert len(S)==14;K=G['raw_pivots'];
 def compress(x,i):return sum(((x>>j)&1)<<k for k,j in enumerate(K[i]))
 vars=[]
 for q in Z['cases'][5:]:
  J=q['helpers'];W=[T[j][2]for j in J];Wq=[red(C[2],x)for x in W];
  for I in combinations(range(4),2):
   B=[Wq[i]for i in I];
   if len(basis(B))!=2:continue
   tail=[]
   for j,x in enumerate(Wq):
    h=reduce_coeff(B,x);v=W[j]^xor(W[I[k]]for k in pos(h));assert red(C[2],v)==0
    if v:
     assert red(C[1],T[J[j]][1])==0;tail.append((compress(T[J[j]][1],1),compress(v,2),J[j]))
   assert len(tail)==2
   for t0 in (297,302):
    for order in (tail,tail[::-1]):
     goal=[(compress(T[t0][1],1),compress(0x20,2)),(compress(T[305][1],1),compress(0x80000,2))];vars.append(dict(helpers=J,killed=[J[i]for i in I],ordered_input=order,goal=goal,target=t0))
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(*S,file=fp);print(len(vars),file=fp)
  for r in vars:
   I=r['ordered_input'];J=r['goal'];print(*(x for i in range(2)for x in (I[i][0],I[i][1],J[i][0],J[i][1])),file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a410_double_template_stabilizer_bridge',str(a.seconds),'2048'],stdin=fp,capture_output=True,text=True,timeout=a.seconds+9,check=True)
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();B0={}
 for i,x in enumerate(S):
  h=1<<i
  while x:
   j=(x&-x).bit_length()-1
   if j not in B0:B0[j]=(x,h);break
   v,r=B0[j];x^=v;h^=r
  assert x
 def repr(x):
  h=0
  while x:
   j=(x&-x).bit_length()-1;v,r=B0[j];x^=v;h^=r
  return h
 def app(B,h):return xor(B[j]for j in pos(h))
 F=[]
 for l in L:
  if not l.startswith('bridge '):continue
  q,W0,*U=map(int,l.split()[1:]);W=[W0>>(8*i)&255 for i in range(8)];assert len(basis(U))==7 and len(basis(W))==8
  H=[repr(xor(sum(app(W,1<<(j%8))<<(8*i)for i in pos(U[j//8]))for j in pos(x)))for x in S];assert len(basis(H))==14
  D=vars[q]
  for (v,w,_),(vp,wp)in zip(D['ordered_input'],D['goal']):
   assert app(W,w)==wp and all((v>>i&1)==((h&vp).bit_count()%2)for i,h in enumerate(H))
  F.append(dict(recipe=q,**D,U=U,W=W))
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.quotient),recipes=vars,bridges=F,log_summary=L[-2:],scope='All displayed bridges transported whole two-shift families by explicit verified invertible modal maps. Failure to find a bridge is not a negative result: stabilizer enumeration may be capped. A proved bridge joins A403 nonzero and A352 zero/single classes.'),fp,indent=2);fp.write('\n')
 print(dict(bridges=len(F),coverage=sorted({tuple(x['helpers'])for x in F}),summary=L[-2:]),flush=True)
if __name__=='__main__':main()
