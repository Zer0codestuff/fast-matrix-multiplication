"""An exact F66 A-star plus two-defect λ-only C-mask from a compatible dual flag."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from functools import cache
from math import gcd,lcm
from sympy import Matrix
import gzip,sys,json,hashlib,time,subprocess
from E35_C_full_chart import chart
from materialize_band_hole_rankone import basis
from exact_dual_flag_packing import pack
from install_E51_column_aggregate import load,read,normalize,write
HERE=Path(__file__).resolve().parent

def run(src,k,wA,t,J):
 p=Path(src)
 with gzip.open(p,'rt')as f:S,r=load(f);U=tuple(map(read,f));assert len(U)==r
 a,b,c=S;d=a//2;L=d-1;assert S==(2*d,2*d,2*d+1) and 1<=k<=d-4 and k<=wA<=d-1
 J=tuple(J);w=len(J);assert set(J)<=set(range(1,d)) and len(set(J))==w<=t<d and not {2,3}<=set(J)
 H=tuple(range(3,3+k));ri=len(set(H)&set(J));q=2*t+1
 AC=tuple(range(a-wA,a));CS=tuple(range(a-w,a));AR=tuple(range(k-ri))+tuple(CS[-ri:]if ri else ());CR=tuple(range(c-q,c));assert len(set(AR)&set(CS))==ri
 def vec(sz,sparse):return tuple(dict(sparse).get(i,0)for i in range(sz))
 def lam(i):return ((d+i,1),)if i<L else tuple((d+j,-1 if j<L else 1)for j in range(d))
 V=[vec(a,((d,1),(d+h,-1)))for h in H];Y=[vec(a,lam(j))for j in J]
 G,packing=pack(a,[V],[AR],[Y],[CS]);assert G is not None,packing
 G0=G.inv().T.tolist();H0=G.T.tolist()
 s0=sorted(set(H));s0+=sorted(set(range(L))-set(s0))[:wA-k];assert len(s0)==wA
 G1,H1,_=basis(b,AC,[((d+h,1),)for h in s0])
 G2,H2=chart(d)[1::2];T=list(J)+[i for i in range(1,d)if i not in J][:t-w];long={d}|set(T)|{d+i for i in T};assert len(long)==q
 O=[i for i in range(c)if i not in long]+sorted(long);G2=[[R[i]for i in O]for R in G2];H2=[H2[i]for i in O]
 PA={i*b+j for i in AR for j in AC};PC={i*a+j for i in CR for j in CS};masks=PA,set(),PC
 def sparse(M):return [tuple((i,F(v))for i,v in enumerate(R)if v)for R in M]
 Gs=list(map(sparse,(G0,G1,G2)));Hs=list(map(sparse,(tuple(zip(*H0)),tuple(zip(*H1)),tuple(zip(*H2)))))
 @cache
 def tr(k,Y):
    z=(k+1)%3;N=defaultdict(int)
    for i,r in Y:
      x,y=divmod(i,S[z]);
      for j,p in Gs[k][x]:
        for h,w in Hs[z][y]:
          k0=j*S[z]+h
          if k0 not in masks[k]:N[k0]+=r*p*w
    return normalize(N)
 R=[];kill=[];tag=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'-tags.json').read_text());count=Counter();listed=defaultdict(list)
 for i,(z,Q)in enumerate(U):
    f,W=zip(*(tr(k,Y)for k,Y in enumerate(Q)),strict=True)
    D=tuple(k for k in range(3)if not f[k]);
    if D:
      kill.append(i);count[D]+=1;listed[D].append(tag[i]);continue
    R.append((z*f[0]*f[1]*f[2],W))
 cPrice=q*w+2*w*w;ap=k*(3*wA-1);n0=len(R);assert r-n0>=ap+cPrice-ri,(r,n0,ap,cPrice,ri)
 stem=f'{a}x{b}x{c}_m{n0}_Q_B-E35-two-defect-F66-A-lambda-q{q}-w{w}-k{k}-wa{wA}-r{ri}';out=stem+'.txt.gz';h=hashlib.sha256()
 with gzip.GzipFile(filename=out,mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
      def write(self,q):h.update(q);z.write(q)
    f=Sink();f.write(f'FMMQ1 {a} {b} {c} {n0}\n'.encode());
    for weight,Y in R:write(f,weight,Y)
 X=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',out,*[f'{k}:{i}'for k,M in enumerate(masks)for i in sorted(M)]],text=True);V=json.loads(X);assert V['violations']==0
 Path(stem+'.verify.log').write_text(X);J0=dict(shape=S,rank=n0,source=p.name,source_rank=r,short_basis_G0=[[str(v)for v in R]for R in G0],inner_basis_G1=[[str(v)for v in R]for R in G1],long_basis_G2=[[str(v)for v in R]for R in G2],A_holes=sorted(PA),B_holes=[],C_holes=sorted(PC),archive=out,sha256_uncompressed=h.hexdigest(),chosen_A_star_names=H,C_lambda_names=J,C_lower_names=T,matched_labels=ri,guaranteed_rebate=ap+cPrice-ri,known_A_price=ap,known_C_price=cPrice,measured_cuts=[(k,v)for k,v in sorted(count.items())],killed_by_phase=[(k,v)for k,v in sorted(listed.items())],omitted=kill,packing=packing,verification=V)
 Path(stem+'-certificate.json').write_text(json.dumps(J0,indent=2)+'\n');print({k:v for k,v in J0.items()if k not in ('killed_by_phase','omitted','A_holes','C_holes','packing','short_basis_G0','inner_basis_G1','long_basis_G2')},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:5]),tuple(map(int,sys.argv[5].split(','))))
