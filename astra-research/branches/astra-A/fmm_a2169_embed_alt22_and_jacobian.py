#!/usr/bin/env python3
'''Embed and independently replay the nonnative 22 core after rational contacts.'''
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict,Counter
import json,hashlib
from flint import fmpz_mat as IM
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2150_rational_actual_compact_cores import elim
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic
from fmm_a2130_independent_lifted_width8_exact import replay
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat,primitive

def main():
 p='FMM-A2166-alt23-scan0-r22-verified-Q.json';I0=json.load(open(p));Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))[0];assert Z['k']==22
 T=[[[Q(v)for v in r]for r in t]for t in zip(*(I0[k]for k in 'uvw'))];G=[[[Q(v)for v in r]for r in t]for t in Z['terms']];assert len(T)==22 and exact_tensor(T)==exact_tensor(G)
 C=[]
 P0=[(0,1),(2,3),(5,6),(7,8),(11,12,13),(14,15,16),(17,18),(19,20)];A0=set(i for q in P0 for i in q);P0.extend((i,)for i in range(22)if i not in A0)
 for w in P0:C.append([elim([vec_dic(G[i][h])for i in w])[1]for h in range(3)])
 cross=[i for i,t in enumerate(T)if not any(all(not f(vec_dic(v))[0]for f,v in zip(P,t))for P in C)]
 src,F=next(load());assert src==Z['source'];H=[[[Q(u.get(j,0))for j in range(36)]for u in t]for i,t in enumerate(F)if i not in set(Z['active'])];B=[[{int(i):Q(z)for i,z in D.items()}for D in v]for v in Z['bases']]
 for t in T:
  H.append([[sum(p*B[h][l].get(j,0)for l,p in enumerate(t[h]))for j in range(36)]for h in range(3)])
 assert len(H)==153 and replay(H)==46656
 level=max(abs(z)for t in H for u in t for z in u);isint=all(z.denominator==1 for t in H for u in t for z in u)
 fn=Path('FMM-A2169-6square-153-from-alternate22-exact.json');fn.write_text(json.dumps(dict(n=[6,6,6],m=153,**{k:[[int(x)if isint else str(x)for x in t[h]]for t in H]for h,k in enumerate('uvw')}),separators=(',',':'))+'\n')
 P,I=varidx(T);J,Jcols=jac(T,Z['dims'],I);V,k=J.nullspace();N=[primitive([int(V[j,i])for j in range(len(I))])for i in range(k)]
 D=flips(T,I,P);Fl=mat([a for *b,a in D],len(I));fr=Fl.rank();assert all(not x for x in (J*IM(N).transpose()).entries())
 H0=[]
 for v in N:
  if mat([*[x[-1]for x in D],v],len(I)).rank()>fr:H0.append(v)
 H0.sort(key=lambda v:len({p[0]for p,x in zip(I,v)if x}));res=dict(source=p,d=Z['dims'],n=22,jrank=len(I)-k,tangent=k,flip_tangent=fr,variables=I,nonflip_short=H0[:18],cross=cross,full_tape=fn.name,sha=hashlib.sha256(fn.read_bytes()).hexdigest(),height=str(level),integral=isint,coefficients=46656)
 Path('FMM-A2169-alternate22-component-replay-result.json').write_text(json.dumps(res,separators=(',',':'))+'\n');print({k:v for k,v in res.items()if k not in ('variables','nonflip_short')},flush=True)
if __name__=='__main__':main()
