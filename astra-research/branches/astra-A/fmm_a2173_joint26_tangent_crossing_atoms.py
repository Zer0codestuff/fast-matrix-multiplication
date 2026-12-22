#!/usr/bin/env python3
'''Search genuinely coupled characteristic-zero tangents of the aligned joint26 chart.'''
from pathlib import Path
from itertools import product
import json
from fractions import Fraction as Q
from flint import fmpz_mat as IM
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2150_rational_actual_compact_cores import elim
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic
from fmm_a2171_joint_nonnative_cores_union import chart,embed
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat,primitive

def main():
 src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));assert src==Z[0]['source']==Z[1]['source'];F0=[[[Q(v.get(i,0))for i in range(36)]for v in t]for t in F];U=sorted(set(Z[0]['active']+Z[1]['active']));V=[F0[i]for i in U];L=[elim([vec_dic(t[h])for t in V])for h in range(3)];d=[len(x)for x,R in L];T0=exact_tensor(V)
 def cr(F):
    W=[]
    for t in F:
        v=[]
        for h,(D,R)in enumerate(L):
            x,u=R(vec_dic(t[h]));assert not x;v.append([u.get(i,Q(0))for i in range(len(D))])
        W.append(v)
    return W
 R=[]
 for k,name in [(0,'FMM-A2166-alt23-scan0-r22-verified-Q.json'),(1,'FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'),(1,'FMM-A2160-core17-param--2-1-exact.json')]:
    fixed=[i for i in U if i not in set(Z[k]['active'])];F=[F0[i]for i in fixed]+embed(chart(name),Z[k]['bases']);assert len(F)==26 and exact_tensor(F)==T0;F=cr(F)
    P,I=varidx(F);J,D=jac(F,d,I);V0,n=J.nullspace();N=[primitive([int(V0[j,i])for j in range(len(I))])for i in range(n)];S=flips(F,I,P);Fl=mat([a for *b,a in S],len(I));fr=Fl.rank();assert all(not x for x in (J*IM(N).transpose()).entries())
    N0=[];cross=[]
    for v in N:
        if mat([*[x[-1]for x in S],v],len(I)).rank()>fr:
            h=sorted({x[0]for x,z in zip(I,v)if z});N0.append((len(h),h,v));
            if any(j<len(fixed)for j in h)and any(j>=len(fixed)for j in h):cross.append(h)
    N0.sort();Z0=dict(seed=name,fixed=fixed,active=U,dims=d,tangent=n,flip_tangent=fr,all_nonflip_supports=[x[1]for x in N0],nonflip_crossing_supports=cross,variables=I,nonflip_short=[x[2]for x in N0[:14]],tape=[[[str(x)for x in v]for v in t]for t in F]);R.append(Z0)
    print({k:v for k,v in Z0.items()if k not in ('variables','nonflip_short','tape')},flush=True)
 Path('FMM-A2173-joint26-tangent-crossing-atoms-result.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':main()
