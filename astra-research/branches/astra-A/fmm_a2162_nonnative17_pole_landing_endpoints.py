#!/usr/bin/env python3
'''Regular six-term endpoint landings of the five-term rational curve, exact.'''
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import json
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor
from fmm_a2160_exact_nonnative17_curve import plus,mul,same
from fmm_a2143_open_subtotal_compact_witnesses import soft
from fmm_a2146_open_small_direct_components import chart
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def main():
    F=json.load(open('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'));G=json.load(open('FMM-A2159-nonnative17-atom5-result.json'));I=G['support'];T=[[[Q(v)for v in r]for r in t]for t in zip(*(F[k]for k in 'uvw'))]
    for i in range(3):G['basis'][i]=[[Q(v.get(str(j),0))for j in range(len(T[0][i]))]for v in G['basis'][i]]
    a,b,c,d=G['basis'][0];e,f,g,h=G['basis'][1];x,y,z=G['basis'][2];r=plus(b,a,-1);q=plus(f,g);
    M=[[a,plus(e,q,-1),x],[plus(a,d,-1),q,plus(x,y)],[r,plus(f,h),y],[r,h,z],[mul(a,-1),g,y],[c,g,z]]
    N=[[a,e,x],[mul(a,-1),g,y],[plus(b,d,-1),q,y],[mul(d,-1),q,x],[plus(c,r),g,z],[r,plus(h,g,-1),plus(y,z)]]
    base=exact_tensor([T[i]for i in I]);O=[]
    for tag,S in (('minusone',M),('infty',N)):
        assert exact_tensor(S)==base
        W=[t for i,t in enumerate(T)if i not in I];U=W+S;assert len(U)==18 and exact_tensor(U)==exact_tensor(T)
        X=[]
        for p,q in combinations(range(len(U)),2):
            same_axes=[h for h in range(3)if same(U[p][h],U[q][h])]
            if same_axes and q>=len(W):X.append((p,q,same_axes))
        def bits(v):
            assert all(z.denominator%2 for z in v)
            return sum((z.numerator&1)<<i for i,z in enumerate(v))
        B=[list(map(bits,t))for t in U];d=(12,10,12);S0=[]
        for h in range(3):S0.append(len(soft([t.copy()for t in B],h,d)))
        rec=dict(tag=tag,width=len(U),local=len(S),contacts=X,paired_widths=S0)
        O.append(rec);print(rec,flush=True)
        with Path(f'FMM-A2162-core17-{tag}-landing-EXACT.json').open('x')as file:json.dump(dict(n=list(d),m=len(U),**{h:[[str(v)for v in t[j]]for t in U]for j,h in enumerate('uvw')}),file,separators=(',',':'))
    Path('FMM-A2162-nonnative17-pole-landing-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
