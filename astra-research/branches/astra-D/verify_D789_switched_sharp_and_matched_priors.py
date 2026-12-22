#!/usr/bin/env python3
"""Sharper rational switch, and all 4^6 child translations of the five printed DPS seeds."""
src=__import__('pathlib').Path('verify_D789_switched_frobenius_pressure.py').read_text().split('F0=base')[0]
exec(src)
H=(0,2,3,1,0,1,2)
sharper=base(F(887,798),F(89,96))
def weight_table(B):
    ww=[]
    for a,b,c in B:
        t=sum(x*x for x in flat(a))*sum(x*x for x in flat(b))
        lo,hi=bounds_sqrt(t,10**15)
        ww.append([(lo*abs(v),hi*abs(v)) for v in flat(c)])
    return ww
w=weight_table(sharper)
vals=[tuple(sum(w[t][j^H[t]][q] for t in range(7)) for q in (0,1)) for j in range(4)]
assert max(v[1] for v in vals)<F('4.475750')
for g0 in range(4):brent([state(t,g0) for t in sharper],2)
# Rebuild prior matrices with their Brent-verified parser.
cmp=Path('verify_D788_DPS_followup_output_comparators.py').read_text().split('rs=[]')[0]
exec(cmp)
SHIFT=list((0,)+s for s in product(range(4),repeat=6))
scale=10**14
from math import floor,ceil
prior=[]
for n in [98,101,102,103,104]:
    mats=matlist(n)
    out={}
    for m in range(3):
        other=[j for j in range(3) if j!=m]
        w=[]
        for i in range(7):
            sqF0=sum(x*x for x in mats[other[0]][i]);sqF1=sum(x*x for x in mats[other[1]][i])
            lo,hi=qi(sqF0*sqF1);lq,hq=sqrtbr(lo)[0],sqrtbr(hi)[1]
            w.append([(floor(scale*lq*absbr(x)[0]),ceil(scale*hq*absbr(x)[1])) for x in mats[m][i]])
        best_L=min(max(sum(w[t][j^s[t]][0] for t in range(7)) for j in range(4)) for s in SHIFT)
        best_U,labels=min((max(sum(w[t][j^s[t]][1] for t in range(7)) for j in range(4)),s) for s in SHIFT)
        out[m]=dict(checked=len(SHIFT),min_upper_witness=labels,minimum_interval=[str(F(best_L,scale)),str(F(best_U,scale))],
                    approximately=[best_L/scale,best_U/scale])
    prior.append(dict(equation=n,switched_optimals=out))
assert min(F(v['minimum_interval'][0]) for a in prior for v in a['switched_optimals'].values())>F('4.6475424')
cert=dict(sharper_seed=['887/798','89/96'],sharper_shifts=H,sharper_exact_bases_checked=4,
          sharper_column_sum_intervals=[[str(a),str(b)] for a,b in vals],
          sharper_column_sum_approx=[float(a) for a,b in vals],
          best_printed_DPS_mu_interval_Frobenius_switches=prior,
          total_checked=len(SHIFT)*len(prior)*3)
Path('verify-D789-switched-sharp-and-matched-priors.json').write_text(json.dumps(cert,indent=2)+'\n')
print(json.dumps(cert))
