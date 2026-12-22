#!/usr/bin/env python3
"""Exact lower/upper certificates for mixed one/two/unbounded-Gray-packet masks."""
from pathlib import Path
from fractions import Fraction as Q
import contextlib,io,json,re
from itertools import product
p=Path(__file__).parent
con=json.loads((p/'F601_LAMBDA5_EXACT_BRACKET.json').read_text())
l,h=Q(con['lambda_low']),Q(con['lambda_high'])
lo,hi=tuple(map(Q,con['weight_low'])),tuple(map(Q,con['weight_high']))
def poly(x):return x**7-19*x**5-6160*x*x+22864
assert poly(l)<0<poly(h) and l*l>19
raw={}
for line in (p/'F601_GRAY_EXACT_ALL_COUNTS.tsv').read_text().splitlines():
    d,s,tid,*hist=map(int,line.split())
    raw[d,s]=(tid,tuple(hist))
states=sorted(s for d,s in raw if d==1)
assert len(states)==2397 and len(raw)==9*len(states)
marker=(0,2,3)
def enc(A):return (A[0]<<8)|(A[1]<<4)|A[2]
start=[enc([15^(1<<m if q>>(2-g)&1 else 0) for g,m in enumerate(marker)]) for q in range(8)]
def val(c,r):return sum(x*y for x,y in zip(c,r))
def check_lower(hist,d,q):
    b=q.bit_count()
    if d==5 and q==0 and hist==(6160,5232,0,0):
        # lambda^5=6160+5232*18/(lambda²-19)
        assert 6160*19-5232*18==22864
        return
    if d==2 and b==1 and hist==(18,19,0,0):return
    if d==1 and ((b==2 and hist==(2,2,0,0)) or (b==3 and hist==(2,0,0,0))):return
    assert val(hist,lo)>h**d*hi[b],(hist,d,q,float(val(hist,lo)-h**d*hi[b]))
for d in range(1,6):
    for q,s in enumerate(start):
        check_lower(raw[d,s][1],d,q)
# F(v5) >= lambda v5 componentwise, so positive homogeneity and monotonicity cover every d>=5.
growth_margin=None
for s in states:
    old=raw[5,s][1];new=raw[6,s][1]
    diff=val(new,lo)-h*val(old,hi)
    assert diff>0,(s,old,new,float(diff))
    growth_margin=diff if growth_margin is None else min(growth_margin,diff)

# Entire two-level arbitrary permutations/full-gauge hierarchical catalogue was minimized exactly by C++.
text2=(p/'F601_STRIDE2_AT_LAMBDA5_EXACT.txt').read_text()
m2={}
for line in text2.splitlines():
    m=re.match(r'q (\d+) count (\d+) cache \d+ improvements \d+ best (\d+) (\d+) (\d+) (\d+) equal \d+$',line)
    if m:
        q,N,*hist=map(int,m.groups());assert N==24**3*1197;m2[q]=tuple(hist)
assert len(m2)==8
for q,hist in m2.items():check_lower(hist,2,q)

# Arbitrary dyadic proper rank7 and projected-rank lower budgets; compare all possible cheap histograms.
pure=[(0,-19,0,1),(0,18,0,0),(-2,0,2,0),(-38,0,2,0)]
LP=[l**i for i in range(8)];HP=[h**i for i in range(8)]
R=[7,6,6,4,6,4,4,2]
witness1={}
for q in range(8):
    flags=[t for t in range(8) if not q&t]
    budgets=[([i for i,f in enumerate(flags) if not f&t],R[q|t]) for t in flags]
    tar=(0,)+pure[q.bit_count()]
    porder=[pure[f.bit_count()] for f in flags]
    def priced_ge(hc):
        c=[sum(n*x[j] for n,x in zip(hc,porder)) - tar[j] for j in range(4)]
        c.append(-tar[4])
        if not any(c):return True
        mn=sum(k*(LP[i] if k>=0 else HP[i]) for i,k in enumerate(c))
        mx=sum(k*(HP[i] if k>=0 else LP[i]) for i,k in enumerate(c))
        if mn>0:return True
        if mx<0:return False
        raise AssertionError(('unresolved polynomial sign',hc,c))
    out=[]
    def visit(a):
        i=len(a)
        if any(sum(a[j] if j<i else R[q] for j in js)<need for js,need in budgets):return
        if i==len(flags):
            out.append(a);return
        for n in range(R[q]+1):
            b=a+[n]
            if priced_ge(b):break
            visit(b)
    visit([])
    assert all(max(v)<R[q] for v in out)
    # These are precisely in the impossible classes already excluded by F590.
    if q==0:
        assert all(sum(v)==7 and any(n and f.bit_count()>1 for f,n in zip(flags,v)) for v in out)
    elif q.bit_count()==1:
        assert all(tuple(v) in ((4,0,0,2),(3,1,1,1)) for v in out)
    else: assert not out
    witness1[q]=out

# Independently instantiate selected gauges used by the winning 5-bit Gray program.
with contextlib.redirect_stdout(io.StringIO()):
 from F593_materialize_stride2_masks import make,supports
co=json.loads((p/'F588_MASK_AUTOMATA_SCREEN.json').read_text())
gl=json.loads((p/'F588_ALL_STRASSEN_GL2_SUPPORTS.json').read_text())
T=[co['templates'][0]]+[x for x,w in gl['patterns']]
def decode(s):return (s>>8,s>>4&15,s&15)
def trans(P,a,mark):
    dest=0
    for s in range(4):
        if a>>s&1:
            V=sum(1<<(c^s) for c in range(4) if P>>c&1)
            if s==0:V&=~(1<<mark)
            dest|=V
    return dest
def alive(P):
    return any(P[0]>>(2*i+k)&1 and P[1]>>(2*k+j)&1 and P[2]>>(2*j+i)&1 for i,k,j in product((0,1),repeat=3))
memo={}
def building(d,s):
    if (d,s) in memo:return memo[d,s]['hist']
    id,expected=raw[d,s];P=decode(s);out=[0]*4;children=[]
    for row in T[id]:
        if d==1:
            U=[a&b for a,b in zip(row,P)]
            if all(U):
                f=sum(a==(1<<m) for a,m in zip(U,marker));out[f]+=1;children.append(f)
            else:children.append(None)
        else:
            Y=tuple(trans(P[g],row[g],marker[g]) for g in range(3))
            if alive(Y):
                new=enc(Y);hh=building(d-1,new);children.append(new)
                out=[a+b for a,b in zip(out,hh)]
            else:children.append(None)
    assert tuple(out)==expected
    memo[d,s]={'remaining':d,'state':s,'template':id,'children':children,'hist':out}
    return out
assert building(5,4095)==[6160,5232,0,0]
gauge_ids=sorted({x['template'] for x in memo.values()})
eq=0
for id in gauge_ids:
    terms=make(id);assert supports(terms)==tuple(tuple(v) for v in T[id])
    for a,b,c in product(range(4),repeat=3):
        i,k=divmod(a,2);l0,j=divmod(b,2);jj,ii=divmod(c,2)
        assert sum(u[a]*v[b]*w[c] for u,v,w in terms)==int(i==ii and j==jj and k==l0)
        eq+=1

out={'minimizer_algebraic_base_polynomial':'lambda^7-19 lambda^5-6160 lambda^2+22864',
     'gray_root_hist':[6160,5232,0,0],'dyadic_strict_candidates_excluded_by_F590':witness1,
     'all_unbounded_gray_packet_growth_certificate_states':len(states),
     'minimum_finite_growth_margin_at_5_to_6':str(growth_margin),
     'root_packet_dynamic_states':len(memo),'root_packet_used_template_ids':gauge_ids,
     'independent_exact_Brent_rows_in_all_used_gauges':eq,
     'stride2_best_hist':m2}
(p/'F602_COMPOSITE_ARCHITECTURE_OPTIMALITY_EXACT.json').write_text(json.dumps(out,indent=1)+'\n')
(p/'F602_GRAY_STRIDE5_ROOT_POLICY_DAG.json').write_text(json.dumps(list(memo.values()),indent=1)+'\n')
print(json.dumps(out,indent=1))
