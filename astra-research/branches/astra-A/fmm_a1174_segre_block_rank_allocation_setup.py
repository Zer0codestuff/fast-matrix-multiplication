"""Exact direct sum and dual-subset diagnostics for the complete Segre chart."""
import itertools,json
from pathlib import Path
import sympy as sp
A=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
B=json.load(open('FMM-A1163-merged-saturated-segre-bank-1.json'))
def cols(xs,n): return sp.Matrix.hstack(*xs) if xs else sp.zeros(n,0)
def dy(u,v):return (sp.Matrix(u)*sp.Matrix(v).T).reshape(len(u)*len(v),1)
def cli(X):return [[str(t)for t in r]for r in X.tolist()]
d=len(B['bank'][0][0])*len(B['bank'][0][1])
V=cols([dy(u,v)for u,v in B['bank']],d)
X=sp.Matrix(B['bank_coordinates']).applyfunc(sp.Rational)
Y=sp.Matrix(B['target_coordinates']).applyfunc(sp.Rational)
J=list(X.rref()[1]); E=V[:,J]*X[:,J].inv()
assert E*X==V
I=list(E.T.rref()[1]); Ei=E[I,:].inv()
F0=[cols([dy(u,v)if k==0 else dy(v,u)for v in VV],d) for k,u,VV in A['families']]
F0 += [dy(u,v) for u,v in A['isolated']]
F=[Ei*W[I,:] for W in F0]
assert [E*D for D in F]==F0
P=cols(F,E.cols);K=cols(P.nullspace(),P.cols)
assert any(K)
group=[];offset=0
for D in F:
    group.append(list(range(offset,offset+D.cols)));offset+=D.cols
assert offset==P.cols==31 and K.cols==8
R=list(range(len(group)))
def f(i):
    while R[i]!=i:i=R[i]
    return i
def link(i,j):
    R[f(i)]=f(j)
patterns=[]
for c in range(K.cols):
    s=[i for i,G in enumerate(group)if any(K[j,c]for j in G)]
    patterns.append(s)
    for i in s[1:]:link(i,s[0])
groups={}
for i in range(len(group)):groups.setdefault(f(i),[]).append(i)
L=[g for g in groups.values()]
L.sort(key=lambda g:(len(g),g))
base=[]
for g in L:
    H=cols([F[i]for i in g],E.cols)
    J=list(H.rref()[1]);base.append(H[:,J])
D=cols(base,E.cols);assert D.rows==D.cols and D.det()
P0=D.inv()*P;Y0=D.inv()*Y
blocks=[]
o=0
for s,M in zip(L,base):
    js=sum([group[j]for j in s],[])
    idx=list(range(o,o+M.cols));o+=M.cols
    block=P0[idx,js];target=Y0[idx,:]
    I=list(target.rref()[1]);target=target[:,I]
    v=[len(group[i])for i in s]
    K0=cols(block.nullspace(),block.cols)
    assert block.cols==sum(v)
    print(s,'capacities',v,'L',block.rows,'S',target.cols,'ker',K0.cols,flush=True)
    bs=[]
    for i,W in zip(s,v):
        c0=0 if not bs else bs[-1][-1]+1
        bs.append(list(range(c0,c0+W)))
    cut=[]
    # Exhaust every subset inside each component; capacities outside cannot help it.
    for m in range(1,1<<len(s)):
        ix=[i for i in range(len(s))if m>>i&1]
        js=sum([G for i,G in enumerate(bs)if not(m>>i&1)],[])
        temp=block[:,js]
        lo=temp.row_join(target).rank()-temp.rank()
        cut.append([m,lo])
    ns=list(itertools.product(*[range(x+1)for x in v]))
    ok=[q for q in ns if all(sum(q[j]for j in range(len(q))if m>>j&1)>=lo for m,lo in cut)]
    lo=min(map(sum,ok))
    opts=[q for q in ok if sum(q)==lo]
    print('cut LB',lo,'count',len(opts),'patterns',opts[:12],flush=True)
    blocks.append(dict(indices=s,capacities=v,block=cli(block),target=cli(target),kernel=cli(K0),cut=cut,cut_LB=lo,cut_patterns=opts))
o=dict(Lrank=P.rows,full_slots=P.cols,Srank=Y.cols,rows=group,kernel_patterns=patterns,upper_original=21,
       direct_sum_cuts_LB=sum(x['cut_LB']for x in blocks),blocks=blocks)
print('direct sum cuts LB',o['direct_sum_cuts_LB'],flush=True)
with Path('FMM-A1174-segre-block-rank-allocation-setup.json').open('x')as file:
    json.dump(o,file,separators=(',',':'));file.write('\n')
