"""Verify direct and scalar charges of all proper sharp two-plus envelopes;
reuse previously certified literal cores, or recompute commutators exactly."""
from pathlib import Path
import itertools as it,json,collections as co,random
from flint import fmpq as Q,fmpq_mat as M,nmod_mat as NM
from fmm_a1733_reciprocal_one_plus_exact_rank_replay import read,data,get,flat,cert
from fmm_a1759_sharp_rational_two_plus_frontier import bit3,add3,independent3
def file(x):return json.loads(Path(x).read_text())
def main():
 rr=random.Random(1763)
 # Independent finite-field engine; compare bitplane elimination to FLINT.
 for t in range(250):
    m=rr.randint(1,14);n=rr.randint(2,36)
    G=[[rr.randrange(3)for _ in range(n)]+[0]*(36-n)for _ in range(m)]
    B=[bit3(list(map(Q,x)))for x in G]
    assert independent3(B,[],m)==(NM(G,3).rank()==m)
 S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=file('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json')[0]['packet']
 R=file('FMM-A1759-sharp-rational-two-plus-frontier-result.json');assert R['total']==R['complete']==14154 and sum(x[1]for x in R['closures'])==14154
 Q0=file('FMM-A1762-sharp-two-plus-literal-cores-result.json')['peels'];expected={tuple(x[0])for x in Q0}
 X={}
 for fname,key,index in [
    ('FMM-A1733-reciprocal-one-plus-exact-rank-replay-result.json','small','Z'),
    ('FMM-A1728-reciprocal14-exact-strassen-tail-replay-result.json','physical','indices'),
    ('FMM-A1752-independent-small-core-affine-minor-replay-result.json',None,'I')]:
    Y=file(fname)
    for t in Y if key is None else Y[key]:X[tuple(t[index])]=fname
 rank=lambda h,J:M([get(S,i,h)for i in J]).rank()if J else 0
 for I in P:
    assert max(flat(data(S,I),h)for h in range(3))==len(I)
 E={};C=co.Counter();actual=set()
 for I,k,o in R['closures']:
    if len(I)==len(P):C['global_start']+=k;continue
    D=[list(P[i])for i in I];U=tuple(sorted(it.chain.from_iterable(D)));C['proper_envelope']+=1
    while U:
       if U in E:break
       r=[rank(h,U)for h in range(3)]
       j=next((i for i in U if sum(rank(h,tuple(j for j in U if j!=i))<r[h]for h in range(3))>=2),None)
       if j is not None:
          U=tuple(i for i in U if i!=j);D=[[i for i in J if i!=j]for J in D];D=[J for J in D if J];continue
       F0=next((V for V in D if all(rank(h,V)+rank(h,[j for j in U if j not in V])==r[h]for h in range(3))),None)
       if F0 is None:break
       assert max(flat(data(S,F0),h)for h in range(3))==len(F0)<=3
       D.remove(F0);U=tuple(j for j in U if j not in F0)
    actual.add(U)
    if not U or U in E:continue
    assert U in expected
    if U in X:E[U]=dict(reference=X[U]);continue
    E[U]=cert(data(S,U),len(U))
 assert actual==expected and C['global_start']==4977
 nv=[(I,Z)for I,Z in E.items()if 'reference' not in Z]
 print('proper exact envelopes',C['proper_envelope'],'global starts unclosed',C['global_start'],'residual sizes',dict(co.Counter(map(len,actual))),
       'new direct commutator/flattening certificates',len(nv),flush=True)
 with Path('FMM-A1763-sharp-frontier-rank-replay-result.json').open('x')as f:json.dump(dict(tally=C,physical=[[I,Z]for I,Z in E.items()]),f,indent=2)
if __name__=='__main__':main()
