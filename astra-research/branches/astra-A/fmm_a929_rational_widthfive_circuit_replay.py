"""Independent FLINT check of every circuit and every double-cover candidate."""
import collections,itertools,math,json
from pathlib import Path
import flint
def read(k):
    z=list(map(int,Path(f'tmp/FMM-A925-sparse-circuit-input-axis{k}.txt').read_text().split()))
    n,d,m=z[:3];ids=z[3:3+n];Y=z[3+n:3+n+n*d]
    return {i:Y[j*d:(j+1)*d]for j,i in enumerate(ids)}
W=[read(i)for i in range(3)]
def rank(k,J):
    return flint.fmpz_mat([W[k][i]for i in J]).rank() if J else 0
count=[]
for k in range(3):
    s=Path(f'FMM-A926-rational-axis{k}-circuits-summary.log').read_text().splitlines()
    assert s[-1].startswith('FINAL complete roots 0 299 of 299')
    A={tuple(sorted(map(int,l.split()[1:])))for l in s if l.startswith('circuit ')}
    for J in A:
        assert rank(k,J)==len(J)-1
        assert all(rank(k,J[:i]+J[i+1:])==len(J)-1 for i in range(len(J)))
    count.append(len(A))
    print(k,'exact circuits independently rank checked',len(A),flush=True)
rest=[]
for h in (4,5):
    s=Path(f'FMM-A927-rational-double-cover-h{h}-complete.log').read_text().splitlines()
    A={tuple(map(int,l.split()[1:]))for l in s if l.startswith('candidate ')}
    assert s[-1].startswith(f'FINAL complete h {h} roots 299')
    assert len(A)=={4:69,5:395}[h]
    if h==4:
        b=Path('FMM-A858-rational-width4-unpeelable-summary.log').read_text().splitlines()
        assert A=={tuple(map(int,l.split()[1:]))for l in b if l.startswith('open ')}
    Q=collections.Counter()
    for J in A:
        D=tuple(rank(k,J)for k in range(3))
        assert all(sum(rank(k,J[:i]+J[i+1:])<D[k]for k in range(3))<2 for i in range(len(J)))
        Q[D]+=1
    rest.append(dict(h=h,candidates=len(A),rank_patterns=[[*J,n]for J,n in sorted(Q.items())]))
    print(h,len(A),'patterns',dict(Q),flush=True)
with Path('FMM-A929-rational-widthfive-circuit-replay.json').open('x')as file:
    json.dump(dict(circuits=count,candidates=rest,counts_origin='exact integer rational quotient columns'),file,indent=2);file.write('\n')
