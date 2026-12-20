"""Enumerate every rank-17 subflat nested in the two rank-18 spare parents."""
import collections,itertools,json,math,time
from pathlib import Path
import flint,sympy as sp
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank']
R=json.load(open('FMM-A1136-rank18-one-missing-slice-subflats.json'));assert R['complete'] and R['found']==2
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def piv(M):
    Q,r=flint.fmpq_mat(write(M)).rref()
    return [next(j for j in range(Q.ncols())if Q[i,j])for i in range(r)]
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
S=st(Y.columnspace(),Y.rows);XS=write(X);YS=write(S)
d1,d2=map(len,B[0]);Q=st([(sp.Matrix(x)*sp.Matrix(y).T).reshape(d1*d2,1)for x,y in B],d1*d2)
I=piv(X);M=Q[:,I]*X[:,I].inv()*S
missing=[write(M[:,j].reshape(d1,d2))for j in range(M.cols)]
stats=collections.Counter();out=[];seen=set()
deadline=time.monotonic()+120;complete=True
for j0,p in enumerate(R['candidates']):
    H=X[:,p['bank_indices']];assert H.rank()==18
    D=st(H.T.nullspace(),H.rows).T
    G=[j for j in range(X.cols)if not any(D*X[:,j])]
    U=X[:,G];W=st(U.nullspace(),U.cols).T
    assert W.cols==len(G) and W.rows==len(G)-18
    d=math.lcm(*(int(sp.denom(x))for x in W));A=[[int(x*d)for x in r]for r in W.T.tolist()]
    for size in range(1,W.rows+2):
      for I0 in itertools.combinations(range(len(G)),size):
        if time.monotonic()>deadline:complete=False;break
        T=flint.fmpz_mat([A[i]for i in I0]).T if False else flint.fmpz_mat([[A[i][j]for i in I0]for j in range(W.rows)])
        N,k=T.nullspace();stats['circuit_checks']+=1
        if k!=1 or any(int(N[i,0])==0 for i in range(size)):continue
        C0=[j for i,j in enumerate(G)if i not in I0];M0=X[:,C0]
        M=flint.fmpq_mat([[row[j]for j in C0]+y for row,y in zip(XS,YS)]);N,r=M.rref()
        K=[next(j for j in range(N.ncols())if N[i,j])for i in range(r)]
        bank=[C0[j]for j in K if j<len(C0)];s=[j-len(C0)for j in K if j>=len(C0)]
        assert len(bank)==17
        if len(s)!=2:
            stats['other_intersection']+=1;continue
        key=tuple(tuple(r)for r in X[:,bank].T.rref()[0].tolist()if any(r))
        if key in seen:continue
        seen.add(key);out.append(dict(parent_index=j0,bank_indices=bank,rank=17,target_intersection=11,
                         missing_slice=missing[s[0]],second_missing_slice=missing[s[1]],omitted_bank_slots=[G[i]for i in I0]))
        stats['rank17_subflats']+=1
      if not complete:break
    print('PARENT',j0,len(G),dict(stats),flush=True)
d=dict(helpers=Z['helpers'],axis=1,found=len(out),counts=dict(stats),full_coverage=complete,candidates=out)
with Path('FMM-A1154-nested-rank17-spare-parents.json').open('x')as file:json.dump(d,file,separators=(',',':'));file.write(chr(10))
print({k:v for k,v in d.items()if k!='candidates'},flush=True)
