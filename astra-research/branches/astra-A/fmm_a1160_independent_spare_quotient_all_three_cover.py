"""Audit binary cubic slope counts, the lone full-pencil obstruction, and nested containment."""
import itertools,json
from pathlib import Path
import sympy as sp
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank'];d0,d1=map(len,B[0])
X=json.load(open('FMM-A1153-fast-spare-two-missing-slices-1.json')); C=X['candidates'];assert X['full_coverage'] and X['counts']['larger_parent_18']==2
X1=json.load(open('FMM-A1154-nested-rank17-spare-parents.json'));C1=X1['candidates'];assert X1['full_coverage']
D=json.load(open('FMM-A1136-rank18-one-missing-slice-subflats.json'));assert D['complete'] and D['found']==2
A=json.load(open('FMM-A1152-three-outside-spare-cover-base.json'))
B0=json.load(open('FMM-A1157-three-outside-spare-cover-nested.json'))
J0=json.load(open('FMM-A1155-spare-projected-pencil-rank-budget-narrow.json'))[0]
U0=json.load(open('FMM-A1140-independent-rank-two-spare-direction-obstruction.json'));assert U0['verified']
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def kill(a,b,i,L,R):
    J=i['bank_indices'];I=set(b['split_A_bank_indices']);assert I.issubset(J)
    assert not any(L*st([sp.Matrix(B[j][0])for j in J if j in I],d0))
    assert not any(R*st([sp.Matrix(B[j][1])for j in J if j not in I],d1))
    return L*a*R.T,L*b0(i)*R.T
def a0(i):return read(i['missing_slice'])
def b0(i):return read(i['second_missing_slice'])
x=sp.symbols('s');out=[]
for nested,P,Q in [(False,C,A),(True,C1,B0)]:
    assert len(P)==len(Q)
    for i,(c,z)in enumerate(zip(P,Q)):
        assert i==z['index'] and c['bank_indices']==z['bank_indices']
        f,g=a0(c),b0(c);I=c['bank_indices'];H=st([(sp.Matrix(B[j][0])*sp.Matrix(B[j][1]).T).reshape(d0*d1,1)for j in I],d0*d1)
        assert H.rank()==17 and H.row_join(f.reshape(d0*d1,1)).row_join(g.reshape(d0*d1,1)).rank()==19
        proof=z['proof']
        if nested:
            k=c['parent_index'];JJ=D['candidates'][k]['bank_indices']
            R=st([(sp.Matrix(B[j][0])*sp.Matrix(B[j][1]).T).reshape(d0*d1,1)for j in JJ],d0*d1)
            assert R.rank()==18 and R.row_join(H).rank()==18 and R.row_join(f.reshape(d0*d1,1)).row_join(g.reshape(d0*d1,1)).rank()==19
        if proof is not None:
            rows={2:[],3:[]}
            for p in z['witness_rows']:
                A0,B0=kill(f,p,c,read(p['left']),read(p['right']))
                u,v=p['minor'];r=p['degree'];P0=sp.Poly((A0[list(u),list(v)]+x*B0[list(u),list(v)]).det(method='bareiss'),x)
                assert [P0.nth(i)for i in range(r+1)]==[sp.Rational(x)for x in p['coefficients']]
                if not P0.is_zero:rows[r].append(P0)
            for k0 in ([3]if nested else [2,3]):
                D0=rows[k0];assert D0
                q=D0[0]
                for p in D0[1:]:q=sp.gcd(q,p)
                r=q.sqf_part().degree()+int(all(p.degree()<k0 for p in D0))
                assert r<=(0 if k0==2 else 2)
        else:
            assert not nested and i==J0['index']==39
            p=J0['proof'];M,N=kill(f,p,c,read(p['left']),read(p['right']))
            u=M.row_join(N).rank();v=M.col_join(N).rank();r=p['normal_rank_upper']
            assert all((M+j*N).rank()<=r for j in range(r+2))
            assert u+v-r>3
            proof='full-pencil-rank'
        out.append(dict(nested=nested,index=i,proof=proof,verified=True))
    print('GROUP',nested,len(P),flush=True)
d=dict(helpers=Z['helpers'],side=1,verified=True,bulk_cases=len(C),nested_cases=len(C1),checks=out)
with Path('FMM-A1160-independent-all-three-spare-quotient-cover.json').open('x')as file:json.dump(d,file,separators=(',',':'));file.write(chr(10))
print('TOTAL',len(out),flush=True)
