"""Both small affine contradictions and the two-slope row union in the last plane."""
import json,itertools
from pathlib import Path
import sympy as sp
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
A=(json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c0.json'))+
   json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c12.json')))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
E=sp.Matrix(G['lattice_basis']).T
x=sp.symbols('y:20');s,t=x[-2:]
out=[]
for k in range(3):
    D=rq(A[k]['gauge'])
    assert A[k]['case']==k and D.cols==20 and D.rank()==20
    M=(E*D*sp.Matrix(x)).reshape(15,11).subs(s,1)
    I,J=[1,3],[6,10]
    P=M[I,J]
    assert sp.expand(P.det())==-1
    R=(M+M[:,J]*P.adjugate()*M[I,:]).applyfunc(sp.expand)
    if k:
        B=json.load(open(f'FMM-A1206-four-exterior-rank3-small-Schur-case{k}-s1.json'))
        assert B['pivot']==[I,J]
        subs={}
        for I0,J0,y,v,f in B['steps']:
            q=sp.expand(R[I0,J0].det().subs(subs))
            assert q and sp.expand(q-sp.sympify(f))==0
            u,v=sp.Symbol(y),sp.sympify(v)
            assert q.free_symbols=={u}
            assert q.as_poly(u).degree()==1 and sp.expand(q.subs(u,v))==0
            subs[u]=v
        I0,J0,w=B['constant_minor']
        cert=sp.expand(R[I0,J0].det().subs(subs))
        assert not cert.free_symbols and cert and cert==sp.sympify(w)
        out.append(dict(case=k,clauses=len(B['steps'])+1,constant=str(cert)))
        print(out[-1],flush=True)
        continue
    a=x
    # If y13≠0, residual row10 has nonzero col2, zero col0, and col4=-col2.
    # Proportionality of row5/6 to it forces y9=0 and y9=-1.
    assert R[10,2]==-a[13] and R[10,0]==0 and R[10,4]==a[13]
    assert R[5,0]==a[9] and sp.expand(R[6,4]+R[6,2])==a[9]+1
    # y13=0: residual pivot (6,4)=1. Rows with zero column 4 must vanish.
    r=R.subs(a[13],0)
    assert r[6,4]==1 and all(r[i,4]==0 for i in [0,2,7,9,10,11,12,13,14])
    assert [r[13,1],r[13,5],r[9,1],r[9,3],r[10,5],r[12,5],r[14,5],r[14,3]]==[
        a[0],a[1],a[0]+a[8],a[0]+a[16]+a[8],a[1]+a[11]+a[16],a[1]+a[6],a[15]+a[16]-1,a[10]-a[15]-a[16]+t]
    subs={a[13]:0,a[0]:0,a[1]:0,a[8]:0,a[16]:0,a[11]:0,a[6]:0,a[15]:1,a[10]:1-t}
    r=R.subs(subs).applyfunc(sp.expand)
    assert [r[0,8],sp.expand(r[2,7]-r[7,7]),r[11,1],r[11,0]]==[a[17]-t,2*t-2*a[5],-a[14]-t,a[12]+a[14]+t+1]
    subs.update({a[17]:t,a[5]:t,a[14]:-t,a[12]:-1})
    r=R.subs(subs).applyfunc(sp.expand)
    assert [r[4,0],r[5,0],r[6,0],r[4,4],r[5,4]]==[-t,a[9],a[9],a[7],a[7]]
    subs[a[9]]=-t
    def u(j):return sp.eye(11)[j,:]
    AV=u(0)-u(1)+u(2)-u(3); BV=u(4)-u(5)+u(9)
    CV=u(0)+u(3)-u(4)-u(5)+u(6)+u(7)-u(8)
    old=M.subs(subs).applyfunc(sp.expand)
    B0=(R[6,:].subs(subs)-(-t*AV+BV)).applyfunc(sp.expand);assert B0==sp.zeros(1,11)
    assert old[3,:]==a[3]*AV+t*u(7)-u(10)
    assert (old[1,:]-old[3,:]).applyfunc(sp.expand)==CV+a[2]*BV+a[4]*u(10)
    ts=sp.Symbol('v')
    W=sp.Matrix.vstack(-t*AV+BV,-ts*AV+BV,a[3]*AV+t*u(7)-u(10),
                      sp.Symbol('w')*AV+ts*u(7)-u(10),CV+a[2]*BV+a[4]*u(10))
    K=[0,4,6,7,10]
    z=sp.factor(W[:,K].det())
    assert z in ((t-ts)**2,-(t-ts)**2)
    out.append(dict(case=k,rank3_row_union_minor=str(z),columns=K,uniform_nonzero_common_slope=True))
    print(out[-1],flush=True)
with Path('FMM-A1207-independent-four-exterior-rank3-rowspace-certificate.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
