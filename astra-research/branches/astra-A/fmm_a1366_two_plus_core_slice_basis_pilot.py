"""Small connected-two-plus packet pilot: exact matched slice-factor CP constructions."""
import itertools as it,json,collections as co
from fractions import Fraction as Q
from pathlib import Path
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import addatom
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1241_u5_one_external_direction import bitrank
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue

def choose(B,kmax):
    n=len(B); E=[]
    for k in range(1,min(kmax,n)+1):
        for I in it.combinations(range(n),k):
            D=sum(1<<j for j in I); M=[0]*len(B[0])
            for i in I:M=[a^b for a,b in zip(M,B[i])]
            E.append((len(bitrank(M)),D,I))
    return sorted(E)

def run(T,d,h):
    a,b=(h+1)%3,(h+2)%3
    B=[[0]*d[a]for _ in range(d[h])]
    A=[sp.zeros(d[a],d[b])for _ in range(d[h])]
    for t,v in T.items():
        A[t[h]][t[a],t[b]]=v
        if Q(v).denominator%2 and Q(v).numerator%2:B[t[h]][t[a]]^=1<<t[b]
    # Binary compute ordering only; exact contraction costs and exact signed independence decide the witness.
    E=choose(B,4);L=[];P={};R=[]
    for r,D,I in E:
        if len(L)==d[h]:break
        u={j:Q(1)for j in I}
        if not residue(u,P):
            if len(I)<2:continue
            u=dict(u);u[I[-1]]=-1
            if not residue(u,P):continue
        L.append(u);P=pivots(L)
        q,r=min((sum((sp.Rational(v)*A[i]for i,v in z.items()),sp.zeros(d[a],d[b])).rank(),k)
                  for k,z in enumerate([u,dict({i:(-v if i==I[-1]else v)for i,v in u.items()})]))
        if r:
            u0={i:(-v if i==I[-1]else v)for i,v in u.items()}
            if residue(u0,pivots(L[:-1])):L[-1]=u0;P=pivots(L)
            else:q=sum((sp.Rational(v)*A[i]for i,v in u.items()),sp.zeros(d[a],d[b])).rank()
        R.append(q)
    assert len(L)==d[h]
    return sum(R),L,R

def main():
 P=json.loads(Path('FMM-A1369-fast-two-plus-frontier-cores-result.json').read_text())
 H={tuple(A['indices'])for A in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())}
 S=m.evaluation(m.A['base']);R=[];C=co.Counter()
 for A in P['cores']:
    I=tuple(A['remaining']);n=len(I)
    if n<6 or n>21 or I in H:continue
    X={}
    for i in I:addatom(X,S[i])
    T,d=compact(X);r,c=commutator(T,d,n)
    for h in range(3):
        for p in (1,2,3,4):
            if p>=d[h]or __import__('math').comb(d[h],p)*d[(h+1)%3]>3500:continue
            r=max(r,koszul(T,d,h,p)[0])
            if r>=n:break
        if r>=n:break
    C[n,r]+=1
    if r>=n:continue
    print('new open',n,d,r,I,flush=True)
    U=sorted(((run(T,d,h),h)for h in range(3)),key=lambda row:(row[0][0],row[1]));b,L,r0=U[0][0];h=U[0][1]
    R.append(dict(indices=I,shape=d,old=n,lower=r,slice_basis_upper=b,mode=h,signs=[{i:str(z)for i,z in v.items()}for v in L],ranks=r0,tensor=[[t,str(z)]for t,z in T.items()]))
    print('slice basis',b,flush=True)
    if b<n:print('EXACT candidate: obtain full lift from slice factors',len(R)-1,flush=True);break
 with Path('FMM-A1366-two-plus-core-slice-basis-pilot-result.json').open('x')as file:
    json.dump(dict(stats=[[list(k),v]for k,v in C.items()],open=R),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
