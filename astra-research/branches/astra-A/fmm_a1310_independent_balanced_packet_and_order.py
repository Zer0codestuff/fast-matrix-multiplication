"""Verification-only exact contractions and independent physical unit-minor replay."""
from functools import lru_cache
from collections import defaultdict, Counter
from fractions import Fraction as Q
import itertools as it,json,ast,math,gzip
from pathlib import Path
import sympy as sp
from fmm_a1251_verify_newton_certificates_independent import expanded
from fmm_a1264_independent_portal_unit_minor_verifier import input_banks,Prod,aa,Z,K
from fmm_a1308_finite_germ_packet_independent_verifier import clear_vars,transpose,eliminate
N=(0,)*12
def expadd(e,f):return tuple(x+y for x,y in zip(e,f))
@lru_cache(None)
def allbanks(center,disable):
    O=defaultdict(Q)
    for (i,h,k,e),c in expanded(center).items():
        O[i,h,k,tuple(0 if j in disable else v for j,v in enumerate(e))]+=c
    A=defaultdict(list)
    for (i,h,k,e),c in O.items():
        if c:A[i,h,k//6].append((k%6,e,c))
    return A
@lru_cache(None)
def trace(center,disable,i,j,v):
    D=allbanks(center,disable)
    I=[j if v>>h&1 else i for h in range(3)]+[i if v>>h&1 else j for h in range(3)]
    result=defaultdict(Q)
    for r in range(6):
        S={(r,N):Q(1)}
        for step,i in enumerate(I):
            T=defaultdict(Q)
            for (p,e),a in S.items():
                for q,f,b in D[i,step%3,p]:
                    if step!=5 or q==r:T[q,expadd(e,f)]+=a*b
            S={k:v for k,v in T.items()if v}
        for (c,e),v in S.items():
            assert c==r;result[e]+=v
    return {e:v for e,v in result.items()if v}
def verify_balanced():
    P=[T for T in json.loads(Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').read_text())if T['mode']=='ord']
    H=json.loads(Path('FMM-A1307-balanced-packet-invariant-newton-result.json').read_text())
    expected=set(it.product(range(4),[(None,-1),(None,1),(-1,1),(1,1),(0,1)]))
    C=Counter();s=sp.Symbol('s')
    for Q0 in H:
        f=Q0['partition'];ctr=Q0['center'];sign=Q0['sign'];D=tuple(Q0['disabled'])
        assert list(D)==P[f]['disabled'] and (f,(ctr,sign))in expected
        expected.remove((f,(ctr,sign)))
        T=P[f]['partition'];O=6*(bool(ctr) or sign==-1)*(2 if not ctr else 1)
        V={(i,j)for i in range(12)if i not in D and not(ctr==0 and i==6)for j in (-1,1)}
        if sign==1 and ctr in (None,1):V.remove((6,-1))
        assert set(map(ast.literal_eval,Q0['proofs']))==V
        memo={}
        for k,R in Q0['proofs'].items():
            Y=defaultdict(Q)
            for E,c in R:
                c=Q(c);assert c>0
                if 'sign'in E:
                    assert E['sign']==sign and ctr!=0;a=[sign*(j==6)for j in range(12)]
                else:
                    i,j,k0=E['packet_pair'];w=(i,j,k0)
                    if w not in memo:
                        W=defaultdict(Q)
                        for a,b in it.product(T[i],T[j]):
                            for e,v in trace(ctr,D,a,b,k0).items():W[e]+=v
                        W={e:v for e,v in W.items()if v}
                        assert W=={tuple(e):Q(v)for e,v in E['exponents']}
                        assert len({e[:6]+e[7:]for e in W})==1
                        if ctr is None:
                            Q1=sp.Poly(sum(sp.Rational(v)*s**e[6]for e,v in W.items()),s)
                            assert all(F.degree()==1 and -F.nth(0)/F.nth(1)in (-1,0,1)for F,z in Q1.factor_list()[1])
                        a=list(next(iter(W)));a[6]=(min if sign==1 else max)(e[6]for e in W)-O
                        memo[w]=a
                    a=memo[w]
                for i,v in enumerate(a):Y[i]+=c*v
            i,j=ast.literal_eval(k);assert {i:v for i,v in Y.items()if v}=={i:j}
            C['dual']+=1
        C['trace_word_proofs']+=len(memo)
        print(f,ctr,sign,len(V),'exact trace packets',len(memo),flush=True)
    assert not expected
    print(dict(C),flush=True)
def verify_order():
    H=json.loads(Path('FMM-A1309-native-packet-physical-order-result.json').read_text())
    for z in H:
        md=z['mode'];P=z['partition'];D=z['disabled']
        F=clear_vars(input_banks({'zero':0,'one':1,'ord':None}[md]),D)
        for h,R in enumerate(z['physical_order']):
            G=[j for i,j,z in R['pivots']];M={}
            assert len(G)==36
            for j in G:
                if j==len(P):
                    M[j]={7*i:{Z:K.one}for i in range(6)};continue
                W=defaultdict(dict)
                for i in P[j]:
                    U=Prod(Prod(F[i][h],F[i][(h+1)%3]),F[i][(h+2)%3])
                    for k,L in U.items():aa(W[k],L)
                M[j]={i:L for i,L in W.items()if L}
            Q0=transpose(M)
            assert eliminate(Q0,R['pivots'],md)==36 and not any(Q0.values())
        print('order',md,z['face_count'],3,flush=True)
    assert len(H)==12
if __name__=='__main__':verify_balanced();verify_order()
