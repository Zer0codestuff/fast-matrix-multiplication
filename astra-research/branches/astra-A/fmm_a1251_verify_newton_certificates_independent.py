"""Verification-only: makes no use of scipy, optimization code, or numeric rank."""
from pathlib import Path
from fractions import Fraction
from collections import defaultdict, Counter
import gzip,json,ast,math
P=json.load(gzip.open('A1236/portal_input/twelve-chart.json.gz','rt'))
def expanded(center):
    O=defaultdict(Fraction)
    for e,L in P['tape']:
        for (i,h,k),x in L:
            v=Fraction(x)
            if center is None:O[i,h,k,tuple(e)]+=v
            elif center:
                for p in range(e[6]+1):
                    q=list(e);q[6]=p
                    O[i,h,k,tuple(q)]+=v*math.comb(e[6],p)*center**(e[6]-p)
            elif not e[6]:O[i,h,k,tuple(e)]+=v
    return {k:v for k,v in O.items()if v}
def row(key,O,offset):
    R=defaultdict(int)
    if key[0]=='sign':
        R[6]=int(key[1])
    else:
        i,h,k,e=key
        assert O.get((i,h,k,tuple(e)),0)!=0
        for j,c in enumerate(e):R[j]+=c
        R[6]-=offset
        R[12+6*h+k//6]-=1
        R[12+6*((h+1)%3)+k%6]+=1
        if h<2:R[30+2*i+h]-=1
        else:R[30+2*i]+=1;R[31+2*i]+=1
    return R
def dual(B,tgt,O,offset,reduce_starts=False,sgn=None):
    R=defaultdict(Fraction)
    for key,c in B:
        c=Fraction(c);assert c>0
        if key[0]=='sign':assert key==['sign',sgn],(key,sgn)
        for k,r in row(key,O,offset).items():
            if not reduce_starts or k>=12 or k==6:R[k]+=c*r
    assert {k:v for k,v in R.items() if v}==tgt
def primal(b,tgt,O,offset,sgn=None):
    x=list(map(Fraction,b));assert len(x)==336 and sum(x[k]*v for k,v in tgt.items())==-1
    for key in O:
        assert sum(x[j]*v for j,v in row(key,O,offset).items())>=0
    if sgn:assert x[6]*sgn>=0
def main():
    H=json.loads(Path('FMM-A1248-full-generic-toric-newton-cone-result.json').read_text())
    O=expanded(None);C=Counter()
    for sgn,K in H.items():
        sgn=int(sgn);off=2*(sgn<0)
        expected={(j,s)for j in range(12)for s in (-1,1)}
        assert set(map(ast.literal_eval,K))==expected
        for key,V in K.items():
            i,s=ast.literal_eval(key)
            if V['kind']=='dual':dual(V['terms'],{i:s},O,off,sgn=sgn);C['base_dual']+=1
            else:
                assert sgn==1 and (i,s)==(6,-1)
                primal(V['point'],{i:s},O,off,sgn=sgn);C['base_primal']+=1
    H=json.loads(Path('FMM-A1249-toric-newton-physical-gauge-rigidity-result.json').read_text())
    expected={(j,s)for j in range(18)if j%6 for s in (-1,1)}
    assert set(map(ast.literal_eval,H))==expected
    for key,V in H.items():
        j,t=ast.literal_eval(key)
        assert V['kind']=='dual'
        dual(V['terms'],{12+j:t,12+j-j%6:-t},O,0,reduce_starts=True,sgn=1);C['physical_dual']+=1
    H=json.loads(Path('FMM-A1250-centered-toric-denominator-and-zero-cones-result.json').read_text())
    for ctr,T in H.items():
        ctr=int(ctr);Q0=expanded(ctr)
        expected=[{6:-1}]if ctr else [{i:s}for i in range(12)if i!=6 for s in (-1,1)]
        assert set(T)==set(map(str,expected))
        for key,V in T.items():
            v=ast.literal_eval(key)
            if V['kind']=='dual':
                dual(V['certificate'],v,Q0,int(bool(ctr)),sgn=1 if ctr else None)
                C[f'center_{ctr}_dual']+=1
            else:primal(V['certificate'],v,Q0,int(bool(ctr)),sgn=1 if ctr else None);C[f'center_{ctr}_primal']+=1
    H=json.loads(Path('FMM-A1252-center-plus-one-complete-cone-result.json').read_text())
    expected=[{i:s}for i in range(12)if i!=6 for s in (-1,1)]
    expected += [{12+i:s,12+i-i%6:-s}for i in range(18)if i%6 for s in (-1,1)]
    assert set(H)==set(map(str,expected))
    Q0=expanded(1)
    for K,V in H.items():
        assert V['kind']=='dual'
        dual(V['certificate'],ast.literal_eval(K),Q0,1,sgn=1);C['center_plus_one_complete_dual']+=1
    print(dict(C))
if __name__=='__main__':main()
