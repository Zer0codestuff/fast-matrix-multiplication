#!/usr/bin/env python3
'''Certify ambient rank48 specializations and detect genuinely different ambient isotopy signatures.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
import sys,json,gzip
from residual_public_rank16_verify_rational_curves import evaluate
from residual_public_rank16_ambient_support import ambient_curve
from residual_public_rank16_two_step import decode
from fractional_term_graph import cycle_trace,PATTERNS
from verify_residual_rational_curve import fmmrow
D=Path(__file__).resolve().parent

def ambient(Y,R):
    A=[None]*48
    for i,t in zip(R['residual_ids'],Y):
        q,U=t;A[i]=(F(q),U)
    for i,t in zip(R['frozen_ids'],R['frozen_tensor_factorization']):A[i]=(F(1),[[int(v) for v in x] for x in t])
    assert all(t is not None for t in A)
    return A

def verify(A):
    Q=[F(0)]*4096;R=[0]*4096
    for a,b,c in product(range(4),repeat=3):R[256*(4*a+b)+16*(4*b+c)+(4*c+a)]=1
    for q,(A,B,C) in A:
        for i,j,k in product([i for i,v in enumerate(A) if v],[i for i,v in enumerate(B) if v],[i for i,v in enumerate(C) if v]):
            Q[(i*16+j)*16+k]+=q*A[i]*B[j]*C[k]
    assert Q==R

def sig(T):
    Q=Counter()
    for i,j in combinations(range(len(T)),2):
        qi,X=T[i];qj,Y=T[j];M=(X,Y)
        for plan in PATTERNS:
            if len(plan)==1:
                C=plan[0];v=qi*qj*cycle_trace([M[z][k] for k,z in C]);Q[str(v)]+=1
    return Q

def main():
    n='4x4x4_48_201';R=json.loads((D/(n+'_residual_8cube.json')).read_text());L=json.loads((D/(n+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(n+'_public_rank16_verified_rational_curves_20.json')).read_text());Z={}
    for w in L:Z.setdefault(tuple(w['direction']),w)
    S0=None;out=[]
    for j,(d,T) in enumerate(Z.items()):
        Y=ambient_curve(decode(T['curves']),R['ambient_integer_embeddings']);A0=ambient(evaluate(Y,F(0)),R);verify(A0);base=sig(A0)
        if S0 is None:S0=base
        else:assert S0==base
        for x in (F(1),F(-1),F(2),F(-2),F(1,2),F(1,3),F(3,2)):
            V=evaluate(Y,x)
            if V is None or len(V)!=16:continue
            A=ambient(V,R);verify(A);s=sig(A)
            changed=s!=base
            print('axis',d,'parameter',str(x),'exact 4096','different invariant histogram',changed,'term denominators',dict(Counter(q.denominator for q,_ in A)),flush=True)
            if not changed:continue
            key=next(k for k in sorted(set(base)|set(s)) if base[k]!=s[k]);w={'axis':d,'parameter':str(x),'signature_witness':{'value':key,'public_count':base[key],'new_count':s[key]},'factor_weights':[(str(q),T) for q,T in A],'common_signature_permutations':'all four one-cycle contractions over unordered pairs'}
            out.append(w)
            f=D/(n+'_verified_rational_axis_rank48_'+str(j)+'_FMMQ1.txt.gz')
            with gzip.open(f,'wt') as f0:
                f0.write('FMMQ1 4 4 4 48\n')
                for q,T in A:f0.write(fmmrow([[F(x) for x in v] for v in T],q)+'\n')
            print('novel relative to public base by trace multiplicity',key,base[key],s[key],flush=True);break
    (D/(n+'_public_rank16_ambient_axis_specializations.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
