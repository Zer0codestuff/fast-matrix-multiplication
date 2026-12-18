"""Publish no files: local exact anchored rank49 witnesses from all three rational exceptional points."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import gzip,json
from audit_F_DPS201_punctured_strassen import counts,rnorm
from verify_tensor import read,check
D=Path(__file__).resolve().parent
F=D.parent/'astra-F'/'rank48-public'
N='4x4x4_48_201'

def norm_key(S):
    terms=[]
    for A in S:
        w,V=rnorm(A)
        Y=[]
        for f in V:
            if f[0][1]<0:
                w=-w;f=[(i,-a) for i,a in f]
            Y.append(tuple(f))
        terms.append((w,*Y))
    return tuple(sorted(terms))

def value(t):
    return [[Q(x) for x in f] for f in t]

def main():
    H=json.load(open('audit_F_DPS201_exceptional_punctures_result.json'))
    U={q['parameter']:q for q in json.load(open('audit_F_DPS201_exceptional_closed_tensors_result.json'))}
    V=json.loads((F/(N+'_residual_8cube.json')).read_text())
    pop=F/(N+'_residual_rank17_integer_population_verified.json')
    P={}
    if pop.exists():
        r=json.loads(pop.read_text())["cells_with_small_Z_points"]
        for x in r:
            P.setdefault(norm_key(x[-1]),[]).append(x[0])
    S=[]
    for j,opt in enumerate(H):
        Q0=U[opt['parameter']]
        v=opt['best_found']
        assert v['num_clean']==6 and Q0['outer_integer']==11
        T=[value(t) for t in Q0['outer_factors']+v['local_factors']]
        assert all(rnorm(t)[0].denominator==1 for t in T)
        assert counts(T,8)==V['residual']
        embedded=[[[sum(Q(a)*b for a,b in zip(row,f)) for row in V['ambient_integer_embeddings'][m]] for m,f in enumerate(g)] for g in T]
        K=[None]*49
        for i,t in zip(V['frozen_ids'],V['frozen_tensor_factorization']):K[i]=value(t)
        for i,t in zip(V['residual_ids']+[48],embedded):K[i]=t
        file=D/f'4x4x4_49_DPS201_rational_curve_exceptional_{j}_Q1.txt.gz'
        with file.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as g:
            g.write(b'FMMQ1 4 4 4 49\n')
            for t in K:
                w,F0=rnorm(t);assert w.denominator==1
                block=[w.numerator,1]
                for part in F0:
                    block.extend([len(part),*[u for a in part for u in a]])
                g.write((' '.join(map(str,block))+'\n').encode())
        shape,terms,_,_,sha=read(file)
        out=check(shape,terms,'Z',D/'verify_u64.run')
        assert out['active_products']==49 and out['violations']==0
        row=dict(parameter=opt['parameter'],filename=file.name,matching_F_population_entries=P.get(norm_key(T),[]),
                 population_size=len(P),sha256_uncompressed=sha,exact_compact_coefficients=512,
                 exact_ambient_coefficients=out['brent_equations'],active_integral=49,anchor_count=len(V['frozen_ids']),
                 max_ambient_primitive_factor=max(abs(z) for w,*fs in terms for f in fs for _,z in f),additions=out['naive_additions_total'])
        print(row,flush=True);S.append(row)
    (D/'audit_F_DPS201_exceptional_integer_emit_result.json').write_text(json.dumps(S,indent=2)+'\n')
if __name__=='__main__':main()
