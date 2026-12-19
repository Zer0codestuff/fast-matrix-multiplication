"""Generate branch B witness locally, with a robust independent zero-aware FMMQ exporter."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D.parent/'astra-B'),str(D.parent/'astra-E')]
P=D.parent/'astra-B'/'E37_odd_deleted_row_fill.py'
S=P.read_text()
a=S.index("    if '--archive' in sys.argv:")
b=S.index("    (HERE/",a)
S=S[:a]+'''    if '--archive' in sys.argv:
        rows=[];zeros=[];R=[actual_rows(c0) for c0 in TT]
        used=[tags[i] for i in support]
        if cubic:
            rules=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text())
            piv={(k,tuple(z[i] for i in h),r) for z in combinations(cutset,3) for Q0 in rules for k,h,r in [Q0['pivot']]}
            used=[g for g in used if g not in piv]
        assert len(used)==len(W)
        for j,(weight,idxs) in enumerate(zip(W,zip(*oo,strict=True),strict=True)):
            raw_factors=[q(i) for q,i in zip(R,idxs,strict=True)]
            if not all(raw_factors):
                zeros.append([j,used[j],[l for l,X0 in enumerate(raw_factors) if not X0]])
                continue
            row=[]
            for J in raw_factors:
                den=lcm(*(x.denominator for x in J.values()))
                F1=[(j0,int(den*x)) for j0,x in sorted(J.items())]
                g0=gcd(*(x for j0,x in F1))
                weight*=FRACTION_ALIAS(g0,den)
                row.extend((len(F1),*(h for j0,x in F1 for h in (j0,x//g0))))
            rows.append(' '.join(map(str,(weight.numerator,weight.denominator,*row)))+'\\n')
        name=f'{a}x{b}x{c}_m{len(rows)}_Q_E38_B_E_combined.txt.gz';h=hashlib.sha256()
        with gzip.GzipFile(filename=str(HERE/name),mode='wb',mtime=0,compresslevel=5) as f:
            for q in (f'FMMQ1 {a} {b} {c} {len(rows)}\\n',*rows):
                y=q.encode();f.write(y);h.update(y)
        res.update(archive=name,sha256_uncompressed=h.hexdigest(),archived_active_rank=len(rows),archived_zero_axes=zeros)
'''.replace('FRACTION_ALIAS','Fraction')+S[b:]
ns={'__name__':'audit_E38_B_dynamic', '__file__':str(P)}
from fractions import Fraction
ns['Fraction']=Fraction
exec(compile(S,str(P),'exec'),ns)
ns['HERE']=D
n=int(sys.argv[1]);cuts=tuple(map(int,sys.argv[2].split(',')))
sys.argv=['audit_E38_B_combined_archive','--uniform','--cubic','--archive']
ns['run'](n,cuts)
