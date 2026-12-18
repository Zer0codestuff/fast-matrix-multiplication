"""Summarize the audited rank-minus-one C+B combined results separately."""
from pathlib import Path
import sys,json
from audit_lita_gauge import check
from scheme_source import by_file

if __name__=='__main__':
 base={o['shape']:o for o in json.loads(Path('B-FMM-STATUS.json').read_text())['private_rectangular']};R=[]
 for name in sys.argv[1:]:
    p=Path(name);check(p);D=json.loads(p.read_text());shape='x'.join(map(str,D['format']));r=D['rank'];old=base[shape];assert r+1==old['products']
    opts=[next(y for y in reversed(X['gauge_options']) if y['tag']==t) for X,t in zip(D['slots'],D['choices'],strict=True)];A=sum(q['additions'] for q in opts);S=sum(q['scalars'] for q in opts);W=D['adjusted_weight_count'];total=D['best_linear_mix'];assert A+S+W==total
    src,ref,alias=by_file(D['source']);u=Path(f'CSE-{alias}-summary.json');signed=None
    if u.is_file():signed=json.loads(u.read_text())['results']['1']['total_linear']
    R.append(dict(shape=shape,products=r,old_products=old['products'],add_sub=A,trace_scalars=S,product_scalars=W,linear_total=total,
        old_linear=old['linear_total'],delta_linear=total-old['linear_total'],signed_pair_same_rank=signed,
        saving_percent_same_rank=round(100*(1-total/signed),2) if signed else None,source=D['source'],sha256_uncompressed=ref['sha256_uncompressed'],
        certificate=p.name,audit=f'python3 -B audit_lita_gauge.py {p.name}'))
 assert len({o['shape'] for o in R})==len(R)
 Path('B-C-JOINT-STATUS.json').write_text(json.dumps(dict(ranks='astra-C exact triangle bridge',circuits='astra-B exact arithmetic compilation',joint=R),indent=2)+'\n')
 print([(o['shape'],o['products'],o['linear_total'],o['delta_linear']) for o in R])
