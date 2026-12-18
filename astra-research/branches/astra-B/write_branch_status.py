"""Summarize explicitly chosen certificates, re-auditing before writing status."""
from pathlib import Path
import sys,json
from audit_lita_gauge import check
from scheme_source import by_file

def run(names):
 R=[]
 for name in names:
    p=Path(name);check(p);D=json.loads(p.read_text());shape='x'.join(map(str,D['format']));r=D['rank']
    opt=[next(q for q in reversed(X['gauge_options']) if q['tag']==t) for X,t in zip(D['slots'],D['choices'],strict=True)];A=sum(q['additions'] for q in opt);S=sum(q['scalars'] for q in opt);w=D['adjusted_weight_count'];total=D['best_linear_mix'];assert A+S+w==total
    alias=by_file(D['source'])[2];baseline=json.loads(Path(f'CSE-{alias}-summary.json').read_text())['results']['1']['total_linear']
    R.append(dict(shape=shape,products=r,add_sub=A,trace_scalars=S,product_scalars=w,linear_total=total,signed_pair=baseline,
                  saving_percent=round(100*(1-total/baseline),2),certificate=p.name,audit=f'python3 -B audit_lita_gauge.py {p.name}'))
 assert len({x['shape'] for x in R})==len(R)
 D=dict(category='Exact local additive-compiler upper bounds; no rank change and no observed performance claim.',private_rectangular=R,public_rank48_4x4={'baseline_linear':201,'new_world_record':False,'fixed_DAG_scale_lower_bound':4,'certificate':'gauge-obstruction.json'})
 Path('B-FMM-STATUS.json').write_text(json.dumps(D,indent=2)+'\n')
 print([(x['shape'],x['linear_total'],x['saving_percent']) for x in R])
if __name__=='__main__':run(sys.argv[1:])
