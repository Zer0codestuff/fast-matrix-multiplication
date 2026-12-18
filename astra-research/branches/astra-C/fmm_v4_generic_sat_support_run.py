"""Explore symmetry actions only through necessary constraints."""
from pathlib import Path
import argparse,json
from fmm_v4_generic_sat_support import model
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--action',type=int,required=True)
    p.add_argument('--u',type=int)
    p.add_argument('--v',type=int)
    p.add_argument('--ms',type=int,default=3000)
    p.add_argument('--out',required=True)
    args=p.parse_args()
    Q=json.loads(Path('C-FMM-63-other-V4-action-profiles.json').read_text())[args.action]
    dims=Q['dims'];rows=Q['grade_data'];P=[tuple(x['pattern']) for x in rows]
    print('action',args.action,Q['action'], 'candidates',len(Q['cover22']),flush=True)
    out=[]
    for u,v,w in Q['cover22']:
        if args.u is not None and u!=args.u:continue
        if args.v is not None and v!=args.v:continue
        result=model(u,v,w,args.ms,setup=(P,dims,rows),action=Q['action'])
        print({k:x for k,x in result.items() if k not in ('grade_supports','coordinate_supports','modes','active_counts')},flush=True)
        out.append(result);Path(args.out).write_text(json.dumps(out,indent=2))
