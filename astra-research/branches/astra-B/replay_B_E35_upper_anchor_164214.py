"""Refine the already verified 76×81×65 hierarchy with the upper-anchor leaf."""
from pathlib import Path
import json
from replay_B_C_lower_outer_hierarchy import run
HERE=Path(__file__).resolve().parent
def main():
 P=json.loads((HERE/'B-E35-C-LOWER-EXACT-LEAF-INVENTORY.json').read_text())
 J=next(a for a in P if a['shape']==[76,81,65]);assert J['new']==164219 and len(J['repairs'])==1 and J['repairs'][0]['rank']==27974
 O=json.loads((HERE/'B-E35-partial-anchor-d20-upper-old-matched.log').read_text().replace("'",'"')) if False else None
 from ast import literal_eval
 O=literal_eval((HERE/'B-E35-partial-anchor-d20-upper-old-matched.log').read_text());assert O['rank']==27974 and O['verification']['violations']==0
 hits=[f for f in HERE.glob('40x41x41_m*partial-anchor16-1-upper*column-aggregates-certificate.json')if f.with_name(f.name.removesuffix('-certificate.json')+'.verify.log').exists()]
 assert hits
 f=min(hits,key=lambda f:json.loads(f.read_text())['rank'])
 s=f.name.removesuffix('-certificate.json');Q=json.loads(f.read_text());T=json.loads((HERE/(s+'.verify.log')).read_text());r=Q['rank'];assert T['rank']==r<=27969 and T['violations']==0
 J['repairs'][0].update(rank=r,stem=s)
 new=164219-27974+r;old=164214 if new<164214 else 164219
 J.update(old=old,new=new,gain=old-new,old_portfolio=164219)
 J['normal_exact_verification']=[dict(archive=Path(paths[0]).name,**json.loads((HERE/(Path(paths[0]).name.removesuffix('.txt.gz')+'.verify.log')).read_text()))for _,r,paths in J['other']]
 W=HERE/f'B-E35-UPPER-ANCHOR-{new}-EXACT-INVENTORY.json';W.write_text(json.dumps([J],indent=2)+'\n')
 run(tuple(J['shape']),W,'upper-anchor')
if __name__=='__main__':main()
