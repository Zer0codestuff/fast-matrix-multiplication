"""Map finite A2-composite pair merges to symbolic source tags and isolate exceptions."""
from collections import defaultdict
from pathlib import Path
import json,sys
from five_cut_transport import labels,symbolic
from five_cut_symbolic import decode
from five_cut_symbolic_relations import as_tuple
HERE=Path(__file__).resolve().parent


def run(d,merged):
    E=json.load(open(HERE/'five-cut-death-seed.json'));R=json.load(open(HERE/'six-cut-partial-scout-d9.json'));F=json.load(open(HERE/'five-cut-relations-m9.json'))
    M=json.load(open(HERE/'five-cut-symbolic-relations.json'));cert=json.load(open(HERE/'partial-a2-merge-certificate-e12.json'))
    old={as_tuple(q[0]) for A in E['stages'] for q in A}|{as_tuple(q[0]) for q in R['results'][4]['death_seed']}
    for r in F['relations']:old.update(as_tuple(v) for v in r['drop_symbols'])
    dead={decode(k) for k in old};dead.update(as_tuple(p['merge'][0]) for p in M if 'merge' in p);dead.update(('boundary',(2,),k) for k in (0,14,15,16,23))
    old=[(decode(symbolic(t,d)),t) for t in labels(d) if decode(symbolic(t,d)) not in dead]
    for k in range(3):old.append((('C17',(),k), None))
    G=json.load(open(merged));assert len(old)==G['old_rank'];known={frozenset((as_tuple(s['src']),as_tuple(s['dst']))) for s in cert['steps'] if s['valid']}
    out=[]
    for p in G['groups']:
        a,b=[old[i] for i in p];key=frozenset((a[0],b[0]));
        if key not in known:out.append(dict(group=p,raws=[a,b]))
    print(json.dumps(out,indent=2));(HERE/f'a2-c17-d{d}-extra-merges.json').write_text(json.dumps(out,indent=2));

if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
