"""One extra exact sparse fill on top of E12, without writing branch E."""
import json
from pathlib import Path
from functools import lru_cache
import e12_symbolic_fill_budget as b
from six_cut_partial_symbolic import PartialCut
b.z.raw=lru_cache(360000)(b.z.raw.__wrapped__)
b.z.init(5);p=json.loads((b.E/'six-cut-partial-scout-d9.json').read_text())['results'][4]
cut=PartialCut(p,9,6)
r=b.scan(cut,with_plan=True)
Path('E12-A2-FILL-PLAN.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
print({k:v for k,v in r.items() if k!='plan'},flush=True)
