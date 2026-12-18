"""Generate exact sparse fill plans with coefficients as polynomial ratios."""
import e12_symbolic_fill_budget as b
from functools import lru_cache
from pathlib import Path
import json
b.z.raw=lru_cache(360000)(b.z.raw.__wrapped__)
b.z.init(5);out=[]
for cut in b.z.cuts:
 row=b.scan(cut,with_plan=True);out.append(row)
 print(row['stage'],row['total_linear_poly'],flush=True)
 total=json.dumps(out,separators=(',',':'))+'\n'
 Path('E12-FILL-PLANS.json').write_text(total)
