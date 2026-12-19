"""Exact dropped-product counts after all three diagonals of an inner witness vanish."""
from pathlib import Path
from sys import argv
from time import perf_counter
import json
from B_selected_cube_bulk_compile import inner_source
HERE=Path(__file__).resolve().parent
limit=int(argv[1]);t0=perf_counter();f=HERE/f'B-OFFDIAG-INNER-to{limit}.json';R={}
for n in range(3,limit+1):
 r,s,gen=inner_source(n);got=live=0
 for w,T in gen:
  got+=1
  live+=all(any(h//n!=h%n for h,c in U if c) for U in T)
 assert got==r
 R[n]=dict(n=n,source=s,full_rank=r,offdiag_rank=live,eliminated=r-live)
 print(R[n],perf_counter()-t0,flush=True)
 f.write_text(json.dumps(R,indent=2)+'\n')
