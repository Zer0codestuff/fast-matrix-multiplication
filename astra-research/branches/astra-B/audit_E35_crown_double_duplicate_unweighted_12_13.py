from pathlib import Path
from flint import fmpz_mat,nmod_mat
from audit_E35_crown_weight9_double_duplicate_uniform_rank import build,piv
import json
J=[]
for l in (12,13):
 G,H,X=build(l,129085)
 n=16*l+12
 co=piv(G)[:n];assert len(co)==n
 ro=piv([[r[c]for r in G]for c in co]);assert len(ro)==n
 u=fmpz_mat([[G[i][j]for j in co]for i in ro]).det();assert u
 J.append(dict(l=l,mode_projection=X,rows=ro,cols=co,minor=str(u),rank_at_least=n))
 print(l,n,len(str(u)),flush=True)
Path('B-E35-CROWN-DOUBLE-DUPLICATE-UNWEIGHTED-12-13.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
