from pathlib import Path
from flint import fmpz_mat,nmod_mat
from audit_E35_crown_weight9_double_duplicate_uniform_rank import build,piv
import json

from audit_E35_crown_weight9_duplicate_uniform_rank import build as one
from scout_E35_crown_multi_duplicate_koszul import build as anyproj
J=[]
for l,typ,n in ((7,'generic',124),(7,'single',121),(8,'generic',140),(8,'single',140)):
 G,H,X=one(l,129085) if typ=='single'else anyproj(l,129085,[])
 co=piv(G)[:n];assert len(co)==n
 ro=piv([[r[c]for r in G]for c in co]);assert len(ro)==n
 u=fmpz_mat([[G[i][j]for j in co]for i in ro]).det();assert u
 J.append(dict(l=l,type=typ,mode_projection=X,rows=ro,cols=co,minor=str(u),rank_at_least=n))
 print(l,typ,n,len(str(u)),flush=True)
Path('B-E35-CROWN-LOW-WIDTH-UNWEIGHTED-7-8.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
