#!/usr/bin/env python3
"""Independent nonpositive Laurent coefficient replay and exact totals."""
from verify import H,replay_terms,cw_checks
import json

A=replay_terms()
C=cw_checks()
T=dict(formulas=A,total_formulas=len(A),all_leading_equations=sum(a['leading_Brent_equations'] for a in A),canonical_cw_controls=C)
(H/'independent-materialized-audit.json').write_text(json.dumps(T,separators=(',',':'))+'\n')
print({k:v for k,v in T.items() if not isinstance(v,list)})
