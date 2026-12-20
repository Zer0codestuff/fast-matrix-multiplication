from F135_materialize_r45_fixture_leaves import db,stockflat
import json
L=[]
for z,j in enumerate(db.values()):
 if sorted(j['format'])!=[2,6,8]:continue
 w=stockflat(j['file'],f'F510-public-seed-{z}',(2,6,8));L.append(w)
 print(w,flush=True)
open('F510-ORLY-PLUS-PUBLIC-LEAF-PROVENANCE.json','w').write(json.dumps(L,indent=2)+'\n')
