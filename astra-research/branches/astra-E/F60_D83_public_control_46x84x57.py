from pathlib import Path
import sys, json
p=Path(__file__).parent
sys.path.insert(0,str(p.parent/'astra-D'))
import audit_D83_F50_exact_control as F
F.dims=F.O
J=F.run((46,84,57))
(p/'F60-PUBLIC-P5-CONTROL-46x84x57.json').write_text(json.dumps(J,indent=2)+'\n')
print(J['best'],flush=True)
