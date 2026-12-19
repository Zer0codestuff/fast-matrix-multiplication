"""Generate raw one-defect chart and inspect the first exact partial-anchor hierarchy."""
from pathlib import Path
import sys,json,time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-E'))
from E35_odd_successive_defect_completions import run as _unused
import E35_odd_successive_defect_completions as E
E.HERE=HERE
if __name__=='__main__':
    for dim,mask in zip(sys.argv[1::2],sys.argv[2::2],strict=True):
        E.run(int(dim),tuple(map(int,mask)),False,True,True)
