#!/usr/bin/env python3
"""Termwise integral scope of the searchable lower Q count tapes."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-rectangular'))
from rational_scope import mats,cert
import json
def main():
 o=[]
 for d in (12,16,20,24):
    p=H/f'public-{d}-LRP.mpl.bz2' if d!=20 else H.parent/'integral-rectangular'/'public-20x20x20-LRP.mpl.bz2'
    q=cert(mats(p),p)
    q['size']=d
    o.append(q)
    print(q,flush=True)
 f=H/'rational-scope.json';f.write_text(json.dumps(o,indent=2)+'\n')
if __name__=='__main__':main()
