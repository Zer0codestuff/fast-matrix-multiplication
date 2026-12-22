#!/usr/bin/env python3
from pathlib import Path
import sys,os
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-square-next'))
import arithmetic_next as x
x.H=Path(os.environ["PAN_ARITH_DIR"]).resolve() if "PAN_ARITH_DIR" in os.environ else H
x.main()
