from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from ternary_pan import bases,default_paths,count
h=int(sys.argv[1]);P=default_paths(h)
for tree in P:
 E,F,_=bases(h,tree)
 for a in range(2*h+1):print(*(E[a].get(i,0)for i in range(2*h)),*(F[a].get(i,0)for i in range(2*h)))
