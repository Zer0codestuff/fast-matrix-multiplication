"""Read the exact E35 producer and archive only in branch B."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent;E=HERE.parent/'astra-E';sys.path.insert(0,str(E));src=E/'E35_odd_successive_defect_completions.py';ns={'__name__':'B_odd_local','__file__':str(src)}
exec(compile(src.read_text(),str(src),'exec'),ns);ns['HERE']=HERE
if __name__=='__main__':ns['run'](int(sys.argv[1]),tuple(map(int,sys.argv[2])),False,True,True)
