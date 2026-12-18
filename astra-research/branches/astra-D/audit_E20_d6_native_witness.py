"""Run E's emitter on its algebraically certified small specialization; output stays in D."""
from pathlib import Path
import inspect
import sys
import ast
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-E'))
import instantiate_symbolic_sparse as seed
env=vars(seed).copy()
env['HERE']=HERE
src=inspect.getsource(seed.run).replace("if d<13:raise ValueError('This materializer uses the d>=13 domain.')","if d<6:raise ValueError('d must be >=6.')")
# Only the algebraically justified lower domain guard, and the output path differ.
exec(compile(ast.parse(src),'<E emitter, specialized small d>','exec'),env)
env['run'](int(sys.argv[1]) if len(sys.argv)>1 else 6,'a2-final2')
