"""Run one weighted forest/CSE setting without touching incumbent certificates."""
from rectangular_forest import run
import sys
if __name__=='__main__':
 shape,tree,cse=sys.argv[1:4];run(shape,False,f'W{tree}-{cse}-',int(tree),int(cse))
