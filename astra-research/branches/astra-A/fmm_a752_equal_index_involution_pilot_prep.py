import json
from pathlib import Path
srcs=['FMM-A675-native-signed-aligned-full-313-exact.json','FMM-A575-E14-four-coupled-rebase_scheme.json','FMM-A255-native313-ternary-exact.json']
L=[]
for file in srcs:
 if not Path(file).is_file():continue
 F=json.load(open(file))
 if not all(k in F for k in 'uvw'):continue
 L.append((file,[[sum(1<<j for j,x in enumerate(v)if x%2)for v in F[k]]for k in 'uvw']))
with open('FMM-A752-involution-seeds.txt','x')as file:
 print(len(L),file=file)
 for z,T in L:
  print(z,len(T[0]),file=file)
  for t in zip(*T):print(*t,file=file)
