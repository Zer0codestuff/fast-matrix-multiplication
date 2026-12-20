import json
F=json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))
with open('FMM-A696-projected-anchors.txt','x')as f:
 print(len(F),file=f)
 for X in F:
  print(X['block'],X['free_axis'],len(X['reduced_anchor_pair_factors']),file=f)
  for i,u,v in X['reduced_anchor_pair_factors']:
   print(i,sum(1<<j for j in u),sum(1<<j for j in v),file=f)
