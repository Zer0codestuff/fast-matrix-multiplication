#!/usr/bin/env python3
"""Find candidate low-degree algebraic coordinates of exact mixed formal arcs."""
from residual_algebraic_curve_probe import *
from random import Random
def main(path,maxx=6,maxy=5):
    R=json.loads(path.read_text());W=[list(map(F,l)) for l in R['variables']]
    I=[i for i in range(384) if pade(W[i],6,6) is None]
    I.sort(key=lambda i:(max((len(str(x)) for x in W[i]),default=0),i))
    print(path.name,'formal precision',R['order'],'nonrational candidate coordinates',len(I),flush=True)
    rels=[]
    for i in I[:48]:
        C=find_relation(W[i],(maxx,maxy))
        if C:
            print('candidate',i,[[str(y) for y in row] for row in C],flush=True)
            rels.append([i,[[str(y) for y in row] for row in C]])
            if len(rels)>=8:break
    P=path.with_name(path.stem+'_algebraic_probe.json')
    P.write_text(json.dumps({'candidate_relations':rels},separators=(',',':'))+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),*(map(int,sys.argv[2:])))
