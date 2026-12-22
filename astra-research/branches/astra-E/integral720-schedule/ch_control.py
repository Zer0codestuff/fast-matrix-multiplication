#!/usr/bin/env python3
"""Independent 49×15 integral control: Cenk–Hasan §4 order, public 2×3×3 leaf."""
from build import *
from freeze import freeze
from structure import forest
sys.path.insert(0,str(HERE.parent/'ordinary-mm8'))
from verify_cenk_hasan_mm8 import algorithm

def A0(T,s,r,c):
    v=[(a,b)for a,b in itertools.product(range(4),repeat=2)]
    return [tuple((r*a+i)*4*c+c*b+j+1 for i,j in itertools.product(range(r),range(c)))for a,b in v]
def lift_output(A,B,C):
    # Every external test executes only this 49-product square wiring;
    # scalar ops are lifted to the relevant 2×3,3×3,2×3 blocks.
    LA=Tape(96);LB=Tape(144);LO=Tape(735); products=[]
    def wave(T,L,R,sgn):return tuple(T.add(x,sgn*y)for x,y in zip(L,R,strict=True))
    # The original published algorithm packs left then right; recover all
    # square wires in a single exact vector-valued run with tagged wires.
    class Block:
        def __init__(self,tp,w): self.tp,self.w=tp,w
    def m(a,b):
        assert a.tp==0 and b.tp==1
        i=len(products);products.append((a.w,b.w))
        return Block(2,tuple(i*15+j+1 for j in range(15)))
    def lin(a,b,s):
        assert a.tp==b.tp
        return Block(a.tp,wave((LA,LB,LO)[a.tp],a.w,b.w,s))
    a=tuple(Block(0,x)for x in A0(LA,0,2,3));b=tuple(Block(1,x)for x in A0(LB,1,3,3))
    # Output recursion unpacks sums of corresponding 15-term leaf products.
    raw=algorithm(a,b,4,lambda a,b:lin(a,b,1),lambda a,b:lin(a,b,-1),m)
    assert len(products)==49
    VA=rows(A.reshape(15,6));VB=rows(B.reshape(15,9));VC=transpose_rows(rows(C.reshape(15,6)),6)
    # Each leaf uses exact decomposed inputs; in output, associativity
    # moves the inner transform after the lifted square output program.
    pa=LA.prune(sum([list(x)for x,y in products],[]));pb=LB.prune(sum([list(y)for x,y in products],[]))
    na=6*49;nb=9*49
    def family(R,k,u):
        return [{i+k*j:c for i,c in row.items()}for j in range(u)for row in R]
    a=multiply_tapes(pa,cse(family(VA,6,49),na,2,2,normalize=2))
    b=multiply_tapes(pb,cse(family(VB,9,49),nb,2,2,normalize=2))
    po=LO.prune(sum([list(x.w)for x in raw],[]))
    outx=cse(family(VC,15,16),16*15,2,2,normalize=2)
    c=multiply_tapes(po,outx)
    ids=[((i//2)*4+(j//3))*6+(i%2)*3+j%3 for i,j in itertools.product(range(8),range(12))]
    c['outputs']=[c['outputs'][i]for i in ids]
    return a,b,c
def main():
    q=json.loads(S720.read_text())['inner_recipe']
    p=lift_output(*map(np.array,q))
    f=HERE/'logical-CH735.json';f.write_text(json.dumps(dict(stages=p),separators=(',',':'))+'\n')
    freeze(735,[[f]]*3,'executable-CH735.json',dict(control='Cenk–Hasan 4x4/49 × public 2x3x3/15',published_doi='10.1016/j.jsc.2016.07.004',inner_source_sha256=sha(S720)))
if __name__=='__main__':main()
