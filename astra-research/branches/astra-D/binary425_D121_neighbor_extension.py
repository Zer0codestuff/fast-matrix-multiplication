"""One more exact pair-span extension from validated neutral neighboring states."""
from binary425_D115_one_extra_dyad_cosets import *
import subprocess
def emit(r, path):
    X=r['target_coords'];R=r['inside_coords'];T=canon_basis(X);Q=canon_basis(rem(T,1<<j)for j in range(33));B=cols_with_reps(list(Q.values()));assert len(B)==13
    def q(x):return rep(B,rem(T,x))
    U=[(x,q(x)) for x in R]
    V=sorted(r['productive_cosets'],key=lambda x:-len(x['rows']))
    out=[f'{len(X)} {len(U)} {len(V)}']+list(map(str,X))+[f'{x} {b}' for x,b in U]
    for g,v in enumerate(V):
        out.append(f"{g} {len(v['rows'])}");out += [f'{a} {b} {x} {q(x)}' for a,b,x in v['rows']]
    path.write_text('\n'.join(out)+'\n')
    return U,V
def main():
 lo,hi=map(int,__import__('sys').argv[1:]);t0=time.time()
 P=Path('binary425-D119-exact-pairspan-diverse-pool.json')
 J=json.loads(P.read_bytes());X=physical_slices(2,0,1);out=[]
 for id,rec in enumerate(J['pool'][lo:hi],lo):
    T=[tuple(t)for t in rec['terms']];assert calc(T)==target
    r=cosets(T)
    path=Path(f'binary425-D121-neighbor{id:03d}.input')
    A,B=emit(r,path)
    print(id,'parent',rec['parent_seed'],'coset',rec['coset'],'inside',len(A),'extension',len(B),flush=True)
    log=path.with_suffix('.log')
    with path.open()as f,log.open('w')as g:
        z=subprocess.run(['./binary425_D115_one_extra_hyperplanes.run','1','8192','20'],stdin=f,stdout=g,stderr=g).returncode
    assert z==0
    data=log.read_text().splitlines();result=next(x for x in data if x.startswith(('SUCCESS ','NO_SUCH_EXTENSION ')))
    print(result,round(time.time()-t0,2),flush=True)
    if result.startswith('SUCCESS '):
        _,f,g,k,d,outmask=result.split();g,outmask=int(g),int(outmask)
        _,inmask,_,_=next(x for x in data if x.startswith('inside_mask ')).split()
        pairs=[tuple(r['inside'][x])for x in bits(int(inmask))]+[tuple(B[g]['rows'][x][:2])for x in bits(outmask)]
        cat=[(a,b,pair(a,b,10))for a,b in pairs]
        Y=build(cat,X,2,0,1);assert calc(Y)==target and len(Y)<=32
        Path('binary425-D121-RANK32-EXACT.json').write_text(json.dumps({'shape':[4,2,5],'rank':len(Y),'terms':Y,'parent':rec,'neighbor_id':id,'source':path.name,'witness':result},indent=2)+'\n')
        print('VERIFIED BINARY RANK',len(Y),flush=True)
        return
if __name__=='__main__':main()
