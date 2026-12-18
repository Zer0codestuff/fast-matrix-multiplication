#!/usr/bin/env python3
"""Exact quadratic common-core system for the four 4x4 commuting eigenspace blocks."""
from residual_diagonal_pencil_matcomp import *
def comm(A,B):
    return [sum(A[4*i+k]*B[4*k+j]-B[4*i+k]*A[4*k+j] for k in range(4)) for i in range(4) for j in range(4)]
def dict_rows(E):
    return [dict((j,x) for j,x in enumerate(v) if x) for v in E]
def core(name):
    D0,T,G,Ws,L,X,P,K=setup(name)
    N=[u for n,U,E in Ws for u in U[n:]]
    p=elim(dict_rows(list(zip(*N))),keep=True)[1];assert len(p)==4
    q=[];ix=[]
    for i in range(8):
        v={j:w[i] for j,w in enumerate(p) if i in w}
        if len(elim(q+[v])[0])>len(q):q.append(v);ix.append(i)
    assert len(ix)==4
    print('common-C physical indices',ix,flush=True)
    Kg=[[tuple(u.get(16*l+j,0) for j in range(16)) for u in K] for l in range(4)]
    Dg=[[[F(T[i][2][x])/t if a==b else F(0) for a,(i,t) in enumerate(I) for b in range(4)] for x in ix] for _,_,I in L]
    eqs=[]
    m2={}
    for l in range(4):
        for a,b in itertools.combinations(range(4),2):
            E=[{} for j in range(16)]
            for j,u in enumerate(Kg[l]):
                for i,x in enumerate(comm(u,Dg[l][b])):
                    if x:E[i][16*a+j]=F(x)
                for i,x in enumerate(comm(Dg[l][a],u)):
                    if x:E[i][16*b+j]=F(x)
            for x,y in itertools.product(range(16),repeat=2):
                k=64+(16*a+x)*64+16*b+y
                for i,v in enumerate(comm(Kg[l][x],Kg[l][y])):
                    if v:E[i][k]=F(v)
                m2[k]=(16*a+x,16*b+y)
            eqs.extend(E)
    whole=elim(eqs)[0];lin=elim([{j:x for j,x in e.items() if j<64} for e in eqs])[0]
    pure=[v for j,(v,_) in sorted(whole.items()) if j<64]
    print('quadratic rows',len(eqs),'joint eq span',len(whole),'linearization rank',len(lin),'pure linear rank',len(pure),flush=True)
    out={'coordinate_indices':ix,'relative_C_planes':G,'eigenblocks':[[i for i,t in l[2]] for l in L],
         'eigenspace_B_scale':[[str(t) for i,t in l[2]] for l in L],'base_diagonal_blocks':Dg,
         'kernel_matrix_blocks':Kg,'global_linear_equations':pure,'linearization_kernel':elim([{j:x for j,x in enumerate(u) if x} for u in zip(*[[e.get(k,0) for k in range(64)] for e in eqs])],keep=True)[1],
         'eqs':[{str(j):str(x) for j,x in u.items()} for u in eqs],'quadratic_index':m2}
    (D/(name+'_residual_diagonal_pencil_commutators.json')).write_text(json.dumps(out,default=str,separators=(',',':'))+'\n')
    return out
if __name__=='__main__':core(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
