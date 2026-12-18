#!/usr/bin/env python3
"""One-digit lookback then exact lifting; every accepted step checks all Brent coefficients."""
from mod8_family_obstruction import *
from verify_fmm_f01_completion import completed,full_tensors
from find_rank3_completion import system,solve
from sys import argv


def mask_at(f,bit):return sum(((x>>bit)&1)<<i for i,x in enumerate(f))


def derivative_div2_mod2(terms,v,shape):
    z1=z0=0
    for t,b in zip(terms,v):
        u=[tuple(mask_at(x,j) for x in t) for j in (0,1)]
        for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
            if not b[i]:continue
            p=list(u[0]);p[i]=b[i];lo=rank1(*p,shape)
            p[j]=u[1][j];h1=rank1(*p,shape)
            p[j]=u[0][j];p[k]=u[1][k];h2=rank1(*p,shape)
            z1^=h1^h2^(z0&lo);z0^=lo
    assert not z0
    return z1


def residual_t(terms,bit,T):
    vals,truth=full_tensors(terms);assert truth==T
    assert all((u-v)%(1<<bit)==0 for u,v in zip(vals,T))
    return sum(1<<i for i,(u,v) in enumerate(zip(vals,T)) if ((u-v)>>bit)&1)


def add_digit(terms,digit,v):return [[[x+(1<<digit)*((v>>(48*l+16*m+j))&1) for j,x in enumerate(f)] for m,f in enumerate(row)] for l,row in enumerate(terms)]


def climb(terms,T,start=3,maxprec=20,filebase='at50'):
    shape=(16,16,16);B0=[tuple(lowwords(f) for f in t) for t in terms]
    J=list(jacobian(B0,shape));jlin=system(J);K=kernel(J);G=gauge(B0)
    sp=basis(G);C=[]
    for v in K:
        u=reduce(sp,v)
        if u:sp[u.bit_length()-1]=u;C.append(u)
    V=[decode(c,len(terms)) for c in C];Q0=BinaryQuotient.build(J,4096,0)
    print('jac',len(Q0.basis),'quotient parameters',len(C),flush=True)
    history=[]
    for t in range(start,maxprec):
        r=residual_t(terms,t,T);y=Q0.project(r)
        step={'from_precision':t,'to_precision':t+1,'revised_previous_digit':False,'residual_weight':r.bit_count()}
        if y:
            DD=[derivative_div2_mod2(terms,v,shape) for v in V]
            L=list(map(Q0.project,DD));g=system(L);h=solve(g,y)
            step['next_constraint_rank']=len(g)
            if h is None:
                asq=BinaryQuotient.build(L,len(Q0.free),y);b=next(bits(asq.target));z=Q0.lift_dual(asq.lift_dual(1<<b))
                assert not any((z&c).bit_count()%2 for c in J+DD) and (z&r).bit_count()%2
                step.update({'success':False,'obstruction_weight':z.bit_count(),'obstruction_rows':list(bits(z))})
                history.append(step);break
            offset=xor_words(C[i] for i in bits(h));terms=add_digit(terms,t-1,offset)
            rr=residual_t(terms,t,T);assert not Q0.project(rr)
            # Cross-check derivative modulo the Jacobian against exact Brent evaluation.
            assert Q0.project(r^rr)==xor_words(L[i] for i in bits(h))
            r=rr;step.update({'revised_previous_digit':True,'previous_changes':offset.bit_count()})
        z=solve(jlin,r);assert z is not None
        terms=add_digit(terms,t,z);check=residual_t(terms,t+1,T)
        step.update({'success':True,'new_changes':z.bit_count(),'all_4096_equations':True});history.append(step)
        Path(f'{filebase}_mod{1<<(t+1)}_factors.json').write_text(json.dumps({'terms':terms,'modulus':1<<(t+1),'format':[4,4,4],'count':len(terms),'verified_brent':4096},separators=(',',':'))+'\n')
        print(step,flush=True)
    Path(f'{filebase}_digit_climb.json').write_text(json.dumps(history,indent=2)+'\n')
    tail={k:v for k,v in history[-1].items() if not isinstance(v,list)} if history else {}
    if tail.get('success') is False:print('blocked with prior digit free',tail,flush=True)
    return history


def main():
    terms,_,T,_=completed()
    model=json.loads(Path('at50_mod8_reduced_quadratic.json').read_text());assert int(model['constant'],16)==0
    terms=toggle(terms,int(model['origin'],16));cl=Q=BinaryQuotient.build(jacobian([tuple(lowwords(f) for f in t) for t in terms],(16,16,16)),4096,0)
    r=residual_t(terms,2,T);assert not Q.project(r)
    J=system(Q.columns);z=solve(J,r);assert z is not None
    terms=add_digit(terms,2,z);residual_t(terms,3,T)
    Path('at50_mod8_factors.json').write_text(json.dumps({'terms':terms,'modulus':8,'format':[4,4,4],'count':len(terms),'verified_brent':4096},separators=(',',':'))+'\n')
    climb(terms,T,3,int(argv[1]) if len(argv)>1 else 20)

if __name__=='__main__':main()
