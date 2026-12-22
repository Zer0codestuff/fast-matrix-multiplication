#!/usr/bin/env python3
"""Bivariate formal solution or obstruction for fixed-U/fixed-V exact slices."""
from pathlib import Path
from math import lcm,gcd
import hashlib,json,numpy as np
from verify_D878_DPS48_other_fixed_leg_tangents import matrices
from verify_D873_DPS48_full_tangent import raw,mod,rec
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def run(T,alpha,depth=8):
    axis='UVW'.index(alpha['fixed_axis'])
    order,(U,V,W),J,_=matrices(T,axis);p0=1009
    forbidden=set(alpha['gauge_coords'])
    free=[j for j in range(1536)if j not in forbidden]
    C=J[free].T.astype(np.int64)
    ic=piv(C.tolist(),p0);ir=piv(C[:,ic].T.tolist(),p0)
    assert len(ic)==len(ir)==1471
    J0=C[:,ic];M=J0[ir,:];out=dict(fixed_axis=alpha['fixed_axis'])
    c=[free[j]for j in ic]; invs={}
    S={(0,0):(np.column_stack((U,V)),1)}
    for seed,k in zip(alpha['exact_sparse_tangent_basis'],((1,0),(0,1))):
        x=np.zeros(1536,np.int64)
        for i,v in seed:x[i]=v
        S[k]=(x.reshape(48,32),1)
    for n in range(2,depth+1):
        keys=[(i,n-i)for i in range(n+1)]
        rhs=[];rd=[]
        for a,b in keys:
            pp=[(x,y)for x in range(a+1)for y in range(b+1)if x+y not in (0,n)]
            dd=lcm(*(S[x,y][1]*S[a-x,b-y][1] for x,y in pp)); rd.append(dd)
            q=np.zeros(4096,np.int64)
            for x,y in pp:
                m,md=S[x,y];h,hd=S[a-x,b-y];c0=dd//(md*hd)
                if int(np.max(np.abs(m)))*int(np.max(np.abs(h)))*int(np.max(np.abs(W)))*c0*48*len(pp)>=2**59:
                    raise OverflowError('jet integer width')
                q-=c0*np.einsum('ti,tj,tk->ijk',m[:,:16],h[:,16:],W).reshape(-1)
            rhs.append(q)
        rhs=np.array(rhs,dtype=np.int64).T
        M0=1;D=None;got={}
        for p in (65521,65519,65497,65479,65449,65447):
            if p not in invs:
                try:invs[p]=mod(M%p,p).inv()
                except ZeroDivisionError:continue
            R=invs[p]*mod(rhs[ir,:]%p,p)
            rr=np.array(list(map(int,R.entries())),dtype=np.int64).reshape(1471,n+1).T
            E=(J0@rr.T-rhs)%p
            ax=np.argwhere(E)
            if len(ax):
                i,j=map(int,ax[0]);Q=mod(J0[i:i+1,:]%p,p)*invs[p]
                out.update(status='obstruction',degree=n,monomials=keys,prime=p,
                           tensor_row=i,denominators=rd,coefficients_to_select_pivot_rows=
                           [[int(k),int(v)]for k,v in zip(ir,Q.entries())if v],
                           obstruction_values_all_monomials_same_exact_unit_row_residual=E[i,:].tolist())
                break
            if D is None:D=rr
            else:
                q=pow(M0,-1,p)
                D=D+M0*((rr-D)*q%p)
            M0*=p
            for i,k in enumerate(keys):
                if i in got:continue
                R=[rec(int(w),M0)for w in D[i]]
                if None in R:continue
                dd=lcm(*(v.denominator for v in R))
                v=np.array([int(dd*w)for w in R],dtype=np.int64)
                if np.any(J0@v-dd*rhs[:,i]):continue
                z=np.zeros(1536,dtype=np.int64);z[c]=v;den=dd*rd[i];g=gcd(den,*z.tolist())
                S[k]=(z.reshape(48,32)//g,den//g);got[i]=True
            if len(got)==len(keys):
                print(alpha['fixed_axis'],n,'exact',len(got),p,flush=True);break
        else:
            out.update(status='reconstruction_incomplete',degree=n,completed_mononials=len(got))
        if 'status'in out:break
    else:out.update(status='all_orders_lift_exact',degree=depth)
    out['jet']=[[list(k),d,[[int(i),int(v)]for i,v in enumerate(x.reshape(-1))if v]]for k,(x,d) in sorted(S.items())if k!=(0,0)]
    return out

def main():
    T,ds,_=raw();types=json.loads(Path('verify-D878-DPS48-other-fixed-leg-tangents.json').read_text())
    for axis in types:
        r=run(T,axis,depth=8);d=json.dumps(r,indent=2)+'\n'
        Path('verify-D879-DPS48-fixed-'+r['fixed_axis']+'-jets.json').write_text(d)
        print(hashlib.sha256(d.encode()).hexdigest(),r['fixed_axis'],r['status'],r['degree'],flush=True)
if __name__=='__main__':main()
