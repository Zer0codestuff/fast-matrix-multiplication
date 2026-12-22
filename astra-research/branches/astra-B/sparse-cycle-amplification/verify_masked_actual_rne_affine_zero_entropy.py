#!/usr/bin/env python3
"""Exact finite affine periods, nominal-zero taps and decoder grid replay."""
from fractions import Fraction as F
from collections import Counter
import json
from random import Random
from verify_masked_actual_rne_digital_torus import SLP, rn, grid, p2, exponent, Z

def main():
    rr=Random(601291)
    D=SLP(7); z=D.sub(D.sub(D.sub(0,D.mul(3,1)),2),3)
    ztap=D.add(z,4); cz=D.sub(5,6)
    out=D.add(D.add(1,ztap),cz)
    rows=D.rows()
    # Coefficient order XY, X, Y, constant.
    qb=[(3,3,1,1),(1,0,0,0),(0,3,0,0),(0,0,1,1),(0,0,0,0),(0,0,0,1),(0,0,0,1)]
    nomc=[tuple(sum(h*q[k] for h,q in zip(row,qb)) for k in range(4)) for row in rows]
    assert nomc[out]==(1,0,0,0)
    lam=[F(1),F(1,3),Z,Z,Z,Z,Z]
    counts=Counter()
    for p in (9,12,17,24):
        u=p2(-p); L=F(256); BL=3*L; R=F(24)
        for rep in range(600):
            # Dyadics in [1,2); Y+1 can hit rounding ties in next binade.
            x=F(rr.randrange(2**(p-1),2**p),2**(p-1))
            y=F(rr.randrange(2**(p-1),2**p),2**(p-1))
            nx=rn(rn(R+x,p)-R,p)
            atap=rn(nx-x,p)
            dx=rn(3*x,p); yy=rn(y+1,p)
            idealA=[3*x+1,x,3*x,F(1),Z,F(1),F(1)]
            idealB=[y+1,y,F(1),y+1,y,F(1),F(1)]
            realA=[rn(dx+1,p),x,dx,F(1),atap,rn(1+atap,p),F(1)]
            realB=[yy,y,F(1),yy,y,F(1),F(1)]
            q=[l*r for l,r in zip(idealA,idealB)]; qp=[l*r for l,r in zip(realA,realB)]
            P=[rn(t,p) for t in qp]; Mq=[t/u for t in q]; Rq=[t/u for t in P]
            fam=[(a-a0)/u*b0+(b-b0)/u*a0 for a,b,a0,b0 in zip(realA,realB,idealA,idealB)]
            e=[(a-a0)*(b-b0)/u**2 for a,b,a0,b0 in zip(realA,realB,idealA,idealB)]
            assert all(t/u==v+z+u*j for t,v,z,j in zip(qp,Mq,fam,e))
            E=[t-l*q[0] for t,l in zip(q,lam)]; rho=[(z/u)%L for z in E]
            nn=Rq[0]//BL; K=Rq[0]%BL; Z0=(P[0]-qp[0])/u
            assert Rq[0]==BL*nn+K and rho[0]==0
            Base=[l*BL*nn+z/u-g for l,z,g in zip(lam,E,rho)]
            for j in (1,2,3,5,6):
                sj=p2(exponent(qp[j])+1)
                zj=lam[j]*(K-Z0)+rho[j]+fam[j]-lam[j]*fam[0]+u*(e[j]-lam[j]*e[0])
                assert Base[j]%L==0
                assert Rq[j]==Base[j]+grid(zj,sj)
                if (zj/sj).denominator==2: counts['dependent_product_ties']+=1
                if j==1:
                    wrong_base=Base[j] # same baseline, then omitting affine residue is wrong
                    counts['missing_affine_residue_mutants']+=int(wrong_base+grid(zj-rho[j],sj)!=Rq[j])
            counts['odd_affine_residue_paths']+=int(rho[1].denominator%3==0)
            counts['constant_product_below_boundary']+=int(qp[5]<1)
            counts['constant_product_above_boundary']+=int(qp[5]>1)
            assert Base[4]==0 and Rq[4]==rn(fam[4]+u*e[4],p)
            v,pre=D.eval(P,'round',p)
            info=[]
            for j,w in enumerate(D.g):
                form=nomc[D.n+j]; norm=DOT(form,(x*y,x,y,F(1)))
                zphys=pre[j]
                if not any(form):
                    info.append(None)
                else:
                    if not zphys: break
                    info.append(p2(exponent(zphys)+1))
            if len(info)!=len(D.g): counts['active_zero_skips']+=1; continue
            def decode(Bass,Pss,shifts=0):
                rem=[z-b for z,b in zip(Pss,Bass)]; bb=list(Bass)
                for j,wire in enumerate(D.g):
                    base=sum(t*bb[k] for t,k in wire); w=sum(t*rem[k] for t,k in wire)
                    if info[j] is None:
                        assert base==-DOT(rows[D.n+j],rho)
                        assert not any(nomc[D.n+j])
                        got=rn(base+w,p)-base
                        if not shifts: counts['zero_wire_baseline_mutants']+=int(rn(w,p)!=got)
                    else:
                        scale=info[j]
                        assert base%(2*scale)==0
                        got=grid(w,scale)
                        if not shifts: counts['coarse_decoder_ties']+=int((w/scale).denominator==2)
                    bb.append(base);rem.append(got)
                return bb,rem
            B0,r0=decode(Base,Rq)
            assert [b+r for b,r in zip(B0,r0)]==[z/u for z in v]
            m=rr.randrange(-20,21)
            step=[l*BL*m for l in lam]
            B1,r1=decode([a+b for a,b in zip(Base,step)],[a+b for a,b in zip(Rq,step)],1)
            assert r0==r1
            qmut=P.copy(); qmut[4]=0
            vm,_=D.eval(qmut,'round',p)
            counts['omitted_zero_tap_mutants']+=int(vm[out]!=v[out])
            counts['physical_replays']+=1
    assert counts['missing_affine_residue_mutants'] and counts['omitted_zero_tap_mutants']
    assert counts['constant_product_above_boundary'] and counts['constant_product_below_boundary']
    print(json.dumps(counts,indent=2,sort_keys=True))

def DOT(x,y): return sum(a*b for a,b in zip(x,y))
if __name__=="__main__": main()
