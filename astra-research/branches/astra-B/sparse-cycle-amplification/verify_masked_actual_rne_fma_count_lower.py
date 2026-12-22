#!/usr/bin/env python3
"""Exact finite FMA baseline replay with a zero nominal fused output and a constant one."""
from fractions import Fraction as F
from collections import Counter
from random import Random
import json
from verify_masked_actual_rne_digital_torus import rn,grid,p2,exponent,Z
from verify_masked_fma_stable_two_calls import fma

def run():
    rr=Random(170189); out=Counter()
    for p in (9,12,17,24):
        u=p2(-p); L=F(64); BL=3*L
        for rep in range(768):
            def sample():
                return F(rr.randrange(2**(p-1),2**p),2**(p-1))
            x,y,z=sample(),sample(),sample()
            qH=(3*x+1)*(y+1); qL=x*z; qD=x*y
            a0=rn(rn(3*x,p)+1,p); b0=rn(y+1,p); qHp=a0*b0
            PH=rn(qHp,p); PL=rn(qL,p); PD=rn(qD,p)
            P3=rn(3*x,p); P4=rn(y+1,p)
            nH=(PH/u)//BL; KH=(PH/u)%BL; ZH=(PH-qHp)/u
            nL=(PL/u)//BL; KL=(PL/u)%BL; ZL=(PL-qL)/u
            rho=((qD-qH/3)/u)%L
            BD=BL*nH/3+(qD-qH/3)/u-rho
            sd=p2(exponent(qD)+1)
            label=grid((KH-ZH)/3+rho+(qH-qHp)/(3*u),sd)
            assert BD+label==PD/u
            # Transfer baseline for pre-multipliers 3*x and y+1: remove fixed
            # macro period and preserve exact coarse rounding at its own grid.
            def word(t,nom):
                b=(nom/u//L)*L
                return b,t/u-b
            B3,K3=word(P3,3*x); B4,K4=word(P4,y+1)
            C0=rn(3*PD,p); BC0=3*BD
            KC0=grid(3*label,p2(exponent(3*PD)+1))
            assert BC0+KC0==C0/u
            U=rn(C0+P3,p); BU=BC0+B3
            KU=grid(KC0+K3,p2(exponent(C0+P3)+1))
            assert BU+KU==U/u
            V=rn(U+P4,p); BV=BU+B4
            KV=grid(KU+K4,p2(exponent(U+P4)+1))
            assert BV+KV==V/u
            cancelled=BL*nH-BV
            expected=3*rho+((3*x)/u)%L+((y+1)/u)%L
            assert cancelled==expected  # bilinear high period AND all affine macroscopic parts cancel.
            known_raw=cancelled+KH-ZH-KV
            assert known_raw==(qHp-V)/u
            F0=fma(a0,b0,-V,p)
            assert F0/u==rn(known_raw,p)                 # nominal zero physical fused output
            C=rn(1-V,p); kgrid=p2(exponent(1-V)+1)
            kC=grid(-KV,kgrid)
            assert C/u==1/u-BV+kC
            F1=fma(a0,b0,C,p)
            known_const=1/u+cancelled+KH-ZH+kC
            assert u*known_const==qHp+C
            assert F1==rn(u*known_const,p)               # nominal constant on binade boundary
            out['zero_fused_outputs']+=1
            if known_raw: out['nominal_zero_actual_nonzero']+=1
            if known_const<1/u: out['constant_fused_side_below']+=1
            if known_const>1/u: out['constant_fused_side_above']+=1
            # The low-phase effect in output is exactly its isolated error,
            # plus the finite coarse decoder lookup, including F0 RNE.
            O=rn(PL+F0,p); so=p2(exponent(PL+F0)+1)
            low_lookup=grid(KL+F0/u,so)
            assert O/u==BL*nL+low_lookup
            assert (O-qL)/u == ZL + (low_lookup-KL)
            if ((KL+F0/u)/so).denominator==2: out['downstream_coarse_ties']+=1
            if grid(KL+known_raw,so)!=low_lookup: out['ignored_zero_fused_fine_mutants']+=1
            if grid((KH-ZH)/3+(qH-qHp)/(3*u),sd)!=label: out['ignored_affine_residue_mutants']+=1
    for p in (9,12,17,24):
        u=p2(-p)
        # A fixed coarse-shift tap supplies the micro value u/4 on this
        # physically representable fixture; a prior ordinary product by 1
        # delivers the tap to the fused addend circuit.
        x=F(1,8)+u/4
        assert rn(x,p)==x
        tap=rn(x-rn(rn(24+x,p)-24,p),p)
        assert tap==u/4
        prev=rn(tap*1,p)
        f0=fma(tap,tap,rn(2*prev,p),p)
        assert f0==u/2
        # Removing the O(u^2) rounding on the nominal-zero FMA changes a
        # downstream positive-mass type tie; the lower must budget a label.
        ordinary=F(3,4)
        actual=rn(ordinary+f0,p)
        mutant=rn(ordinary+tap*tap+u/2,p)
        assert actual==ordinary and mutant==ordinary+u
        out['micro_zero_rounding_tie_mutants']+=1
    assert out['nominal_zero_actual_nonzero'] and out['ignored_affine_residue_mutants']
    assert out['constant_fused_side_below'] and out['constant_fused_side_above'] and out['downstream_coarse_ties']
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=="__main__":run()
