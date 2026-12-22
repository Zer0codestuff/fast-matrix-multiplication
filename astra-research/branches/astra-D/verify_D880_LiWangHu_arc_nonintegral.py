#!/usr/bin/env python3
"""A direct exact arithmetic obstruction on the *published* Li-Wang-Hu arc."""
from pathlib import Path
import hashlib,json
from sympy import Matrix,factor,Rational
from audit_D876_LiWangHu_public_arc_palette import parse

def main():
    t,T=parse();i,j=31,3 # Appendix A is one-based: 32 and 4.
    x,y=[factor((Matrix(4,4,T[k][1])*Matrix(4,4,T[k][2])*Matrix(4,4,T[l][0])).trace()) for k,l in [(i,j),(j,i)]]
    assert x==y==-Rational(1,2) and factor(x*y)==Rational(1,4)
    d=dict(source='arxiv:2607.15069v2 Appendix A',source_labels_one_based=[i+1,j+1],
           invariant_traces=[str(x),str(y)],invariant_product='1/4',
           invariant_under='physical sandwich, reciprocal term scaling; relabel/transposition can be undone over the same base ring',
           conclusion='no point of the Appendix A family has an integral-factor representative under these isotopies')
    s=json.dumps(d,indent=2)+'\n';Path('verify-D880-LiWangHu-arc-nonintegral.json').write_text(s)
    print(hashlib.sha256(s.encode()).hexdigest(),json.dumps(d),flush=True)
if __name__=='__main__':main()
