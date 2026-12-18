"""Reproduce the exact C26/C27 additive bounds and classical leaf crossovers."""
from pathlib import Path
import json

def base(d):return (8*d**3+36*d*d+34*d+12)//3
def rank(d,v):
    if v=='c26':return base(d)-48*d-44
    if v=='homogeneous':return base(d)-54*d-66
    return base(d)-57*d-17
def shape(d,v):return (2*d-(7 if v=='homogeneous' else 6),2*d-(1 if v=='mixed' else 0),2*d)
def C(d,v):
    R=base(d);m=d-6;r=rank(d,v);a,b,c=shape(d,v)
    prep=3*(20*d*d+62*d+8)
    source_excess=48*d+114
    weight_src=8*d*d+18*d+10
    improved_H=-(12*d*d-10*d-5);shared_edges=-(24*d*d-24*d-12);fused_cells=-9*(d-1)*(d-2)
    steiner=-m*(m-1)*(m-8)
    prep_C=23*m+360;rank_changes=342*m+354;pencils=336
    defer=-(4*d*d-12*d-28*m-3)
    seventh=13*m+206 if v=='homogeneous' else 9*m+221 if v=='mixed' else 0
    z=6*R+prep+source_excess+weight_src+improved_H+shared_edges+fused_cells+steiner+prep_C+rank_changes+pencils+defer+(r-a*c)+seventh
    B={'c26':(794,-306),'homogeneous':(845,-46),'mixed':(857,-301)}[v]
    assert z==7*r-d**3+42*d*d+B[0]*d+B[1]
    return z
def gap(d,v,b):
    a,n,c=shape(d,v)
    return (a*n*c-rank(d,v))*(2*b-1)-(C(d,v)-a*c*(n-1))
if __name__=='__main__':
    A=[];s={'c26':(794,-306),'homogeneous':(845,-46),'mixed':(857,-301)}
    for v in s:
        R={}
        for b in (2,3,4,5):
            d=next(i for i in range(11,1000) if gap(i,v,b)>0)
            q=[gap(d+j,v,b) for j in range(4)];w=[q[j+1]-q[j] for j in range(3)];u=[w[j+1]-w[j] for j in range(2)]
            assert w[0]>0 and u[0]>0 and u[1]>u[0]
            R[b]=dict(d_min=d,positive_margin=q[0],previous=None if d==11 else gap(d-1,v,b))
        A.append(dict(variant=v,polynomial_coefficients_after_7r=[-1,42,*s[v]],crossover=R,
                     examples=[dict(d=d,shape=shape(d,v),products=rank(d,v),linear=C(d,v)) for d in (11,14,19,20,30)]))
    Path('C26-C27-SUB-SEVEN-BUDGET.json').write_text(json.dumps(A,indent=2)+'\n')
    print([(a['variant'],a['crossover']) for a in A],flush=True)
