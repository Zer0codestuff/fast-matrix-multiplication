"""Reconstruct selected 154-product pole-compensated seed independent of the full sweep."""
from fractions import Fraction as Q
import json,itertools as it,collections as co
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import lseries,pluck
from fmm_a1245_portal_jet_rank_cleanup import jets,shorten,canon
def seed(spec=None):
    if spec is None:
        X=[(Q(1),0)for _ in range(12)];X[11]=(Q(1),-1)
        spec=(X,(0,Q(1),-1))
    X,c=spec
    E=lseries(X,c,emin=-19,emax=11);G=pluck(E);S=[]
    H=[]
    for W in G:
        U=jets(E,W['indices']);R=shorten(U);S+=R
        H.append(dict(slots=W['indices'],shape=W['shape_bound'],jets=len(U),after=len(R)))
    S+=jets(E,[k for k in range(153)if not sum(map(min,E[k]))]);m.brent(S)
    n=len(S);S=shorten(S);m.brent(S)
    return dict(n0=n,n=len(S),basis_poles=H,trace_profile=dict(co.Counter(map(str,map(m.trace,S))))),S
if __name__=='__main__':
    H,S=seed();m.dump_tape('A1236/selected-two-pole-154-exact-seed.json',S,H)
    H.pop('formula');print(H,flush=True)
