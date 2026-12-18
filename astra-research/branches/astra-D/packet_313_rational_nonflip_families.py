"""Three exact non-flip families from localized Jacobian witnesses."""
from itertools import product,combinations
from collections import defaultdict, Counter
from fractions import Fraction as Q
from pathlib import Path
import math,json
import numpy as np
from sympy import Poly,QQ,symbols, Rational
from packet_18_exact_infinitesimal_lifts import rational_chart,from_entries,tensor_coeffs,prod,pos
from packet_18_multimode_pivot_beam import START as T,sha,physical,norm,score,canonical,nparen,basis
import packet_313_cross_conics as X

def qr(a):a=Q(a);return Rational(int(a.numerator),int(a.denominator))

def expand(v,k):return [sum(int(a)*int(y) for a,y in zip(v,z)) for z in zip(*basis[k])]

def tensor_term(U):return np.einsum('i,j,k->ijk',*U)

def ratio_roots(U,V,A,B):
    t=symbols('t')
    G=None
    h=next((i for i in range(len(U)) if U[i] or V[i]),None)
    if h is None:return set()
    for i in range(len(U)):
        c,q,r=U[h]*A[i]-U[i]*A[h],U[h]*B[i]+V[h]*A[i]-U[i]*B[h]-V[i]*A[h],V[h]*B[i]-V[i]*B[h]
        if not (c or q or r):continue
        L=Poly(qr(c)+qr(q)*t+qr(r)*t*t,t,domain=QQ)
        G=G.gcd(L) if G is not None else L
        if G.degree()==0:return set()
    return {Q(s) for s in G.ground_roots() if s} if G is not None else set()

def write_germ():
    dd=json.load(open('packet_18_tangent_quotient_result.json'))['extra_tangent_witnesses_mod_prime']
    warm=json.load(open('packet_18_exact_infinitesimal_lifts_result.json'))
    ids=warm['coordinates_sorted_ids']
    den,A=rational_chart()
    O=[]
    for i,Z in enumerate(dd):
        F=from_entries(Z,den,A)
        x={(j,k) for (j,k,h),v in Z}
        special=[(8,1,3),(14,0,1),None][i]
        G=[[v.copy() for v in U] for U in F]
        H=[[np.zeros(len(v),dtype=np.int64) for v in U] for U in F]
        if special:
            j,k,a=special;H[j][k]=G[j][k].copy();G[j][k]*=0
        # Treat ordinary families variable t and the exceptional leg variable s.
        coeff={}
        for U,V,W in zip(A,G,H):
            for sel in product((0,1,2),repeat=3):
                Y=[ (U,V,W)[z][k] for k,z in enumerate(sel)]
                a,b=sel.count(1),sel.count(2)
                if (a,b) not in coeff:coeff[a,b]=np.zeros(tuple(len(r) for r in U),dtype=np.int64)
                coeff[a,b]+=tensor_term(Y)
        coeff={k:v for k,v in coeff.items() if v.any()}
        if special:
            alpha=special[-1]
            assert set(coeff)=={(0,0),(1,0),(0,1),(1,1)}
            assert np.array_equal(coeff[1,0],-coeff[0,1]) and np.array_equal(coeff[1,1],alpha*coeff[0,1])
        else:assert set(coeff)=={(0,0)}
        O.append(dict(direction=i,A=A,G=G,H=H,affected=x,ids=ids,den=den,special=special))
    return O

def candidate(g,v):
    if g['special']:
        alpha=g['special'][-1]
        if v==-Q(1,alpha):return None
        s=v/(1+alpha*v)
    else:s=Q(0)
    return [norm(Q(1,g['den']),[[Q(int(a))+v*int(b)+s*int(c) for a,b,c in zip(x,y,z)]
                                for x,y,z in zip(U,V,W)])
                    for U,V,W in zip(g['A'],g['G'],g['H'])]

def run():
    O=[]
    orig=[tuple(z) for z in T];pre=score(T)
    for g in write_germ():
        ids=g['ids'];affected=g['affected'];a0=g['special'][-1] if g['special'] else 0
        factors={}
        contact_values=defaultdict(set)
        for j,k in affected:
            x,y,z=(expand(g[s][j][k],k) for s in ('A','G','H'))
            if any(z):y=[a0*v+w for v,w in zip(x,z)]
            factors[j,k]=(x,y)
            for i,h in enumerate(X.A[k]):
                if i in ids:continue
                q=nparen(x,y,h.tolist())
                if q:contact_values[q].add((j,k,i))
        for (i,k),(j,l) in combinations(factors,2):
            if k!=l:continue
            u,v=factors[i,k];a,b=factors[j,l]
            for t in ratio_roots(u,v,a,b):
                contact_values[t].add((i,k,ids[j]))
        for (i,k),(u,v) in factors.items():
            for j in range(len(T)):
                if (j,k) in factors:continue
                a=expand(g['A'][j][k],k)
                q=nparen(u,v,a)
                if q:contact_values[q].add((i,k,ids[j]))
        V={*contact_values,*{Q(a,b) for a,b in product(range(-30,31),range(1,15)) if a}}
        found=[];evals=Counter()
        for v in sorted(V,key=lambda a:(a not in contact_values,abs(a.numerator)+a.denominator,a)):
            Q0=candidate(g,v)
            if Q0 is None:continue
            Y=canonical(Q0);s=score(Y);evals[s]+=1
            if s[-1] or s[:3]>pre[:3]:continue
            if v in contact_values or s[:3]<pre[:3]:
                out=dict(t=str(v),score=s,contacts=sorted(contact_values.get(v,[])),replacement=[physical(w) for w in Q0])
                found.append(out)
                if s[:2]<pre[:2]:print('WIN',out,flush=True)
        row=dict(direction=g['direction'],affected=sorted(affected),nonlinear_denominator=(1,a0),tested=len(V),
                 exact_contact_parameters=len(contact_values),direction_contacts_found=len(found),ledger={str(k):v for k,v in evals.items()},candidates=found)
        print({k:v for k,v in row.items() if k not in ('candidates','ledger')},flush=True)
        O.append(row)
        Path('packet_313_rational_nonflip_families_result.json').write_text(json.dumps(dict(sha=sha,sorted_ids=ids,directions=O),indent=2)+'\n')
if __name__=='__main__':run()
