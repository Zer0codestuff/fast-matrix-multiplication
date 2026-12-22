"""Verify the six 23-term interface forms, far component literal port,
and extract all inputs to the exact coupled rank20 lifting problem."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
def sc(W,a):
 return {i:z*a for i,z in W.items()if z*a}
def V(W):
 return sorted([i,str(z)]for i,z in W.items())
def main():
 S,_,_,_=frame()
 A=json.loads(Path('FMM-A1814-triple-anchor-localization-result.json').read_text())
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 GG=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 R=[]
 for q in (x for x in A if len(x['groups'])==2):
    i,j,k=q['E'];I=q['groups'][0];old=[i for i in I if i not in q['E']]
    G=[W for W in GG if set(W).issubset(old)]
    B=[pivots(S[x][h]for x in old)for h in range(3)]
    h=next(h for h in range(3)if not residue(S[i][h],B[h])and not residue(S[k][h],B[h]))
    a=next(l for l in range(3)if l!=h and m.ray(residue(S[j][l],B[l]))==m.ray(residue(S[k][l],B[l])));c=3-h-a
    U=[[S[k0][z].copy()for z in (a,h,c)]for k0 in (i,j,k)]
    x,b1,z1=U[0];w,y,z3=U[1];w0,b3,z2=U[2]
    p=residue(w0,B[a]);s=residue(w,B[a]);u=min(s);l=p[u]/s[u]
    assert l
    w0=sc(w0,1/l);b3=sc(b3,l)
    P0=coordinate_target([residue(z1,B[c]),residue(z2,B[c])],residue(z3,B[c]))
    assert P0 and set(P0)=={0,1}
    f=z3.copy();m.add(f,z1,-P0[0]);m.add(f,z2,-P0[1])
    z1=sc(z1,P0[0]);b1=sc(b1,1/P0[0])
    z2=sc(z2,P0[1]);b3=sc(b3,1/P0[1])
    A0=w0.copy();m.add(A0,w,-1)
    assert not residue(A0,B[a])and not residue(f,B[c])
    T1=[[x,b1,z1],[w,y,z3],[w0,b3,z2]]
    def phys(F):
       Y=[None]*3
       for t,u in zip((a,h,c),F):Y[t]=u
       return Y
    assert tensor(list(map(phys,T1)))==tensor([S[i],S[j],S[k]])
    near=next(Z for Z in G if not residue(b1,pivots(S[x][h]for x in Z)))
    far=next(Z for Z in G if Z!=near)
    assert not residue(A0,pivots(S[x][a]for x in near))and not residue(f,pivots(S[x][c]for x in near))
    WN=list(pivots(S[x][h]for x in near).values());WF=list(pivots(S[x][h]for x in far).values())
    E0=coordinate_target(WN+WF,b3);bn={};bf={}
    for j,z in E0.items():m.add(bn if j<len(WN)else bf,(WN+WF)[j],z)
    assert bn and bf and m.ray(bn)!=m.ray(b1)
    hit=[t for t in far if m.ray(S[t][h])==m.ray(bf)]
    assert len(hit)==1
    print(q['E'],(a,h,c),'far literal',hit[0],'near b3 not parallel b1',flush=True)
    R.append(dict(I=I,exterior=q['E'],axes=[a,h,c],near=near,far=far,literal_far=hit,
          a=V(A0),b1=V(b1),b3=V(b3),near_b=V(bn),far_b=V(bf),c=V(f),x=V(x),w=V(w),y=V(y),z1=V(z1),z2=V(z2)))
 with Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
