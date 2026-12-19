"""Compile an exact weighted B/C staircase-flow assignment into one-defect E35 bases."""
from pathlib import Path
P=Path(__file__).resolve().parent
s=(P/'materialize_E35_one_defect_C_lower_staircase.py').read_text()
s=s.replace(",include_L='--include-L' in sys.argv,include_2='--include-2' in sys.argv,anchor_C='--anchor-C' in sys.argv)",")")
s=s.replace('from E35_staircase_A_cohort_optimality import schedule,B_schedule','from E35_staircase_A_cohort_optimality import schedule,B_schedule\nfrom E35_joint_C_B_deadline_flow import optimal')
s=s.replace('paired=False,short_units=False','paired=False,short_units=False,csteps=None,bfirst=(),cfirst=(),free_units=False,lower_positions=None,filtered_units=False')
s=s.replace('L=d-1;I=[i for i in range(L)if i!=3]+[3]', 'L=d-1;I=[i for i in range(L)if i!=3]+[3];assert len(set(bfirst))==len(bfirst) and all(j in I[:-1]for j in bfirst);I=list(bfirst)+[i for i in I if i not in bfirst]')
s=s.replace('gL=((L,1),(X,1))', 'gL=((L,1),(X,1)) if not free_units else long')
s=s.replace('    if short_units:', '    if free_units:\n        assert ta==0 and (alllower or wc-cu>=d)\n        al=[((i,1),)for i in order0]\n    if short_units:')
s=s.replace('    if short_units:', '    if filtered_units:\n        rank_L=order0.index(L)+1;assert rank_L<=wc-cu\n        bound=min([wc-cu]+[w-lower_at(w)for w in steps if w-lower_at(w)>=rank_L])\n        al=[((i,1),)if j<bound else al[j]for j,i in enumerate(order0)]\n    if short_units:')
s=s.replace('alllower=(wa==wb==0 and wc==cu==d)','alllower=(wa==0 and wc==cu==d);assert csteps and len(csteps)<n and all(0<=v<=wc for v in csteps)\n    raw_C=(wc,)+csteps;raw_C=raw_C+(0,)*max(0,wb-len(raw_C));lower_positions=tuple(range(1,cu+1))if lower_positions is None else lower_positions\n    assert tuple(sorted(set(lower_positions)))==lower_positions and len(lower_positions)==cu and all(1<=x<=wc for x in lower_positions)\n    lower_at=lambda w:sum(j<=w for j in lower_positions)\n    cste=(wc,)+tuple(lower_at(w)for w in raw_C[1:])')
s=s.replace('schedule([max(0,w-cu)for w in steps]', 'schedule([w-lower_at(w)for w in steps]')
s=s.replace('short_basis=lower_first+al+lower_extra','lcx=iter(lower_first);others=iter(al+lower_extra);js=set(lower_positions);short_basis=[next(lcx)if j in js else next(others)for j in range(1,X+1)]')
s=s.replace('    Cstars=lc[:cs];assert len(Cstars)==cs','''    eleg=[h for h in lower_labels if h!=2 and 1<=h<L];assert len(set(cfirst))==len(cfirst) and all(h in eleg for h in cfirst);eleg=list(cfirst)+[h for h in eleg if h not in cfirst];lower_labels=eleg+[h for h in lower_labels if h not in eleg]
    joint,plan=optimal(d,bsteps,cste,cu,len(eleg),alllower=alllower)
    mC=tuple((j,k)for m,j,k,v in plan if m=='C');mB=tuple((j,k)for m,j,k,v in plan if m=='B');special=next((j for m,j,k,v in plan if m=='X'),None)
    usedC={lower_labels[k-1]for j,k in mC if k is not None};Cfree=iter(h for h in lc if h not in usedC)
    Cplace={j:lower_labels[k-1] if k is not None else next(Cfree)for j,k in mC};Cstars=list(Cplace.values());assert len(set(Cstars))==len(Cplace)
    b_used={I[k-1]for j,k in mB if k is not None};Bfree=iter(h for h in I[:d-2]if h not in b_used)
    H=[I[k-1]if k is not None else next(Bfree)for j,k in mB];active_stars=[j for j,k in mB]''')
a=s.index('    survivors=');b=s.index('    RBL=',a)
s=s[:a]+'''    def F0(tag):return factor(U[ind[tag]][1][1],n)
    def F2(tag):return factor(U[ind[tag]][1][2],X)
    rC={h:((d,1),(d+h,-1))for h in Cstars}
    rho=[F0(('vert',(i,),0))[0]for i in range(d)]
'''+s[b:]
s=s.replace('for j,h in enumerate(Cstars,1)','for j,h in Cplace.items()')
s=s.replace('if support(Z0,right)<=set(range(X-cu,X)):Cex.append(i)','if support(Z0,right)<=set(range(X-raw_C[j],X)):Cex.append(i)')
s=s.replace('    assert len(extra)+len(Ts)>=Bopt','')
a=s.index('    assert len(Cex)==');b=s.index('    Rb0=',a)
s=s[:a]+'''    assert len(Cex)+len(extra)+len(Ts)>=joint,(len(Cex),len(extra),len(Ts),joint)
'''+s[b:]
a=s.index('    GV=');b=s.index('    G2,Z2,dG2=',a)
s=s[:a]+'''    fixed={0:p};fixed.update((j,pivots[h])for j,h in Cplace.items());fixed.update((j,clean(B2[j]))for j in range(1,wb)if j not in Cplace)
    ER=Echelon();assert all(ER.add(v)for v in fixed.values())
    spare=iter(clean(((i,1),))for i in range(n));GV=[]
    for j in range(n):
        if j in fixed:v=fixed[j]
        else:
            v=next(v for v in spare if ER.add(v))
        GV.append(v)
'''+s[b:]
s=s.replace('    CHset={(X,j)for j in JC}|{(X-i,j)for i in range(1,cs+1)for j in range(X-cu,X)}','    CHset={(X-i,j)for i,v in enumerate(raw_C)for j in range(X-v,X)}')
s=s.replace('triple-staircase-s{s}','coupled-flow-s{s}').replace('C{wc}x{cs}x{cu}',"C{wc}x{cu}x{'_'.join(map(str,csteps))}")
s=s.replace("{chr(45)+chr(112)+chr(97)+chr(105)+chr(114) if paired else chr(0)[:0]}", "{chr(45)+chr(112)+chr(97)+chr(105)+chr(114) if paired else chr(0)[:0]}{chr(45)+chr(98)+chr(95).join(map(str,bfirst)) if bfirst else chr(0)[:0]}{chr(45)+chr(99)+chr(95).join(map(str,cfirst)) if cfirst else chr(0)[:0]}{chr(45)+chr(117)+chr(110)+chr(105)+chr(116) if free_units else chr(0)[:0]}{chr(45)+chr(102)+chr(117) if filtered_units else chr(0)[:0]}")
s=s.replace('C_lower_extra=Cex','C_lower_extra=Cex,lower_positions=lower_positions,flow_proven_score=joint,flow_assignments=plan')
s=s.replace("-C{wc}x{cu}x{'_'.join(map(str,csteps))}","-C{wc}x{cu}x{'_'.join(map(str,csteps))}{chr(45)+chr(112)+chr(111)+chr(115)+chr(95).join(map(str,lower_positions)) if lower_positions!=tuple(range(1,cu+1)) else chr(0)[:0]}")
s=s.replace("short_units='--short-units' in sys.argv)","short_units='--short-units' in sys.argv,csteps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--C-steps=')),None),bfirst=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--B-first=')),()),cfirst=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--C-first=')),()),free_units='--free-units' in sys.argv,lower_positions=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--lower-positions=')),None),filtered_units='--filtered-units' in sys.argv)")
(P/'materialize_E35_one_defect_C_B_flow.py').write_text(s)
