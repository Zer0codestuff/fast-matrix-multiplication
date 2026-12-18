from packet_18_common_secant import *
C0={}

def candidate(H,envelopes,C):
    out=[]
    for ax in range(3):
        q,p=(ax+1)%3,(ax+2)%3
        F0=np.moveaxis(H,ax,0)[P.ds[ax]:]
        if (q,p)!=tuple(sorted((q,p))):F0=F0.transpose(0,2,1)
        n,m=F0.shape[1:];b,c=P.ds[q],P.ds[p]
        def exp(v):
            x=np.zeros((n,m),dtype=np.int64)
            x[:b,:c]=np.asarray(v).reshape(b,c)
            return x
        E=[exp(x) for x in envelopes[ax].values()]
        EM=P.basis([x.ravel() for x in E])
        D=echelon([P.quotient(f.ravel(),EM) for f in F0]);r=len(D)
        if r!=C-1:continue
        ck=(tuple(tuple(a.ravel()) for a in E),D)
        if ck in C0:
            out.extend(C0[ck]);continue
        DM=P.basis([*[x.ravel() for x in E],*D])
        groups=defaultdict(list);envelope=[];Nsplit=0;Nmat=0
        for t in projective(r):
            new=(mat(t)@mat(D)%3).reshape(n,m)
            v,N=reduce_visible(new,E,b,c)
            if v<2:
                if possible(N,2-v) is not False:envelope.append(t)
                continue
            if v>2:continue
            for s in affine_zero(N):
                H0=(new+np.tensordot(s,mat(E),axes=1))%3
                Nmat+=1
                for a in rank_two_first_parts(H0):
                    k=P.quotient(a,DM)
                    e=next((x for x in k if x),0)
                    if e:
                        groups[tuple(e*x%3 for x in k)].append(t)
                        Nsplit+=1
        L=echelon(envelope)
        hist=Counter(len(echelon([*L,*S])) for S in groups.values())
        mx=max(hist,default=len(L))

        winners=[k for k,G in groups.items() if len(echelon([*L,*G]))==r]
        inside=[]
        for t in projective(r):
            new=(mat(t)@mat(D)%3).reshape(n,m)
            v,N=reduce_visible(new,E,b,c)
            if v<=1 and possible(N,1-v) is not False:inside.append((*t,0))
        Ih=echelon(inside)
        exact=Counter(); surviving=[]
        seen=set()
        for key in winners:
            if key in seen:continue
            u=mat(key);SP=list(inside)
            base=set(Ih)
            count=0;unknown=0
            for t in product(range(3),repeat=r):
                new=(u+mat(t)@mat(D))%3
                v,N=reduce_visible(new.reshape(n,m),E,b,c)
                ans=(v<=1 and possible(N,1-v))
                if ans is False:continue
                if ans is None:unknown+=1
                SP.append((*t,1));count+=1
            r0=len(echelon(SP))
            exact[r0]+=1
            if r0==r+1:surviving.append(dict(key=key,line_count=count,unknown=unknown,coefficients=SP))
        row=dict(axis=ax,quotient_rank=r,low_visible_span=len(L),distinct_common_quotient_lines=len(groups),
                        rank_two_completions=Nmat,splits_with_outside=Nsplit,hist=hist,best_span=mx,
                        exact_inside_rank=len(Ih),after_full_rankone_span=exact,surviving=surviving[:3],
                        n_surviving=len(surviving),excludes=not surviving)
        out.append(row)
        C0[ck]=[row]
    return out

if __name__=='__main__':
    allinfo=[]
    for old in (5,):
        E=json.load(open(f'packet_18_multi_old_helper_screen_{old}_result.json'))['rows']
        targets={r['extension']:[q['helpers'] for q in r['not_excluded']] for r in E}
        for i,(k,L) in enumerate(A.D.GG.items()):
            if i not in targets or not targets[i]:continue
            R=A.D.test(i,k,[*A.D.L0.values(),*L],include_rows=True)
            assert R
            for ids in targets[i]:
                _,H=A.updated(ids)
                out=candidate(H,R['envelope_rows'],old+1)
                row=dict(old_helpers=ids,extension=i,secant=out)
                print({**row,'secant':[{k:v for k,v in x.items() if k != 'surviving'} for x in out]},flush=True)
                allinfo.append(row)
    Path('packet_18_common_secant_full_result.json').write_text(json.dumps(dict(sha=A.h,rows=allinfo),indent=2,default=lambda u:int(u))+'\n')
