"""Joint exact arithmetic packing from common-factor frames and disjoint mixed patches."""
from pathlib import Path
import json,sys
from verify_tensor import read,check
from binary312_A255_exact_ternary_group_rebase import pack,support

def run(base,group,mixed,out):
 A=json.loads(base.read_text());T=[list(u)for u in zip(*(A[k]for k in 'uvw'),strict=True)]
 R=json.loads(group.read_text())['rounds'][0]['candidates'];P=[dict(p,kind='common frame')for p in R if p['savings']]
 for Z in json.loads(mixed.read_text()):
   for q in Z['results']:
      if 'artifact'not in q or q['obj'][0]!=1:continue
      I=q['changed'];J=json.loads(Path(q['artifact']).read_text());S=[tuple(r)for r in zip(*(J[k]for k in 'uvw'),strict=True)]
      G=[list(S[i])for i in I];assert all(S[i]==tuple(t)for i,t in enumerate(T)if i not in I)
      gain=sum(sum(map(support,T[i]))-sum(map(support,r))for i,r in zip(I,G,strict=True))
      if gain>0:P.append(dict(slots=I,savings=gain,replacement=G,kind='mixed',artifact=q['artifact']))
 gain,J=pack(P);S=T.copy();U=set()
 for j in J:
    p=P[j];I=p['slots'];assert not U.intersection(I);U.update(I)
    for i,x in zip(I,p['replacement'],strict=True):S[i]=x
 T0={k:list(t)for k,t in zip('uvw',zip(*S,strict=True),strict=True)};T0.update(n=A['n'],m=A['m'])
 file=out.with_name(out.stem+'_scheme.json');file.write_text(json.dumps(T0,separators=(',',':'))+'\n')
 shape,terms,_,_,sha=read(file);z=check(shape,terms,'ZT')
 assert z['active_products']==313 and z['violations']==0
 info=dict(savings=gain,candidates=len(P),selected=[{k:v for k,v in P[j].items()if k in ('kind','slots','savings','artifact')}for j in J],verification=z,sha=sha,artifact=file.name)
 out.write_text(json.dumps(info,indent=2)+'\n');print(info,flush=True)
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
