#!/usr/bin/env python3
from pair49_shrink import *
def main(args):
    F=json.loads((H/f'strassen_nested_seed49_{args.seed}.json').read_text());ans=[]
    for i,t in enumerate(F[args.begin:args.end],args.begin):
        Q=H/f'strassen_nested_pair_hunt_{args.seed}_{i}.json'
        if Q.exists():continue
        C=Counter();out=[]
        for m in range(3):one(t['terms_mod2'],m,C,out)
        S={'index':i,'pair_rank':t['pair_rank'],'counts':[[k,v] for k,v in C.items()],'schemes':out}
        Q.write_text(json.dumps(S,separators=(',',':'))+chr(10))
        print(i,dict(C),'binary',len(out),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed',type=int,default=5081);p.add_argument('--begin',type=int,default=0);p.add_argument('--end',type=int,default=265)
    main(p.parse_args())
