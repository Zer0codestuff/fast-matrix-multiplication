"""Joint ordinary plus cubic star price on two incident rectangular masks."""
from functools import lru_cache
from math import comb
from E35_even_star_tradeoff import candidates


@lru_cache(maxsize=200000)
def choose(d,shared,thin_width,fat_rows):
    """Return maximal directly certified score within the nested-prefix palette.

    The thin leg has shared×thin_width physical zeros; the previous fat
    leg has fat_rows×shared zeros. The third leg may later be masked too.
    """
    ans=None
    for u in range(1,min(d-1,shared)+1):
        a=min(u,thin_width,d-1);c=min(u,fat_rows,d-1)
        if a<3 or c<3:continue
        thin=max(candidates(d,a,thin_width))
        # One request only: A uses its own exact star gauge with prefix
        # row set, independent of how its otherwise free column axis filled.
        assert thin[1]==a
        for b in (0,1,2):
            v=min(d,shared-u-b);s=min(a,c,v)
            if s<3:continue
            if u+v+b>=2*d and b==2:continue
            m=min(c,v);r=c*(2*u+v+b)+(c-2)*m+int(c==u==d-1);z=thin[0]+r+2*comb(s,3)
            t=dict(score=z,s=s,u=u,v=v,boundaries=b,thin_stars=a,fat_stars=c,thin_plan=thin,thin_drop=thin[0],fat_drop=r,cubic_drop=2*comb(s,3),shares=shared,thin_width=thin_width,fat_rows=fat_rows)
            if ans is None or t['score']>ans['score']:ans=t
    return ans
