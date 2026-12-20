"""Exact normalized tangent at the regular ray-collision, reusing verified chart machinery."""
import F366_orly74_full_exact_tangent as Q
s=Q.run.__code__;Q.run.__code__=s.replace(co_consts=tuple(x.replace('F366','F426') if isinstance(x,str)else x for x in s.co_consts))
Q.run('2x6x8_m74_Q_F417-A-collision-1-0.txt.gz',2305843009213693951)
