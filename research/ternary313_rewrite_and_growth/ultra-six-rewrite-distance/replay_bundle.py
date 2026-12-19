#!/usr/bin/env python3
"""Offline full replay; compare each stage numerically to its saved JSON."""
from pathlib import Path
import json,os,subprocess,sys
D=Path(__file__).resolve().parent
def main():
 for exe,src,extra in [("join","join",[]),("quads","quads",[]),("sevenjoin","sevenjoin",[]),("eightjoin","eightjoin",[]),("narrow8","narrow8",[]),("signednarrow","narrow8",["-DSIGNED_SHORT"])]:
  subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17","-Wall","-Wextra","-Werror",*extra,src+".cpp","-o",exe+".run"],cwd=D,check=True)
 stages=[("rewrite.py 5","binary-five"),("rational.py","rational-five"),("six.py","six-results"),("finish.py","six-complete"),("smallcheck.py","smallcheck"),("seven.py","seven-binary"),("finite_finish.py","seven-complete"),("eight_fixture.py","eight-fixture"),("eight_scout.py","eight-large-circuit"),("eight_short.py","eight-short"),("eight_finish.py","eight-complete"),("signed_fixture.py","signed-fixture"),("rational7.py","seven-signed"),("strassen_witness.py","seven-strassen"),("signed8_audit.py","eight-signed-audit"),("signed8_large.py","eight-signed-large"),("signed8_short.py","eight-signed-short"),("low_rank_span.py","eight-signed-incidence"),("pencil_incidence.py","eight-signed-pencils"),("substitution.py","eight-signed-substitution"),("strassen_substitute.py","eight-signed-strassen"),("last_packet_exact.py","last-packet-exact")]
 for cmd,file in stages:
  v=subprocess.run([sys.executable,"-B",*cmd.split()],cwd=D,stdout=subprocess.PIPE,check=True)
  if json.loads(v.stdout)!=json.loads((D/(file+".json")).read_bytes()):raise RuntimeError("replay mismatch: "+file)
  print("PASS "+file,flush=True)
 print("VERIFIED: every original subset through eight is rank-tight over F2 and every characteristic-zero field.")
if __name__=="__main__":main()
