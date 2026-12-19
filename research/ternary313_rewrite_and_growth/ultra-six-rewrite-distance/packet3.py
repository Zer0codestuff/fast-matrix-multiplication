#!/usr/bin/env python3
from signed_exterior import *
def main():
 d=json.loads(src.read_bytes());T=[d[k]for k in "uvw"];I=(21,238,247,253,260,261,269,274)
 J=[compress([m[i]for i in I])[1]for m in T];F=[[[T[a][i][j]for j in J[a]]for i in I]for a in range(3)]
 def pack(X):return sum(1<<(j+(32 if x%3==2 else 0))for j,x in enumerate(X)if x%3)
 A,B,C=F
 slices=[pack([sum(a[p]*b[i]*c[j]for a,b,c in zip(A,B,C))for i in range(5)for j in range(5)])for p in range(5)]
 import subprocess
 r=subprocess.run([str(D/"packet3.run")],input="5 5 5\n"+" ".join(map(str,slices)),text=True,capture_output=True,check=True)
 print(json.dumps({"support":I,"field":3,"result":r.stdout.strip()},indent=2))
if __name__=="__main__":main()
