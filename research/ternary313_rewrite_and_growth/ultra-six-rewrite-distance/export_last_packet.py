#!/usr/bin/env python3
"""Extract the isolated rank-eight tensor as a small standalone record."""
from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent
def main():
 raw=(D.parent/"astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json").read_bytes()
 sha=hashlib.sha256(raw).hexdigest();assert sha=="3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef"
 T=json.loads(raw);S=[21,238,247,253,260,261,269,274]
 axes=[("v",[3,4,12,22,13]),("w",[7,25,31,24,0]),("u",[0,23,1,2,21])]
 parts=[[[T[k][i][j]for j in K]for k,K in axes]for i in S]
 print(json.dumps({"format":"explicit rank-one sum of a general three-way tensor, not a stand-alone 5x5 matrix multiplication algorithm","tensor_shape":[5,5,5],"source_sha256":sha,"source_slots_zero_based":S,"source_mode_and_coordinate_selections":axes,"terms":parts,"complex_rank":8,"complex_border_rank":8,"certificate":"last_packet_exact.py"},indent=2))
if __name__=="__main__":main()
