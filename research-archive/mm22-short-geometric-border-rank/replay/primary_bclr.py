"""Integral BCLR tape in the audited sign convention."""
from primary_corners import fromoutputs

# Landsberg–Ryder arXiv:1509.08323 §6 eq. (2), after shifting t^{-1}.
Y5=fromoutputs([
 "12,0,1", "12,0,-1 22,1,1", "21,0,1",
 "21,0,1 22,1,-1", "21,0,-1 12,0,-1"],
 ["22,0,1 21,0,1", "22,0,1", "21,0,1 12,1,1",
  "21,0,-1 11,1,1 12,1,-1","21,0,1"],
 {22:"1,-1,1 2,-1,1 3,-1,1 5,-1,1",
  11:"1,0,1 2,0,1",12:"2,0,-1",21:"3,-1,1 4,-1,1"})
