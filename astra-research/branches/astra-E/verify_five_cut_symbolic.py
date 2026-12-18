"""Evaluate every selected symbolic zero and check specialization denominators."""
import json
from five_cut_symbolic import HERE,init,verify_deaths
if __name__=='__main__':
    init(5)
    verify_deaths(json.loads((HERE/'five-cut-death-seed.json').read_text()))
