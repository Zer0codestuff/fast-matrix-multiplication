#!/bin/zsh
set -eu
for i in {1..120}; do
  if grep -q '^hist 11 11 ' C-FMM-688-progress.log; then break; fi
  sleep 15
done
if ! grep -q '^hist 11 11 ' C-FMM-688-progress.log; then echo 'Koszul base not finished'; exit 2; fi
./fmm_Ballard_eleven_exterior_quotient C-FMM-223-Ballard-matroid-seed.txt C-FMM-688-Ballard-eleven-post-koszul.txt 2 0 C-FMM-692-Ballard-eleven-one-quotient.txt 2> C-FMM-692-progress.log
./fmm_Ballard_eleven_two_rankone_quotient C-FMM-223-Ballard-matroid-seed.txt C-FMM-688-Ballard-eleven-post-koszul.txt 2 0 C-FMM-693-Ballard-eleven-two-quotient.txt C-FMM-692-Ballard-eleven-one-quotient.txt 2> C-FMM-693-progress.log
