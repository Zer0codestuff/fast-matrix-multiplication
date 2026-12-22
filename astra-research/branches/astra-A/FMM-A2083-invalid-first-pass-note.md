A2082 exploratory run used std::set_symmetric_difference on descending
index lists, which is invalid and could repeat updated slots. The claimed 151
header had 157 actual product rows, was rejected by the independent verifier,
and is not a result. The entire first-pass log is superseded. A2083 sorts
all inputs, verifies uniqueness after each update, and checks the actual
rank sum afresh at every save. Its completed bounded search has no
sub-153 output. Do not cite A2082 exploratory headers or widths.
