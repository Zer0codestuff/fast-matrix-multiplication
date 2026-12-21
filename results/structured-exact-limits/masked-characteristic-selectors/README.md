# Characteristic-selective exact compilation of masked products

The same finite output mask can require more scalar products in any
prescribed finite set of prime characteristics, and in no other
characteristic, for the exact compiler considered here. It uses integer
width-two six-cycle kernels, arbitrary linear contracted-coordinate
encoders, and separately paid residual dot products.

[The theorem and full proof](prime-cycle-review/README.md) specify the
model, the lower bound against arbitrary oblique encoders, and the
prime-uniform construction. The prime-2 example is a complete integer
and dyadic comparison (1,088 versus 1,086). The prime-3 compact witness
gives 42,744 versus 42,742. Copies give unbounded additive gaps. This
result is not a lower bound on unrestricted tensor rank, and not an
ordinary square matrix multiplication record.

To reproduce all artifacts offline, run 'bash replay-all.sh' from
this directory. The prime-2 verification expands the complete ordered
Brent support and proves all missed entries are zero. The prime-3
verification uses exact local Brent checks and all projector and
complement coefficients, giving an exact factorized check of the
global tensor.
