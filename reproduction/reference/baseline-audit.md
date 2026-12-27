# Audit of the starting arguments

The reference model is the one in RESEARCH-OBJECTIVE.md. The comparison with
Ho uses arXiv:2608.13651v1 §9, paragraph “The multivariate frontier”. It
poses both order questions at fixed dimension and reports the exact planar
value as open. The first two arguments in BASELINE.md concern the unrestricted
class. Only the last one analyzes the functional midpoint. This audit uses
real deterministic actions with no bound on their magnitude.

## Active upper bound

1. Put L = nΔ. The entry bound gives the induced infinity norm at most L. For
   the first probe the relative error is at most 1/(4n). For step i > 1 the
   numerator of the relative error is at most
   L(1+1/(2n)) r_(i-1) + 1 ≤ 2(L+1) r_(i-1). The ratio is at most 1/(2n).
   These bounds concern single columns in the vector maximum norm.
2. Each row of X D^{-1} - I has n entries of absolute value at most 1/(2n).
   Thus the induced norm is at most 1/2. The inverse series and **left**
   multiplication by D^{-1} give ||X^{-1}||∞ ≤ 2/r_1.
3. The nth data column uses x_(n+1) and u_n = 0. The action at n+1 is
   causal. The rows of W have absolute sum at most n, so the induced error is
   at most 2n/r_1 = 1/2. Consistency of the estimate is unnecessary.
4. M = 2(L+1) r_n controls every probe and the final measurement. Since
   M ≥ 2, the recurrence R' ≤ R/2 + 1 keeps the state inside the same box.
   This argument also covers n = 1 and Δ = 0.

## Fixed-matrix lower bound

1. Of the two kicks ±(1,...,1), at least one gives squared Euclidean norm
   at least n, since the average is n + ||u_0||₂². The new coordinate along
   v_1 is positive.
2. Inductively write x_t as an earlier-span vector plus r_t v_t with r_t
   positive. The already assigned images are in S_t. Choose v_(t+1) along
   the nonzero projected action, or arbitrarily in the orthogonal complement
   for a zero projection. All of the next residual is along this new
   direction and has coefficient ||P_(S_t^perp)u_t||₂ + Δ r_t + 1.
   Hence the two definitions of S_(t+1) agree. There is room up to t = n-1.
3. At t = n the preceding images lie in span(v_2,...,v_n). Closing with
   sign along v_1 aligned with the action gives the absolute component
   at least Δ r_n + 1. The infinity norm is at least this component divided
   by sqrt(n). The recurrence gives exactly the stated lower bound, including
   the empty intermediate construction for n = 1.
4. A is Δ times a signed cyclic permutation in the constructed orthonormal
   basis. Every entry is bounded by Δ. For Δ = 0 this avoids dividing by Δ.
   All disturbances obey the vector bound. Later assignments annihilate
   each earlier regressor. After fixing the deterministic policy one may
   finish the matrix and disturbance string offline, extend by zero, and
   replay with that one pair. No interchange of controller and plant
   quantifiers is needed.

## Passive upper bound

1. The true row belongs to every retained set. Extreme values exist by
   compactness. Half the maximizing row minus half the minimizing row
   evaluates to the nonnegative radius, at least the absolute successor
   coordinate minus 1. Its one-norm is at most nΔ. On every retained
   regressor the absolute value of the evaluation is at most 1.
2. With R_t = max(1, ||x_t||∞), M = 1+nΔ, the recurrence gives
   R_(t+1) ≤ M R_t. A witness R_T > 4(3M)^n requires T > n. At the
   indicated indices s_i, R_(s_i+1) > 4·3^n M^i, so the truncation at
   1 cannot change these values.
3. The matrix of inner products factors through dimension n. The row
   normalization and two diagonal scalings are invertible. Each diagonal
   entry exceeds 1 - 1/(4·3^n) ≥ 11/12. For j>i the modulus is bounded by
   (M-1)/M times 3^(i-j), with sum < 1/2. For j<i the lag is at most n,
   so the modulus is at most 3^(i-j) M^(n-j)/R_T. Its sum is less than
   (1/4) sum_(k=1)^n 3^(k-n) < 3/8. These estimates need only the last n
   completed transitions, which exclude the transition about to be made.
4. Since 1/2 + 3/8 < 11/12, a nonzero kernel vector would contradict the
   row estimate at its largest absolute coordinate. This contradicts
   the factorization. The argument is uniform in T and needs no limiting
   assumption on the policy or the noise.

All three checks pass. They settle the two fixed-dimension growth orders
together with the lower bound. They do not identify the optimal leading
coefficient. The original file is retained unchanged.
