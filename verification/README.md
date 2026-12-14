# Verification record

- Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Four proof/interface modules and a fresh importing Audit module compiled with warnings treated as errors.
- All 14 named declarations in [axioms.txt](axioms.txt) use only standard Lean axioms. The theorem `Kmrr87.counterexample` states a countable infinite group, positive limsup density along a common two-sided Følner sequence, and negation of existence of two infinite factors whose products in both orders lie in the set.
- The group instance is the elementary integer/sign model of the infinite dihedral group. The positive-reflection witness uses the same boxes for both Følner limits. The formal proof bounds missed points and takes the limits; the paper computes symmetric differences exactly. These statements give the same two-sided Følner condition.
- [check.py](check.py) independently replays 4,692 translates, 8,385 two-order cases, and 2,080 one-order cases with exact integer and rational arithmetic. Bounded regression is not the proof of the infinite theorem.
