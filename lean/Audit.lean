module

import DihLimit

#print axioms Kmrr87.affine_formula
#print axioms Kmrr87.countable_D
#print axioms Kmrr87.mem_neighbors_refl_iff
#print axioms Kmrr87.finite_neighbors_refl
#print axioms Kmrr87.no_two_infinite
#print axioms Kmrr87.card_window
#print axioms Kmrr87.card_window_filter
#print axioms Kmrr87.idx_mul_bounds
#print axioms Kmrr87.window_defect_bound
#print axioms Kmrr87.window_twoSidedFolner
#print axioms Kmrr87.density_limit
#print axioms Kmrr87.positive_upper_density
#print axioms Kmrr87.both_iff_two_products
#print axioms Kmrr87.counterexample

open Filter
open scoped Pointwise Topology

example :
    Countable Kmrr87.D ∧ Infinite Kmrr87.D ∧
    ∃ S : Set Kmrr87.D, ∃ F : ℕ → Finset Kmrr87.D, Kmrr87.TwoSidedFolner F ∧
      0 < Filter.limsup (fun N => Kmrr87.density S (F N)) atTop ∧
      ¬ ∃ B C : Set Kmrr87.D, B.Infinite ∧ C.Infinite ∧ B * C ∪ C * B ⊆ S :=
  Kmrr87.counterexample
