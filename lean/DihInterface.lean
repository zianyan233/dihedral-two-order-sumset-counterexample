module

public import DihFinite
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! Import/signature gate only. No proof assumption is made in this module. -/

@[expose] public section

namespace Kmrr87

open Filter
open scoped Topology Pointwise

def TwoSidedFolner (F : ℕ → Finset D) : Prop :=
  (∀ N, (F N).Nonempty) ∧
  (∀ g, Tendsto
    (fun N => ((rightShift g (F N) ∩ F N).card : ℝ) / ((F N).card : ℝ))
    atTop (𝓝 1)) ∧
  (∀ g, Tendsto
    (fun N => ((F N ∩ leftShift g (F N)).card : ℝ) / ((F N).card : ℝ))
    atTop (𝓝 1))

noncomputable def density (S : Set D) (F : Finset D) : ℝ := by
  classical
  exact ((F.filter (fun x => x ∈ S)).card : ℝ) / (F.card : ℝ)

/-- Literal negation of the conclusion of Question 8.7 for some countably infinite
group with the paper's two-sided Følner condition and positive upper density. -/
def OriginalQ87Counterexample : Prop :=
    Countable D ∧ Infinite D ∧
    ∃ S : Set D, ∃ F : ℕ → Finset D, TwoSidedFolner F ∧
      0 < Filter.limsup (fun N => density S (F N)) atTop ∧
      ¬ ∃ B C : Set D, B.Infinite ∧ C.Infinite ∧ B * C ∪ C * B ⊆ S

end Kmrr87
