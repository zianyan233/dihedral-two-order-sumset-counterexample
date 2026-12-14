module

public import DihInterface
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic.NormNum

/-! Derive the two Følner limits and identify the upper density using real arithmetic. -/

@[expose] public section

namespace Kmrr87

open Filter
open scoped Topology Pointwise

theorem denom_eq (N : ℕ) : ((window N).card : ℝ) = 4 * (N : ℝ) + 2 := by
  exact_mod_cast card_window N

theorem denom_pos (N : ℕ) : 0 < ((window N).card : ℝ) := by
  have h : 0 < (window N).card := Finset.card_pos.mpr (window_ne N)
  exact_mod_cast h

theorem denom_tends_top : Tendsto (fun N : ℕ => ((window N).card : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  obtain ⟨K, hK⟩ := exists_nat_ge a
  refine eventually_atTop.2 ⟨K, ?_⟩
  intro N hN
  refine hK.trans ?_
  have h : K ≤ (window N).card := by rw [card_window]; omega
  exact_mod_cast h

theorem eventually_in_range (g : D) :
    ∀ᶠ N : ℕ in atTop, |idx g| ≤ (N : ℤ) := by
  refine eventually_atTop.2 ⟨(|idx g|).toNat, ?_⟩
  intro N hN
  omega

theorem bounded_loss_ratio (S : ℕ → Finset D) (C : ℝ)
    (hsub : ∀ N, S N ⊆ window N)
    (hbound : ∀ᶠ N in atTop, ((window N).card : ℝ) - ((S N).card : ℝ) ≤ C) :
    Tendsto (fun N => ((S N).card : ℝ) / ((window N).card : ℝ)) atTop (𝓝 1) := by
  have hnonneg : ∀ᶠ N in atTop, (0 : ℝ) ≤ ((window N).card : ℝ) - ((S N).card : ℝ) :=
    Eventually.of_forall fun N => sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card (hsub N))
  have hz := tendsto_bdd_div_atTop_nhds_zero hnonneg hbound denom_tends_top
  have heq : (fun N => ((S N).card : ℝ) / ((window N).card : ℝ)) =
      (fun N => 1 - (((window N).card : ℝ) - ((S N).card : ℝ)) / ((window N).card : ℝ)) := by
    funext N
    calc
      _ = (((window N).card : ℝ) -
          (((window N).card : ℝ) - ((S N).card : ℝ))) / ((window N).card : ℝ) := by
        rw [sub_sub_cancel]
      _ = ((window N).card : ℝ) / ((window N).card : ℝ) -
          (((window N).card : ℝ) - ((S N).card : ℝ)) / ((window N).card : ℝ) :=
        sub_div _ _ _
      _ = _ := by rw [div_self (ne_of_gt (denom_pos N))]
  rw [heq]
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_zero] using h1.sub hz

theorem window_twoSidedFolner : TwoSidedFolner window := by
  refine ⟨window_ne, ?_, ?_⟩
  · intro g
    apply bounded_loss_ratio (fun N => rightShift g (window N) ∩ window N)
      (4 * ((|idx g| : ℤ) : ℝ))
    · intro N
      exact Finset.inter_subset_right
    · exact (eventually_in_range g).mono (fun N hN => by
        exact_mod_cast (window_defect_bound g N hN).2)
  · intro g
    apply bounded_loss_ratio (fun N => window N ∩ leftShift g (window N))
      (4 * ((|idx g| : ℤ) : ℝ))
    · intro N
      exact Finset.inter_subset_left
    · exact (eventually_in_range g).mono (fun N hN => by
        exact_mod_cast (window_defect_bound g N hN).1)

theorem density_A (N : ℕ) : density A (window N) = (N : ℝ) / ((window N).card : ℝ) := by
  classical
  have hf (dec : DecidablePred (fun x : D => x ∈ A)) :
      @Finset.filter D (fun x => x ∈ A) dec (window N) =
        (window N).filter positiveReflection := by
    ext x
    simp only [Finset.mem_filter]
    all_goals rfl
  rw [density, hf, card_window_filter]

theorem density_limit : Tendsto (fun N => density A (window N)) atTop (𝓝 ((1 : ℝ) / 4)) := by
  have heq : (fun N => density A (window N)) =
      (fun N => (1 : ℝ) / 4 - ((1 : ℝ) / 2) / ((window N).card : ℝ)) := by
    funext N
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    have hquarter : ((window N).card : ℝ) / 4 = (N : ℝ) + 1 / 2 := by
      rw [denom_eq, add_div, mul_comm (4 : ℝ) (N : ℝ), mul_div_assoc, div_self h4, mul_one]
      all_goals norm_num
    calc
      density A (window N) = (N : ℝ) / ((window N).card : ℝ) := density_A N
      _ = (((window N).card : ℝ) / 4 - 1 / 2) / ((window N).card : ℝ) := by
        rw [hquarter, add_sub_cancel_right]
      _ = (((window N).card : ℝ) / 4) / ((window N).card : ℝ) -
          ((1 : ℝ) / 2) / ((window N).card : ℝ) := sub_div _ _ _
      _ = _ := by
        rw [div_right_comm ((window N).card : ℝ) 4 ((window N).card : ℝ),
          div_self (ne_of_gt (denom_pos N))]
  rw [heq]
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ) / 4) atTop (𝓝 ((1 : ℝ) / 4)) :=
    tendsto_const_nhds
  simpa only [sub_zero] using h1.sub (denom_tends_top.const_div_atTop ((1 : ℝ) / 2))

theorem positive_upper_density :
    0 < Filter.limsup (fun N => density A (window N)) atTop := by
  rw [density_limit.limsup_eq]
  norm_num

theorem both_iff_two_products (B C : Set D) : Both B C ↔ B * C ∪ C * B ⊆ A := by
  constructor
  · intro h z hz
    rcases hz with hz | hz
    · rcases Set.mem_mul.mp hz with ⟨b, hb, c, hc, rfl⟩
      exact (h b hb c hc).1
    · rcases Set.mem_mul.mp hz with ⟨c, hc, b, hb, rfl⟩
      exact (h b hb c hc).2
  · intro h b hb c hc
    exact ⟨h (Or.inl (Set.mem_mul.mpr ⟨b, hb, c, hc, rfl⟩)),
      h (Or.inr (Set.mem_mul.mpr ⟨c, hc, b, hb, rfl⟩))⟩

theorem counterexample : OriginalQ87Counterexample := by
  refine ⟨countable_D, inferInstance, A, window, window_twoSidedFolner,
    positive_upper_density, ?_⟩
  rintro ⟨B, C, hB, hC, h⟩
  exact no_two_infinite B C hB hC ((both_iff_two_products B C).mpr h)

end Kmrr87
