module

public import DihGroup
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Countable.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Abs

/-! Discrete obstruction and explicit two-sided Følner boundary. -/

@[expose] public section

namespace Kmrr87

open D

theorem countable_D : Countable D := Countable.of_equiv (ℤ × Bool) coords

instance : Infinite D := Infinite.of_injective rEmb rEmb.injective

def positiveReflection : D → Prop
  | .r _ => False
  | .sr n => (0 : ℤ) < n

instance instDecidablePositiveReflection (x : D) : Decidable (positiveReflection x) := by
  cases x <;> unfold positiveReflection <;> infer_instance

def A : Set D := {x | positiveReflection x}

def neighbors (x : D) : Set D :=
  {y | x * y ∈ A ∧ y * x ∈ A}

theorem mem_neighbors_refl_iff (n : ℤ) (x : D) :
    x ∈ neighbors (sr n) ↔
    x ∈ (Finset.Icc (1 - n) (n - 1)).map rEmb := by
  cases x with
  | r m =>
    change (positiveReflection (sr n * r m) ∧ positiveReflection (r m * sr n)) ↔ _
    rw [sr_mul_r, r_mul_sr]
    change (0 < n - m ∧ 0 < m + n) ↔ rEmb m ∈ (Finset.Icc (1 - n) (n - 1)).map rEmb
    rw [Finset.mem_map', Finset.mem_Icc]
    omega
  | sr m =>
    constructor
    · intro hy
      change positiveReflection ((sr n : D) * sr m) ∧ _ at hy
      rw [sr_mul_sr] at hy
      exact False.elim hy.1
    · intro hy
      obtain ⟨k, _, he⟩ := Finset.mem_map.mp hy
      change (r k : D) = sr m at he
      cases he

theorem finite_neighbors_refl (n : ℤ) : (neighbors (sr n)).Finite := by
  have hf : (((Finset.Icc (1 - n) (n - 1)).map rEmb : Finset D) : Set D).Finite :=
    Finset.finite_toSet _
  apply hf.subset
  intro x hx
  exact (mem_neighbors_refl_iff n x).mp hx

def Both (B C : Set D) : Prop :=
  ∀ b ∈ B, ∀ c ∈ C, b * c ∈ A ∧ c * b ∈ A

theorem no_two_infinite (B C : Set D) (hb : B.Infinite) (hc : C.Infinite) :
    ¬ Both B C := by
  intro h
  obtain ⟨b, hb₀⟩ := hb.nonempty
  cases b with
  | sr n =>
    apply hc
    refine (finite_neighbors_refl n).subset ?_
    intro c hc₀
    exact h (sr n) hb₀ c hc₀
  | r m =>
    obtain ⟨c, hc₀⟩ := hc.nonempty
    cases c with
    | r n =>
      have hf : positiveReflection ((r m : D) * r n) := (h (r m) hb₀ (r n) hc₀).1
      rw [r_mul_r] at hf
      exact hf
    | sr n =>
      apply hb
      refine (finite_neighbors_refl n).subset ?_
      intro b hb₁
      have hbc := h b hb₁ (sr n) hc₀
      exact ⟨hbc.2, hbc.1⟩

def box (l u : ℤ) : Finset D :=
  ((Finset.Icc l u).product (Finset.univ : Finset Bool)).map coords.toEmbedding

@[simp] theorem mem_box {l u : ℤ} {x : D} :
    x ∈ box l u ↔ l ≤ idx x ∧ idx x ≤ u := by
  rw [box, Finset.mem_map_equiv, Finset.product_eq_sprod, Finset.mem_product]
  change ((idx x ∈ Finset.Icc l u) ∧ phase x ∈ (Finset.univ : Finset Bool)) ↔ _
  simp

theorem card_box_z (l u : ℤ) (h : l ≤ u + 1) :
    ((box l u).card : ℤ) = (u + 1 - l) * 2 := by
  have hb : (Finset.univ : Finset Bool).card = 2 := by decide
  rw [box, Finset.card_map, Finset.product_eq_sprod, Finset.card_product, hb, Nat.cast_mul, Int.card_Icc_of_le l u h]
  all_goals rfl

def window (N : ℕ) : Finset D := box (-(N : ℤ)) (N : ℤ)

theorem window_ne (N : ℕ) : (window N).Nonempty := by
  refine ⟨r 0, mem_box.mpr ?_⟩
  change -(N : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ N
  omega

theorem card_window_z (N : ℕ) : ((window N).card : ℤ) = 4 * (N : ℤ) + 2 := by
  have h : -(N : ℤ) ≤ (N : ℤ) + 1 := by omega
  rw [window, card_box_z (-(N : ℤ)) (N : ℤ) h]
  omega

theorem card_window (N : ℕ) : (window N).card = 4 * N + 2 := by
  have h := card_window_z N
  omega

theorem window_filter_eq (N : ℕ) :
    (window N).filter positiveReflection = (Finset.Icc (1 : ℤ) (N : ℤ)).map srEmb := by
  ext x
  rw [Finset.mem_filter]
  cases x with
  | r m =>
    constructor
    · exact fun h => False.elim h.2
    · intro h
      obtain ⟨z, _, he⟩ := Finset.mem_map.mp h
      change (sr z : D) = r m at he
      cases he
  | sr m =>
    change ((sr m : D) ∈ box (-(N : ℤ)) (N : ℤ) ∧ 0 < m) ↔
      srEmb m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).map srEmb
    rw [mem_box, Finset.mem_map', Finset.mem_Icc]
    change ((-(N : ℤ) ≤ m ∧ m ≤ N) ∧
      0 < m) ↔ 1 ≤ m ∧ m ≤ N
    omega

theorem card_window_filter (N : ℕ) : ((window N).filter positiveReflection).card = N := by
  rw [window_filter_eq, Finset.card_map, Int.card_Icc]
  omega

def leftShift (g : D) (F : Finset D) : Finset D := F.map (leftEmb g)

def rightShift (g : D) (F : Finset D) : Finset D := F.map (rightEmb g)

theorem mem_leftShift (g x : D) (F : Finset D) :
    x ∈ leftShift g F ↔ g⁻¹ * x ∈ F := by
  rw [leftShift, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    change g * y = x at h
    rw [← h]
    simpa only [leftUndo] using hy
  · intro h
    refine ⟨g⁻¹ * x, h, ?_⟩
    change g * (g⁻¹ * x) = x
    exact leftRedo g x

theorem mem_rightShift (g x : D) (F : Finset D) :
    x ∈ rightShift g F ↔ x * g⁻¹ ∈ F := by
  rw [rightShift, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    change y * g = x at h
    rw [← h]
    simpa only [rightUndo] using hy
  · intro h
    refine ⟨x * g⁻¹, h, ?_⟩
    change (x * g⁻¹) * g = x
    exact rightRedo g x

theorem abs_idx_inv (g : D) : |idx g⁻¹| = |idx g| := by
  cases g with
  | r m =>
    rw [inv_r]
    change |-m| = |m|
    exact abs_neg _
  | sr m => rw [inv_sr]

theorem idx_mul_bounds (g x : D) {u : ℤ}
    (hx : -u ≤ idx x ∧ idx x ≤ u) :
    (-(u + |idx g|) ≤ idx (g * x) ∧ idx (g * x) ≤ u + |idx g|) ∧
    (-(u + |idx g|) ≤ idx (x * g) ∧ idx (x * g) ≤ u + |idx g|) := by
  have hg : -|idx g| ≤ idx g ∧ idx g ≤ |idx g| := abs_le.mp (le_refl _)
  cases g <;> cases x <;>
    simp [idx] at hx hg ⊢ <;> omega

theorem core_subsets (g : D) (N : ℕ) :
    let u : ℤ := (N : ℤ) - |idx g|
    box (-u) u ⊆ window N ∩ leftShift g (window N) ∧
    box (-u) u ⊆ rightShift g (window N) ∩ window N := by
  dsimp only
  constructor
  · intro x hx
    have hx₀ := mem_box.mp hx
    apply Finset.mem_inter.mpr
    constructor
    · change x ∈ box (-(N : ℤ)) (N : ℤ)
      apply mem_box.mpr
      have h0 : 0 ≤ |idx g| := abs_nonneg _
      omega
    · apply (mem_leftShift g x (window N)).mpr
      have h := (idx_mul_bounds g⁻¹ x hx₀).1
      rw [abs_idx_inv] at h
      change g⁻¹ * x ∈ box (-(N : ℤ)) (N : ℤ)
      apply mem_box.mpr
      omega
  · intro x hx
    have hx₀ := mem_box.mp hx
    apply Finset.mem_inter.mpr
    constructor
    · apply (mem_rightShift g x (window N)).mpr
      have h := (idx_mul_bounds g⁻¹ x hx₀).2
      rw [abs_idx_inv] at h
      change x * g⁻¹ ∈ box (-(N : ℤ)) (N : ℤ)
      apply mem_box.mpr
      omega
    · change x ∈ box (-(N : ℤ)) (N : ℤ)
      apply mem_box.mpr
      have h0 : 0 ≤ |idx g| := abs_nonneg _
      omega

theorem window_defect_bound (g : D) (N : ℕ) (hN : |idx g| ≤ (N : ℤ)) :
    (((window N).card : ℤ) - ((window N ∩ leftShift g (window N)).card : ℤ)
      ≤ 4 * |idx g|) ∧
    (((window N).card : ℤ) - ((rightShift g (window N) ∩ window N).card : ℤ)
      ≤ 4 * |idx g|) := by
  let u : ℤ := (N : ℤ) - |idx g|
  have hu : 0 ≤ u := sub_nonneg.mpr hN
  have hsub : box (-u) u ⊆ window N ∩ leftShift g (window N) ∧
      box (-u) u ⊆ rightShift g (window N) ∩ window N := core_subsets g N
  have hL : ((box (-u) u).card : ℤ) ≤ ((window N ∩ leftShift g (window N)).card : ℤ) := by
    have h := Finset.card_le_card hsub.1
    omega
  have hR : ((box (-u) u).card : ℤ) ≤ ((rightShift g (window N) ∩ window N).card : ℤ) := by
    have h := Finset.card_le_card hsub.2
    omega
  have hbox : -u ≤ u + 1 := by omega
  rw [card_box_z (-u) u hbox] at hL hR
  rw [card_window_z]
  dsimp only [u] at hL hR
  omega

end Kmrr87
