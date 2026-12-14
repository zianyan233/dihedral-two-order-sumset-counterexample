module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Embedding.Basic

/-! A concrete Z-by-C2 semidirect product, without the dihedral-group import. -/

@[expose] public section

namespace Kmrr87

/-- Tagged integer coordinate, equivalent to ℤ × Bool. The tags are the signs +1 and -1. -/
inductive D where
  | r (m : ℤ)
  | sr (m : ℤ)
  deriving DecidableEq

open D

def phase : D → Bool
  | r _ => false
  | sr _ => true

def idx : D → ℤ
  | r n => n
  | sr n => n

def coords : (ℤ × Bool) ≃ D where
  toFun z := if z.2 then sr z.1 else r z.1
  invFun x := (idx x, phase x)
  left_inv := by rintro ⟨z, b⟩; cases b <;> rfl
  right_inv := by rintro (z | z) <;> rfl

def semidirectMul : D → D → D
  | r m, r n => r (m + n)
  | r m, sr n => sr (m + n)
  | sr m, r n => sr (m - n)
  | sr m, sr n => r (m - n)

def semidirectInv : D → D
  | r m => r (-m)
  | sr m => sr m

theorem semidirectMul_assoc (a b c : D) :
    semidirectMul (semidirectMul a b) c = semidirectMul a (semidirectMul b c) := by
  cases a <;> cases b <;> cases c
  all_goals simp [semidirectMul]
  all_goals omega

instance : Group D where
  mul := semidirectMul
  one := r 0
  inv := semidirectInv
  mul_assoc := semidirectMul_assoc
  one_mul := by
    rintro (a | a) <;> change semidirectMul (r 0) _ = _ <;> simp [semidirectMul]
  mul_one := by
    rintro (a | a) <;> change semidirectMul _ (r 0) = _ <;> simp [semidirectMul]
  inv_mul_cancel := by
    rintro (a | a) <;> change semidirectMul (semidirectInv _) _ = r 0
    all_goals simp [semidirectMul, semidirectInv]
    all_goals omega

@[simp] theorem r_mul_r (m n : ℤ) : r m * r n = r (m + n) := rfl
@[simp] theorem r_mul_sr (m n : ℤ) : r m * sr n = sr (m + n) := rfl
@[simp] theorem sr_mul_r (m n : ℤ) : sr m * r n = sr (m - n) := rfl
@[simp] theorem sr_mul_sr (m n : ℤ) : sr m * sr n = r (m - n) := rfl
@[simp] theorem inv_r (m : ℤ) : (r m)⁻¹ = r (-m) := rfl
@[simp] theorem inv_sr (m : ℤ) : (sr m)⁻¹ = sr m := rfl

/-- Check the displayed affine-coordinate product, not just associativity in isolation. -/
theorem affine_formula (x y : D) :
    idx (x * y) = idx x + (if phase x then -idx y else idx y) ∧
    phase (x * y) = (phase x != phase y) := by
  cases x with
  | r m => cases y <;> exact ⟨rfl, rfl⟩
  | sr m =>
    cases y with
    | r n => exact ⟨Int.sub_eq_add_neg, rfl⟩
    | sr n => exact ⟨Int.sub_eq_add_neg, rfl⟩

@[simp] theorem leftUndo (g x : D) : g⁻¹ * (g * x) = x := by
  cases g <;> cases x <;>
    simp <;> omega

@[simp] theorem leftRedo (g x : D) : g * (g⁻¹ * x) = x := by
  cases g <;> cases x <;>
    simp <;> omega

@[simp] theorem rightUndo (g x : D) : (x * g) * g⁻¹ = x := by
  cases g <;> cases x
  all_goals simp
  all_goals omega

@[simp] theorem rightRedo (g x : D) : (x * g⁻¹) * g = x := by
  cases g <;> cases x
  all_goals simp
  all_goals omega

def rEmb : ℤ ↪ D where
  toFun := r
  inj' := by
    intro a b h
    exact D.r.inj h

def srEmb : ℤ ↪ D where
  toFun := sr
  inj' := by
    intro a b h
    exact D.sr.inj h

def leftEmb (g : D) : D ↪ D where
  toFun x := g * x
  inj' := by
    intro x y h
    have he := congrArg (g⁻¹ * ·) h
    change g⁻¹ * (g * x) = g⁻¹ * (g * y) at he
    simpa only [leftUndo] using he

def rightEmb (g : D) : D ↪ D where
  toFun x := x * g
  inj' := by
    intro x y h
    have he := congrArg (· * g⁻¹) h
    change (x * g) * g⁻¹ = (y * g) * g⁻¹ at he
    simpa only [rightUndo] using he

end Kmrr87
