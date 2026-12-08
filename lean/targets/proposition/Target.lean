import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators Matrix

/-- Bath-resolved local detailed balance for rates directed from `i` to `j`. -/
def PtaszynskiThermal.DetailedBalance {N L : ℕ} (E : Fin N → ℝ) (β : Fin L → ℝ)
    (q : Fin L → Fin N → Fin N → ℝ) : Prop :=
  ∀ a i j, i ≠ j →
    (0 < q a i j ↔ 0 < q a j i) ∧
      (0 < q a i j → q a i j / q a j i = Real.exp (β a * (E i - E j)))

/-- Heat delivered to bath `c` at a jump `j → i` is `E j - E i`. -/
noncomputable def PtaszynskiThermal.tilt {N L : ℕ} (E : Fin N → ℝ)
    (q : Fin L → Fin N → Fin N → ℝ) (c : Fin L) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    if i ≠ j then
      ∑ a, q a j i * (if a = c then Real.exp (-t * (E i - E j)) else 1)
    else -∑ k, if k = i then 0 else ∑ a, q a i k

/-- The dominant real characteristic root and the regularity used for its cumulants. -/
def PtaszynskiThermal.IsSCGF {N L : ℕ} (E : Fin N → ℝ)
    (q : Fin L → Fin N → Fin N → ℝ) (c : Fin L) (χ : ℝ → ℝ) : Prop :=
  χ 0 = 0 ∧ ContDiffAt ℝ 4 χ 0 ∧
    ∀ t, Matrix.det (χ t • (1 : Matrix (Fin N) (Fin N) ℝ) -
      PtaszynskiThermal.tilt E q c t) = 0 ∧
      ∀ z : ℝ, Matrix.det (z • (1 : Matrix (Fin N) (Fin N) ℝ) -
        PtaszynskiThermal.tilt E q c t) = 0 → z ≤ χ t

/-- Ptaszyński, arXiv:2204.08421v4, §III A item 3, Eq. (19). -/
def wishpool_target_prop : Prop :=
  ∀ (N L : ℕ) (E : Fin N → ℝ) (β : Fin L → ℝ)
    (q : Fin L → Fin N → Fin N → ℝ) (c : Fin L),
    0 < N →
    (∀ a, 0 < β a) →
    (∀ a i j, i ≠ j → 0 ≤ q a i j) →
    PtaszynskiThermal.DetailedBalance E β q →
    ∀ χ : ℝ → ℝ, PtaszynskiThermal.IsSCGF E q c χ →
      0 < iteratedDeriv 2 χ 0 → 0 ≤ iteratedDeriv 4 χ 0 / iteratedDeriv 2 χ 0
