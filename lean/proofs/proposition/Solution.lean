-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.StatisticalMechanics.PtaszynskiThermalHeatKurtosisRefutation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Filter Set D5.S3.StatisticalMechanics
open D5.S3.StatisticalMechanics.PtaszynskiThermalHeatKurtosisRefutation
open scoped Topology BigOperators Matrix

/- The witness and the private determinant and derivative certificates below are
adapted from D5/S3/StatisticalMechanics/PtaszynskiThermalHeatKurtosisRefutation.lean
at the revision above, under Apache-2.0. The standalone greatest-real-root
construction and the proof of the sign-only target are added here. -/

private def E8 : Fin 6 → ℝ := ![0,1,0,1,0,1]
private noncomputable def beta8 : Fin 2 → ℝ := ![Real.log 2, Real.log 8]
private def q8 : Fin 2 → Fin 6 → Fin 6 → ℝ := ![
  !![0,1,0,0,0,0; 2,0,0,0,0,0; 0,0,0,6,0,0;
     0,0,12,0,0,0; 0,0,0,0,0,6; 0,0,0,0,12,0],
  !![0,0,0,0,0,1; 0,0,8,0,0,0; 0,1,0,0,0,0;
     0,0,0,0,8,0; 0,0,0,1,0,0; 8,0,0,0,0,0]]

private def M8 (z u v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![z+2,-2,0,0,0,-8*u;
     -1,z+10,-v,0,0,0;
     0,-8*u,z+7,-12,0,0;
     0,0,-6,z+20,-v,0;
     0,0,0,-8*u,z+7,-12;
     -v,0,0,0,-6,z+20]

private def poly8 (z : ℝ) : ℝ := 63504*z + 50202*z^2 + 13968*z^3 + 1507*z^4 + 66*z^5 + z^6

private theorem det_M8 (z u v : ℝ) (h : u*v=1) :
    (M8 z u v).det = poly8 z - 18432*(u^3-1) - 288*(v^3-1) := by
  norm_num [M8, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.succAbove]
  dsimp [poly8]
  linear_combination (-512*u^2*v^2 + 192*u*v*z^2 + 4224*u*v*z + 15488*u*v - 24*z^4 - 1056*z^3 - 14056*z^2 - 58080*z - 64512) * h

private theorem beta8_pos : ∀ a, 0 < beta8 a := by
  intro a
  fin_cases a <;> norm_num [beta8, Real.log_pos]

private theorem q8_nonneg : ∀ a i j, i ≠ j → 0 ≤ q8 a i j := by
  intro a i j hij
  fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [q8]

private theorem q8_thermal : ThermalDetailedBalance E8 beta8 q8 := by
  have he2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have he8 : Real.exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
  intro a i j hij
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [q8, E8, beta8, Real.exp_neg, he2, he8] at *

private theorem matrix8_eq (z t : ℝ) :
    z • (1 : Matrix (Fin 6) (Fin 6) ℝ) - tiltedRateMatrix E8 q8 1 t =
      M8 z (Real.exp t) (Real.exp (-t)) := by
  have hdiag (i : Fin 6) :
      (-∑ j', if j' = i then 0 else totalRate q8 i j') =
        MarkovMpembaTripletRefutation.generator (fun i j => totalRate q8 j i) i i := by
    simp [MarkovMpembaTripletRefutation.generator]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [tiltedRateMatrix, ne_eq, not_true_eq_false, ↓reduceIte,
      Matrix.sub_apply, Matrix.smul_apply]
    rw [hdiag]
    fin_cases i <;> norm_num [M8, MarkovMpembaTripletRefutation.generator,
      totalRate, q8, Fin.sum_univ_succ, Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;>
      norm_num [M8, tiltedRateMatrix, q8, E8, totalRate,
        Fin.sum_univ_succ, Matrix.one_apply] at *

private theorem det8 (z t : ℝ) :
    Matrix.det (z • (1 : Matrix (Fin 6) (Fin 6) ℝ) - tiltedRateMatrix E8 q8 1 t) =
      poly8 z - 18432*(Real.exp (3*t)-1) - 288*(Real.exp (-3*t)-1) := by
  rw [matrix8_eq, det_M8 z (Real.exp t) (Real.exp (-t)) (by
    rw [← Real.exp_add]; simp)]
  have hp : Real.exp t ^ 3 = Real.exp (3*t) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hn : Real.exp (-t) ^ 3 = Real.exp (-3*t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hp, hn]
private def jetPow (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * jetPow a k i * a (n-i)

private theorem jetPow_eq (f : ℝ → ℝ) (k n : ℕ) (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun t => f t ^ k) 0 = jetPow (fun j => iteratedDeriv j f 0) k n := by
  induction k generalizing n with
  | zero => simp [jetPow, iteratedDeriv_const]
  | succ k ih =>
    simp only [pow_succ]
    rw [iteratedDeriv_fun_mul (hf.pow k) hf]
    unfold jetPow
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih i (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]

private def polyJet (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  63504*a n + 50202*jetPow a 2 n + 13968*jetPow a 3 n +
    1507*jetPow a 4 n + 66*jetPow a 5 n + jetPow a 6 n

private theorem polynomial_jet (f : ℝ → ℝ) (n : ℕ) (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun t => poly8 (f t)) 0 =
      polyJet (fun j => iteratedDeriv j f 0) n := by
  dsimp [poly8, polyJet]
  repeat rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field]
  rw [jetPow_eq f 2 n hf, jetPow_eq f 3 n hf, jetPow_eq f 4 n hf,
    jetPow_eq f 5 n hf, jetPow_eq f 6 n hf]

private theorem polyJet_certificate (a : ℕ → ℝ) (h0 : a 0 = 0)
    (heq : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      polyJet a n = 18432*(3:ℝ)^n + 288*(-3:ℝ)^n) :
    a 2 = (3581:ℝ)/2401 ∧ a 4 = -(113056891:ℝ)/1129900996 := by
  have h1 := heq 1 (by decide) (by decide)
  have h2 := heq 2 (by decide) (by decide)
  have h3 := heq 3 (by decide) (by decide)
  have h4 := heq 4 (by decide) (by decide)
  norm_num [polyJet, jetPow, Finset.sum_range_succ, Nat.choose, h0] at h1 h2 h3 h4
  have ha1 : a 1 = (6:ℝ)/7 := by linarith only [h1]
  rw [ha1] at h2 h3 h4
  norm_num at h2 h3 h4
  have ha2 : a 2 = (3581:ℝ)/2401 := by linarith only [h2]
  rw [ha2] at h3 h4
  norm_num at h3 h4
  have ha3 : a 3 = (1349819:ℝ)/1647086 := by linarith only [h3]
  rw [ha3] at h4
  norm_num at h4
  exact ⟨ha2, by linarith only [h4]⟩

private theorem implicit_cumulants (f : ℝ → ℝ) (hf : ContDiffAt ℝ 4 f 0)
    (hf0 : f 0 = 0)
    (heq : ∀ t : ℝ, poly8 (f t) =
      18432*(Real.exp (3*t)-1) + 288*(Real.exp (-3*t)-1)) :
    iteratedDeriv 2 f 0 = (3581:ℝ)/2401 ∧ iteratedDeriv 4 f 0 = -(113056891:ℝ)/1129900996 := by
  apply polyJet_certificate (fun n => iteratedDeriv n f 0) (by simpa using hf0)
  intro n hn hn4
  have hs : ContDiffAt ℝ n f 0 := hf.of_le (by exact_mod_cast hn4)
  have he := congrArg (fun g : ℝ → ℝ => iteratedDeriv n g 0) (funext heq)
  rw [polynomial_jet f n hs] at he
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)] at he
  simp only [iteratedDeriv_const_mul_field] at he
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop)] at he
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  simpa only [iteratedDeriv_exp_const_mul, iteratedDeriv_const, ite_eq_right hn0,
    mul_zero, Real.exp_zero, mul_one, sub_zero] using he


private noncomputable def thermalRhs (t : ℝ) : ℝ :=
  18432 * (Real.exp (3*t)-1) + 288 * (Real.exp (-3*t)-1)

private theorem poly8_mono : StrictMonoOn poly8 (Ici (-(1/3 : ℝ))) := by
  have hshift (x : ℝ) :
      poly8 x = (x+1/3)^6 + 64*(x+1/3)^5 + (4196/3)*(x+1/3)^4 +
        (324844/27)*(x+1/3)^3 + (1004789/27)*(x+1/3)^2 +
        (2792296/81)*(x+1/3) - 11728880/729 := by
    unfold poly8
    ring
  intro x hx y hy hxy
  rw [hshift, hshift]
  have hx' : 0 ≤ x + 1/3 := by
    have : -(1/3 : ℝ) ≤ x := hx
    linarith
  have hxy' : x + 1/3 ≤ y + 1/3 := by linarith
  have hpow (n : ℕ) : (x+1/3)^n ≤ (y+1/3)^n := by gcongr
  linarith [hpow 2, hpow 3, hpow 4, hpow 5, hpow 6]

private theorem rhs_lower (t : ℝ) : -(14112 : ℝ) ≤ thermalRhs t := by
  let a := Real.exp (3*t/2)
  let b := Real.exp (-3*t/2)
  have ha : a^2 = Real.exp (3*t) := by
    dsimp [a]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hb : b^2 = Real.exp (-3*t) := by
    dsimp [b]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hab : a*b = 1 := by
    dsimp [a, b]
    rw [← Real.exp_add, show 3*t/2 + -3*t/2 = 0 by ring, Real.exp_zero]
  unfold thermalRhs
  rw [← ha, ← hb]
  nlinarith only [sq_nonneg (8*a-b), hab]

private theorem root_exists (t : ℝ) :
    ∃ z ∈ Ici (-(1/3 : ℝ)), poly8 z = thermalRhs t := by
  let u := max (thermalRhs t) 0 + 1
  have hu : 0 ≤ u := by
    dsimp [u]
    linarith [le_max_right (thermalRhs t) 0]
  have hhi : thermalRhs t ≤ poly8 u := by
    have htu : thermalRhs t ≤ u := by
      dsimp [u]
      linarith [le_max_left (thermalRhs t) 0]
    have hrest : 0 ≤ 50202*u^2 + 13968*u^3 + 1507*u^4 + 66*u^5 + u^6 := by positivity
    unfold poly8
    linarith
  have hlo : poly8 (-(1/3 : ℝ)) ≤ thermalRhs t := by
    have h := rhs_lower t
    norm_num [poly8]
    linarith
  have hinterval : -(1/3 : ℝ) ≤ u := by linarith
  have hcont : Continuous poly8 := by unfold poly8; fun_prop
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hinterval hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨z, hz.1, heq⟩

private theorem thermal_branch :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ ContDiffAt ℝ 4 f 0 ∧
      (∀ t, poly8 (f t) = thermalRhs t) ∧
      ∀ t z, poly8 z = thermalRhs t → z ≤ f t := by
  choose f hfm hfe using root_exists
  have hp0 : poly8 0 = 0 := by norm_num [poly8]
  have hr0 : thermalRhs 0 = 0 := by norm_num [thermalRhs]
  have h0m : (0 : ℝ) ∈ Ici (-(1/3 : ℝ)) := by norm_num
  have hf0 : f 0 = 0 :=
    poly8_mono.injOn (hfm 0) h0m (by rw [hfe, hr0, hp0])
  refine ⟨f, hf0, ?_, hfe, ?_⟩
  · let e : ℝ ≃L[ℝ] ℝ :=
      (Units.mk0 (63504 : ℝ) (by norm_num)) • ContinuousLinearEquiv.refl ℝ ℝ
    have hd : HasDerivAt poly8 63504 0 := by
      unfold poly8
      have hid : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id 0
      have hpoly := (((((hid.const_mul 63504).add
          ((hid.pow 2).const_mul 50202)).add
          ((hid.pow 3).const_mul 13968)).add
          ((hid.pow 4).const_mul 1507)).add
          (((hid.pow 5).const_mul 66).add (hid.pow 6)))
      convert hpoly using 1 <;> norm_num
      ext x
      simp only [Pi.add_apply, Pi.pow_apply]
      ring
    have hD : HasFDerivAt poly8 (e : ℝ →L[ℝ] ℝ) 0 := by
      convert hd.hasFDerivAt using 1
      ext
      simp [e, mul_comm]
    have hCd : ContDiffAt ℝ 4 poly8 0 := by unfold poly8; fun_prop
    have hfour : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
    let g := hCd.localInverse hD hfour
    have hg : ContDiffAt ℝ 4 g 0 := by
      simpa only [hp0] using hCd.to_localInverse hD hfour
    have hgr : ∀ᶠ s in 𝓝 (0 : ℝ), poly8 (g s) = s := by
      rw [← hp0]
      exact (hCd.hasStrictFDerivAt' hD hfour).eventually_right_inverse
    have hg0 : g 0 = 0 := by
      simpa only [hp0] using hCd.localInverse_apply_image hD hfour
    have hr : ContDiffAt ℝ 4 thermalRhs 0 := by unfold thermalRhs; fun_prop
    have hrg : Tendsto thermalRhs (𝓝 0) (𝓝 (0 : ℝ)) := by
      simpa only [hr0] using hr.continuousAt.tendsto
    have hgc : Tendsto g (𝓝 0) (𝓝 (0 : ℝ)) := by
      simpa only [hg0] using hg.continuousAt.tendsto
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), g (thermalRhs s) ∈ Ici (-(1/3 : ℝ)) := by
      apply (hgc.comp hrg).eventually
      exact mem_of_superset (Ioi_mem_nhds (show -(1/3 : ℝ) < 0 by norm_num)) Ioi_subset_Ici_self
    have hfg : (fun s => g (thermalRhs s)) =ᶠ[𝓝 0] f := by
      filter_upwards [hrg.eventually hgr, hmem] with s hs hm
      exact poly8_mono.injOn hm (hfm s) (hs.trans (hfe s).symm)
    have hg' : ContDiffAt ℝ 4 g (thermalRhs 0) := hr0.symm ▸ hg
    exact (hg'.comp 0 hr).congr_of_eventuallyEq hfg.symm
  · intro t z he
    by_contra! h
    have hz : z ∈ Ici (-(1/3 : ℝ)) := le_trans (hfm t) h.le
    exact (ne_of_lt (poly8_mono (hfm t) hz h)) ((hfe t).trans he.symm)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨f, hf0, hdiff, hroot, hmax⟩ := thermal_branch
  have hbranch : IsSourceSCGF E8 q8 1 f := by
    refine ⟨hf0, hdiff, fun t => ⟨?_, ?_⟩⟩
    · rw [det8, hroot]
      unfold thermalRhs
      ring
    · intro z hz
      apply hmax t z
      rw [det8] at hz
      unfold thermalRhs
      linarith only [hz]
  have hratio := implicit_cumulants f hdiff hf0 hroot
  have hvar : 0 < iteratedDeriv 2 f 0 := by rw [hratio.1]; norm_num
  have hnonneg := h 6 2 E8 beta8 q8 1 (by decide) beta8_pos q8_nonneg q8_thermal f hbranch hvar
  rw [hratio.2, hratio.1] at hnonneg
  norm_num at hnonneg
