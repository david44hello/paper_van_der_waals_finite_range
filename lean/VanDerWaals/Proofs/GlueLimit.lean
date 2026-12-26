-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GluePairs
public import VanDerWaals.Proofs.GlueAlgebra

/-!
# The mean energy of a pair of blocks for many copies
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW.Glue

variable {d : ℕ}

section OneCopy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma setIntegral_affine {A : Set Ω} {f : Ω → ℝ} (hf : BM f) (a c : ℝ) :
    ∫ x in A, (a * f x + c) ∂P = a * ∫ x in A, f x ∂P + c * P.real A := by
  rw [integral_add ((hf.integrable P).integrableOn.const_mul a) (integrable_const c).integrableOn, integral_const_mul]
  simp [mul_comm]

/-- The inequality of Cauchy and Schwarz for the mean of `|f|` on an event. -/
lemma setIntegral_abs_le {A : Set Ω} {f : Ω → ℝ} (hf : BM f) {v : ℝ} (hv : 0 ≤ v)
    (h : ∫ x in A, f x ^ 2 ∂P ≤ v ^ 2) : ∫ x in A, |f x| ∂P ≤ v := by
  set a := ∫ x in A, |f x| ∂P with ha
  have hab : BM fun x => |f x| := by
    obtain ⟨c, hc⟩ := hf.bdd
    exact ⟨hf.meas.abs, c, fun x => by rw [abs_abs]; exact hc x⟩
  have hsq : BM fun x => f x ^ 2 := by simpa only [sq] using hf.mul hf
  have h1 : 0 ≤ ∫ x in A, (|f x| - a) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have h2 : ∫ x in A, (|f x| - a) ^ 2 ∂P = ∫ x in A, f x ^ 2 ∂P + ((-2 * a) * a + a ^ 2 * P.real A) := by
    have h5 := setIntegral_affine (P := P) (A := A) hab (-2 * a) (a ^ 2)
    rw [← ha] at h5
    rw [← h5, ← integral_add (hsq.integrable P).integrableOn
      ((((BM.const (-2 * a)).mul hab).add (BM.const (a ^ 2))).integrable P).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← sq_abs (f x)]; ring
  have h3 : P.real A ≤ 1 := measureReal_le_one
  have h4 : a ^ 2 ≤ v ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg a)]
  exact abs_le_of_sq_le_sq' h4 hv |>.2

lemma setIntegral_abs_le_const {A : Set Ω} {f : Ω → ℝ} {w : ℝ} (h : ∀ x, |f x| ≤ w) :
    |∫ x in A, f x ∂P| ≤ w * P.real A := by
  have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := A) (f := f) (C := w) (measure_lt_top _ _) fun x _ => h x
  simpa using this

end OneCopy

variable {ω : Measure (Conf d)} {Z : Conf d → Site d → Fin 3} {φ J : Pt d → ℝ} {r γ l ρ v : ℝ}

lemma abs_nn_sub_le (hl : 2 ≤ l) (hr : 1 ≤ r) {M : ℝ} (hρ : |ρ| ≤ M) (X : Conf d) (b : Site d) :
    |nn l r X b - ρ| ≤ (d + 2) ^ d + M := by
  refine (abs_sub _ _).trans (add_le_add ?_ hρ)
  rw [abs_of_nonneg (nn_nonneg hl hr X b)]; exact nn_le hl hr X b

lemma BM_resid (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l) (k : Site d) :
    BM fun X : Conf d => resid φ J γ l r ρ X k := by
  unfold resid
  have h1 := fun b => ((BM.const ρ).mul (BM_nn (r := r) hl b)).sub (BM.const (Ω := Conf d) (ρ ^ 2 / 2))
  exact (BM_eb_pot hφ hJ hγ hl 0 k).add ((BM.const _).mul ((h1 0).add (h1 k)))

/-- The residual energy of two different blocks. -/
lemma resid_mean_le (hω : IsState ω) (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l) (hrl : r ≤ l)
    (hZ : Partition l Z) (i : Fin 3) {k : Site d} (hk : k ≠ 0) {c e M : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hρ : |ρ| ≤ M)
    (hcφ : ∀ X : Conf d, |eb φ l X X 0 k| ≤ c * l ^ (d - 1))
    (h : ∀ X Y : Conf d, |eb (kac J γ) l X Y 0 k - l ^ d * jj J (l * γ) k * nn l r X 0 * nn l r Y k| ≤ l ^ d * e)
    (hv0 : 0 ≤ v) (hv : ∫ X in cov Z i 0, (nn l r X 0 - ρ) ^ 2 ∂ω ≤ v ^ 2) :
    |∫ X in cov Z i 0 ∩ cov Z i k, resid φ J γ l r ρ X k ∂ω| ≤
      (if k ∈ near d 1 then c * l ^ (d - 1) else 0) + l ^ d * jj J (l * γ) k * ((d + 2) ^ d + M) * v + l ^ d * e := by
  haveI := hω.prob
  set j := l ^ d * jj J (l * γ) k with hj
  have hj0 : 0 ≤ j := mul_nonneg (by positivity) (jj_nonneg hJ _ _)
  set w : ℝ := (d + 2) ^ d + M with hw
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (abs_nn_sub_le hl hφ.one_le hρ (emptyConf d) 0)
  set c' : ℝ := if k ∈ near d 1 then c * l ^ (d - 1) else 0 with hc'
  have hc0 : 0 ≤ c' := by rw [hc']; split_ifs <;> positivity
  have h1 : ∀ X : Conf d, |eb φ l X X 0 k| ≤ c' := fun X => by
    rw [hc']; split_ifs with h2
    · exact hcφ X
    · have := eb_short_eq_zero hφ hl hrl X X (b := 0) h2
      rw [zero_add] at this
      rw [this, abs_zero]
  have hb : BM fun X : Conf d => nn l r X 0 - ρ := (BM_nn hl 0).sub (BM.const ρ)
  have hab : BM fun X : Conf d => |nn l r X 0 - ρ| :=
    ⟨hb.meas.abs, w, fun X => by rw [abs_abs]; exact abs_nn_sub_le hl hφ.one_le hρ X 0⟩
  have h2 : ∀ X : Conf d, |resid φ J γ l r ρ X k| ≤ j * w * |nn l r X 0 - ρ| + (c' + l ^ d * e) := by
    intro X
    have e1 : resid φ J γ l r ρ X k = eb φ l X X 0 k - (eb (kac J γ) l X X 0 k - j * nn l r X 0 * nn l r X k)
        - j * ((nn l r X 0 - ρ) * (nn l r X k - ρ)) := by
      rw [resid, eb_pot, ← hj]; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    have h3 := (abs_sub (eb φ l X X 0 k) (eb (kac J γ) l X X 0 k - j * nn l r X 0 * nn l r X k)).trans
      (add_le_add (h1 X) (h X X))
    have h4 : |j * ((nn l r X 0 - ρ) * (nn l r X k - ρ))| ≤ j * w * |nn l r X 0 - ρ| := by
      rw [abs_mul j, abs_mul (nn l r X 0 - ρ), abs_of_nonneg hj0]
      calc j * (|nn l r X 0 - ρ| * |nn l r X k - ρ|) ≤ j * (|nn l r X 0 - ρ| * w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_nn_sub_le hl hφ.one_le hρ X k) (abs_nonneg _)) hj0
        _ = _ := by ring
    linarith
  have hA := (measurableSet_cov hZ i 0).inter (measurableSet_cov hZ i k)
  calc |∫ X in cov Z i 0 ∩ cov Z i k, resid φ J γ l r ρ X k ∂ω|
      ≤ ∫ X in cov Z i 0 ∩ cov Z i k, |resid φ J γ l r ρ X k| ∂ω := abs_integral_le_integral_abs
    _ ≤ ∫ X in cov Z i 0 ∩ cov Z i k, (j * w * |nn l r X 0 - ρ| + (c' + l ^ d * e)) ∂ω :=
        integral_mono ((BM_resid hφ hJ hγ hl k).integrable ω).abs.integrableOn
          ((((BM.const _).mul hab).add (BM.const _)).integrable ω).integrableOn h2
    _ = j * w * ∫ X in cov Z i 0 ∩ cov Z i k, |nn l r X 0 - ρ| ∂ω + (c' + l ^ d * e) * ω.real (cov Z i 0 ∩ cov Z i k) :=
        setIntegral_affine hab _ _
    _ ≤ j * w * v + (c' + l ^ d * e) * 1 := by
        have h5 : ∫ X in cov Z i 0 ∩ cov Z i k, |nn l r X 0 - ρ| ∂ω ≤ ∫ X in cov Z i 0, |nn l r X 0 - ρ| ∂ω :=
          setIntegral_mono_set (hab.integrable ω).integrableOn (Eventually.of_forall fun X => abs_nonneg _)
            (Eventually.of_forall fun X hX => hX.1)
        have h6 := h5.trans (setIntegral_abs_le hb hv0 hv)
        have h7 : ω.real (cov Z i 0 ∩ cov Z i k) ≤ 1 := measureReal_le_one
        gcongr
    _ = _ := by ring

/-- An upper bound for the mean energy of the blocks `0` and `k` whose limit for `m → ∞` is known. -/
lemma pair_limit (hω : IsState ω) (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l)
    (hZ : Partition l Z) (i : Fin 3) (k : Site d) {e M : ℝ} (he : 0 ≤ e) (hρ : |ρ| ≤ M) (hθ : 0 < ω.real (cov Z i 0))
    (h : k ≠ 0 → ∀ X Y : Conf d,
      |eb (kac J γ) l X Y 0 k - l ^ d * jj J (l * γ) k * nn l r X 0 * nn l r Y k| ≤ l ^ d * e)
    (hv0 : 0 ≤ v) (hv : ∫ X in cov Z i 0, (nn l r X 0 - ρ) ^ 2 ∂ω ≤ v ^ 2) :
    ∃ (a : ℕ → ℝ) (L : ℝ), (∀ m, ∫ X, glueE φ J γ l Z i X 0 k ∂(Measure.pi fun _ : Fin m => ω) ≤ a m) ∧
      Tendsto a atTop (𝓝 L) ∧ ω.real (cov Z i 0) * L ≤
        -(2 * (l ^ d * jj J (l * γ) k) * ∫ X in cov Z i 0, (ρ * nn l r X 0 - ρ ^ 2 / 2) ∂ω)
        + ∫ X in cov Z i 0 ∩ cov Z i k, resid φ J γ l r ρ X k ∂ω
        + (ω.real (cov Z i 0 \ cov Z i k) * |∫ X in cov Z i 0 ∩ cov Z i k, resid φ J γ l r ρ X k ∂ω|
          + 2 * (l ^ d * jj J (l * γ) k) * ((d + 2) ^ d + M) * v * ω.real (cov Z i 0 \ cov Z i k)
          + 2 * (l ^ d * e) * ω.real (cov Z i 0 \ cov Z i k)) / ω.real (cov Z i 0) := by
  haveI := hω.prob
  set j := l ^ d * jj J (l * γ) k with hj
  have hj0 : 0 ≤ j := mul_nonneg (by positivity) (jj_nonneg hJ _ _)
  set w : ℝ := (d + 2) ^ d + M with hw
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (abs_nn_sub_le hl hφ.one_le hρ (emptyConf d) 0)
  have hS := measurableSet_cov hZ i 0
  have hT := measurableSet_cov hZ i k
  have hn : ∀ b, BM fun X : Conf d => nn l r X b := fun b => BM_nn hl b
  have hF := BM_eb_pot (φ := φ) (J := J) hφ hJ hγ hl 0 k
  have hf : BM fun X : Conf d => -(j * nn l r X 0) := ((BM.const j).mul (hn 0)).neg
  have h1 : BM fun _ : Conf d => (1:ℝ) := BM.const 1
  have h0 : BM fun _ : Conf d => (0:ℝ) := BM.const 0
  have hTθ : ω.real (cov Z i k) = ω.real (cov Z i 0) := real_cov hω hZ i k
  have hθT : 0 < ω.real (cov Z i k) := by rw [hTθ]; exact hθ
  set θ := ω.real (cov Z i 0) with hθdef
  set s := ω.real (cov Z i 0 \ cov Z i k) with hs
  have hd' : ω.real (cov Z i k \ cov Z i 0) = s := real_cov_diff' hω hZ i 0 k
  have hun : ω.real (cov Z i 0 ∪ cov Z i k) = θ + s := real_cov_union hω hZ i 0 k
  have hin : ω.real (cov Z i 0 ∩ cov Z i k) = θ - s := real_cov_inter hω hZ i 0 k
  set N := ∫ X in cov Z i 0, nn l r X 0 ∂ω with hN
  have hNk : ∫ X in cov Z i k, nn l r X k ∂ω = N := by
    rw [hN, ← setIntegral_shift hω (-(corner l k)) hS (hn 0), cov_shift hZ]
    simp only [nn_shift, add_zero]
  set x := ∫ X in cov Z i 0 \ cov Z i k, nn l r X 0 ∂ω with hx
  set y := ∫ X in cov Z i k \ cov Z i 0, nn l r X k ∂ω with hy
  have e1 : ∫ X in cov Z i 0 ∩ cov Z i k, nn l r X 0 ∂ω = N - x := by
    have := integral_inter_add_diff (μ := ω) (s := cov Z i 0) hT ((hn 0).integrable ω).integrableOn
    linarith
  have e2 : ∫ X in cov Z i 0 ∩ cov Z i k, nn l r X k ∂ω = N - y := by
    have := integral_inter_add_diff (μ := ω) (s := cov Z i k) hS ((hn k).integrable ω).integrableOn
    rw [inter_comm] at this
    linarith
  set R := ∫ X in cov Z i 0 ∩ cov Z i k, resid φ J γ l r ρ X k ∂ω with hR
  have hres : R = ∫ X in cov Z i 0 ∩ cov Z i k, eb (pot φ J γ) l X X 0 k ∂ω +
      j * ((ρ * (N - x) - ρ ^ 2 / 2 * (θ - s)) + (ρ * (N - y) - ρ ^ 2 / 2 * (θ - s))) := by
    have e3 : ∀ X : Conf d, resid φ J γ l r ρ X k = eb (pot φ J γ) l X X 0 k +
        ((j * ρ * nn l r X 0 + -(j * ρ ^ 2 / 2)) + (j * ρ * nn l r X k + -(j * ρ ^ 2 / 2))) := fun X => by
      rw [resid, ← hj]; ring
    have b1 := fun b => ((BM.const (j * ρ)).mul (hn b)).add (BM.const (Ω := Conf d) (-(j * ρ ^ 2 / 2)))
    rw [hR]
    simp_rw [e3]
    rw [integral_add (hF.integrable ω).integrableOn (((b1 0).add (b1 k)).integrable ω).integrableOn,
      integral_add ((b1 0).integrable ω).integrableOn ((b1 k).integrable ω).integrableOn, setIntegral_affine (hn 0),
      setIntegral_affine (hn k), e1, e2, hin]
    ring
  have hdev : ∀ (A : Set (Conf d)) (b : Site d), ∫ X in A, (nn l r X b - ρ) ∂ω = ∫ X in A, nn l r X b ∂ω - ρ * ω.real A := by
    intro A b
    have := setIntegral_affine (P := ω) (A := A) (hn b) 1 (-ρ)
    simp only [one_mul, ← sub_eq_add_neg] at this
    rw [this]; ring
  have hx' : |x - ρ * s| ≤ w * s := by
    rw [hx, hs, ← hdev]; exact setIntegral_abs_le_const fun X => abs_nn_sub_le hl hφ.one_le hρ X 0
  have hy' : |y - ρ * s| ≤ w * s := by
    rw [hy, ← hd', ← hdev]; exact setIntegral_abs_le_const fun X => abs_nn_sub_le hl hφ.one_le hρ X k
  have hN' : |N - ρ * θ| ≤ v := by
    rw [hN, hθdef, ← hdev]
    exact abs_integral_le_integral_abs.trans (setIntegral_abs_le ((hn 0).sub (BM.const ρ)) hv0 hv)
  have hH : ∫ X in cov Z i 0, (ρ * nn l r X 0 - ρ ^ 2 / 2) ∂ω = ρ * N - ρ ^ 2 / 2 * θ := by
    have := setIntegral_affine (P := ω) (A := cov Z i 0) (hn 0) ρ (-(ρ ^ 2 / 2))
    simp only [← sub_eq_add_neg] at this
    rw [this]; ring
  have t1 := tendsto_mean_gTwo ω hS hT hF hf (hn k) hθ hθT
  have t2 := tendsto_mean_gTwo ω hS hT h0 h1 h1 hθ hθT
  rw [← hθdef, hTθ, hun, hNk, ← hy] at t1
  rw [← hθdef, hTθ, hun] at t2
  have e4 : ∀ A : Set (Conf d), ∫ X in A, -(j * nn l r X 0) ∂ω = -(j * ∫ X in A, nn l r X 0 ∂ω) := fun A => by
    rw [integral_neg, integral_const_mul]
  have e5 : ∀ A : Set (Conf d), ∫ X in A, (1:ℝ) ∂ω = ω.real A := fun A => by simp
  rw [e4, e4, ← hx, ← hN] at t1
  rw [e5, e5, e5, e5, integral_zero, hd', hTθ, ← hθdef, ← hs] at t2
  refine ⟨_, _, fun m => ?_, t1.add (t2.const_mul (l ^ d * e)), ?_⟩
  · have b1 : BM fun X : Fin m → Conf d => gTwo (cov Z i 0) (cov Z i k) (fun x => eb (pot φ J γ) l x x 0 k)
        (fun x y => -(j * nn l r x 0) * nn l r y k) X :=
      BM.gTwo hS hT hF ((hf.comp measurable_fst).mul ((hn k).comp measurable_snd))
    have b2 : BM fun X : Fin m → Conf d => gTwo (cov Z i 0) (cov Z i k) (fun _ => 0) (fun _ _ => 1 * 1) X :=
      BM.gTwo hS hT h0 (BM.const _)
    rw [← integral_const_mul, ← integral_add (b1.integrable _) ((b2.integrable _).const_mul _)]
    exact integral_mono ((BM_glueE hφ hJ hγ hl hZ i 0 k).integrable _) ((b1.add ((BM.const _).mul b2)).integrable _)
      fun X => glueE_le i he h X
  · rw [hH]
    refine pair_algebra hθ measureReal_le_one measureReal_nonneg hj0 hw0 (by positivity) ?_ hx' hy' hN'
    linarith

end VdW.Glue
