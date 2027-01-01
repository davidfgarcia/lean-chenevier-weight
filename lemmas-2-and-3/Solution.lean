module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open MeasureTheory

/-- This is the function $x\mapsto e^{qW(\arccos x)}$ for real $q$ and $x$. Lean extends $\arccos$ to
all real numbers by the value $0$ for $x\ge 1$ and $\pi$ for $x\le -1$. Despite the name, the
definition imposes no evenness condition on $W$. -/
noncomputable def evenAngularWeight (W : ℝ → ℝ) (q x : ℝ) : ℝ :=
  Real.exp (q * W (Real.arccos x))

/-- This is the function $x\mapsto(1-x)^{\alpha}(1+x)^{\delta}e^{qW(\arccos x)}$, with real exponents
$\alpha$ and $\delta$. Lean defines it for every real $x$, using conventional values for real powers
of zero or negative numbers, but for $-1<x<1$ both bases are positive and the formula has its usual
meaning. -/
noncomputable def jacobiAngularWeight (α δ : ℝ) (W : ℝ → ℝ) (q x : ℝ) : ℝ :=
  Real.rpow (1 - x) α * Real.rpow (1 + x) δ * evenAngularWeight W q x

/-- This is the property that a family of real polynomials $p_{q,n}$, indexed by all real $q$ and
integers $n\ge 0$, satisfies two conditions. Each $p_{q,n}$ has degree $n$ and positive leading
coefficient. For every real $q$ and all integers $i,j\ge 0$, the product $p_{q,i}\,p_{q,j}\,w_q$ is
Lebesgue integrable on $(-1,1)$ with integral $1$ if $i=j$ and $0$ otherwise, where
$w_q(x)=(1-x)^{\alpha}(1+x)^{\delta}e^{qW(\arccos x)}$. -/
noncomputable def jacobiAngularOrthonormal (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) : Prop :=
  (∀ (q : ℝ) (n : ℕ), (p q n).natDegree = n ∧ 0 < (p q n).leadingCoeff) ∧
  (∀ (q : ℝ) (i j : ℕ),
    IntegrableOn (fun x : ℝ => (p q i).eval x * (p q j).eval x * jacobiAngularWeight α δ W q x) (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, (p q i).eval x * (p q j).eval x * jacobiAngularWeight α δ W q x ∂volume) = (if i = j then 1 else 0))

/-- For a family of polynomials $p_{q,n}$, this is the real number $H_q(i,j)=\int_{-1}^{1}W(\arccos
x)\,p_{q,i}(x)\,p_{q,j}(x)\,w_q(x)\,dx$, where $w_q(x)=(1-x)^{\alpha}(1+x)^{\delta}e^{qW(\arccos
x)}$. The definition does not itself require the polynomials to be orthonormal, and by Lean's
convention the integral is $0$ if the integrand is not integrable. -/
noncomputable def jacobiAngularH (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (i j : ℕ) : ℝ :=
  ∫ x in Set.Ioo (-1 : ℝ) 1, W (Real.arccos x) * (p q i).eval x * (p q j).eval x * jacobiAngularWeight α δ W q x ∂volume

/-- This is the real difference $H_q(i+1,j+1)-H_q(i,j)$ for integers $i,j\ge 0$, where $H_q(i,j)$ is the
integral over $(-1,1)$ of $W(\arccos x)\,p_{q,i}(x)\,p_{q,j}(x)$ against the weight
$(1-x)^{\alpha}(1+x)^{\delta}e^{qW(\arccos x)}$. Both indices are raised by one together. -/
noncomputable def jacobiAngularDeltaH (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (i j : ℕ) : ℝ :=
  jacobiAngularH α δ W p q (i + 1) (j + 1) - jacobiAngularH α δ W p q i j

/-- This is the function $x\mapsto 1+\log x$ on the real numbers, with the natural logarithm. Lean's
conventions are $\log 0=0$ and $\log x=\log|x|$ for $x<0$, so the function is defined for every real
$x$. -/
noncomputable def jacobiLogFactor (x : ℝ) : ℝ :=
  1 + Real.log x

/-- For real $C$ and integers $i,j\ge 0$, this is the real number $\frac{C\,(1+\log m)}{m\,M^2}$, where
$m=1+\min(i,j)$ and $M=1+\max(i,j)$. Both $m$ and $M$ are at least $1$, so the denominator is never
zero. -/
noncomputable def jacobiDifferenceBound (C : ℝ) (i j : ℕ) : ℝ :=
  let m : ℝ := 1 + ((min i j : ℕ) : ℝ)
  let M : ℝ := 1 + ((max i j : ℕ) : ℝ)
  C * jacobiLogFactor m / (m * M ^ 2)

/-- This is the average of $W$ over $[0,\pi]$, namely $\frac1\pi\int_0^\pi W(\theta)\,d\theta$. By
Lean's convention the integral is $0$ if $W$ is not integrable on $[0,\pi]$. -/
noncomputable def angularMean (W : ℝ → ℝ) : ℝ :=
  (∫ θ in Set.Icc (0 : ℝ) Real.pi, W θ ∂volume) / Real.pi

def part1 : Prop :=
  ∀ (α δ : ℝ) (W : ℝ → ℝ) (q₀ : ℝ),
    -(1 / 2 : ℝ) ≤ α → -(1 / 2 : ℝ) ≤ δ →
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, AnalyticAt ℝ W θ) →
    0 < q₀ →
    (∃ p : ℝ → ℕ → Polynomial ℝ, jacobiAngularOrthonormal α δ W p) ∧
    (∀ p : ℝ → ℕ → Polynomial ℝ,
      jacobiAngularOrthonormal α δ W p →
      ∃ C : ℝ, 0 < C ∧
        ∀ i j : ℕ,
          |jacobiAngularH α δ W p 0 i j| ≤ C / (1 + |(i : ℝ) - (j : ℝ)|) ^ 2 ∧
          |jacobiAngularDeltaH α δ W p 0 i j| ≤ jacobiDifferenceBound C i j)

def part2 : Prop :=
  ∀ (α δ : ℝ) (W : ℝ → ℝ) (q₀ : ℝ),
    -(1 / 2 : ℝ) ≤ α → -(1 / 2 : ℝ) ≤ δ →
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, AnalyticAt ℝ W θ) →
    0 < q₀ →
    (∃ p : ℝ → ℕ → Polynomial ℝ, jacobiAngularOrthonormal α δ W p) ∧
    (∀ p : ℝ → ℕ → Polynomial ℝ,
      jacobiAngularOrthonormal α δ W p →
      ∃ C : ℝ, 0 < C ∧
        ∀ q : ℝ, |q| ≤ q₀ →
          (∀ i j : ℕ,
            |jacobiAngularDeltaH α δ W p q i j| ≤ jacobiDifferenceBound C i j) ∧
          (∀ n : ℕ,
            DifferentiableAt ℝ (fun v : ℝ => jacobiAngularH α δ W p v n n) q) ∧
          (∀ n : ℕ, 1 ≤ n →
            |jacobiAngularH α δ W p q n n - angularMean W| ≤
              C * jacobiLogFactor (n : ℝ) / (n : ℝ) ^ 2 ∧
            |deriv (fun v : ℝ => jacobiAngularH α δ W p v n n) q| ≤
              C * (jacobiLogFactor (n : ℝ)) ^ 2 / (n : ℝ) ^ 3))


end
public section
open MeasureTheory

noncomputable def jacobiAngularA (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∫ x in Set.Ioo (-1 : ℝ) 1, x * (p q n).eval x * (p q (n + 1)).eval x * jacobiAngularWeight α δ W q x ∂volume

noncomputable def jacobiAngularB (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (-1 : ℝ) 1, x * ((p q n).eval x) ^ 2 * jacobiAngularWeight α δ W q x ∂volume

private def XuAnalytic (W : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ W (Set.Icc 0 Real.pi)

private theorem xuWeight_pos {U₀ : ℝ → ℝ} (q x : ℝ) : 0 < evenAngularWeight U₀ q x := by
  exact Real.exp_pos _

private theorem xuWeight_continuous {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)] (q : ℝ) : Continuous (evenAngularWeight U₀ q) := by
  exact Real.continuous_exp.comp (continuous_const.mul
    ((Fact.out : XuAnalytic U₀).continuousOn.comp_continuous Real.continuous_arccos
      (fun x => ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩)))

private theorem xuIntegrable_mul_on {s : Set ℝ} {f w : ℝ → ℝ}
    (hs : MeasurableSet s) (hK : IsCompact s)
    (hf : ContinuousOn f s) (hw : IntegrableOn w s volume) :
    IntegrableOn (fun x => f x * w x) s volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  apply hw.bdd_mul (hf.aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  exact hC x hx

private theorem xuIntegrable_weighted {f w : ℝ → ℝ}
    (hf : Continuous f) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn (fun x => f x * w x) (Set.Ioo (-1 : ℝ) 1) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hf.continuousOn
  apply hw.bdd_mul hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

private theorem xuJacobi_base_integrable (α δ : ℝ) (ha : -1 < α) (hd : -1 < δ) :
    IntegrableOn (fun x : ℝ => (1-x)^α * (1+x)^δ) (Set.Ioo (-1 : ℝ) 1) volume := by
  have h₁ : IntervalIntegrable (fun x : ℝ => (1+x)^δ) volume (-1) 0 := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hd).comp_add_left 1
  have h₂ : IntervalIntegrable (fun x : ℝ => (1-x)^α) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) ha).comp_sub_left 1 |>.symm
  have hc₁ : ContinuousOn (fun x : ℝ => (1-x)^α) (Set.Icc (-1) 0) := by
    intro x hx
    exact ((Real.continuousAt_rpow_const (1-x) α (.inl (by linarith [hx.2]))).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hc₂ : ContinuousOn (fun x : ℝ => (1+x)^δ) (Set.Icc 0 1) := by
    intro x hx
    exact ((Real.continuousAt_rpow_const (1+x) δ (.inl (by linarith [hx.1]))).comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have hL := xuIntegrable_mul_on measurableSet_Icc isCompact_Icc hc₁
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mp h₁)
  have hR := xuIntegrable_mul_on measurableSet_Icc isCompact_Icc hc₂
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h₂)
  have hR' : IntegrableOn (fun x : ℝ => (1-x)^α * (1+x)^δ) (Set.Icc 0 1) volume := by
    simpa only [mul_comm] using hR
  apply (hL.union hR').mono_set
  exact Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Icc_union_Icc

private theorem xuJacobi_weight_integrable {W : ℝ → ℝ} [Fact (XuAnalytic W)]
    (α δ q : ℝ) (ha : -1 < α) (hd : -1 < δ) :
    IntegrableOn (jacobiAngularWeight α δ W q) (Set.Ioo (-1 : ℝ) 1) volume := by
  have h := xuIntegrable_weighted (xuWeight_continuous (U₀ := W) q)
    (xuJacobi_base_integrable α δ ha hd)
  convert h using 1
  ext x
  exact mul_comm _ _

private theorem xuJacobi_weight_positive (α δ : ℝ) (W : ℝ → ℝ) (q : ℝ)
    (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < jacobiAngularWeight α δ W q x := by
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) _)) (xuWeight_pos q x)

private theorem xuJacobi_weight_continuousOn {W : ℝ → ℝ} [Fact (XuAnalytic W)]
    (α δ q : ℝ) : ContinuousOn (jacobiAngularWeight α δ W q) (Set.Ioo (-1 : ℝ) 1) := by
  have h₁ : ContinuousOn (fun x : ℝ => (1-x)^α) (Set.Ioo (-1) 1) := by
    intro x hx
    exact ((Real.continuousAt_rpow_const (1-x) α (.inl (by linarith [hx.2]))).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have h₂ : ContinuousOn (fun x : ℝ => (1+x)^δ) (Set.Ioo (-1) 1) := by
    intro x hx
    exact ((Real.continuousAt_rpow_const (1+x) δ (.inl (by linarith [hx.1]))).comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  exact (h₁.mul h₂).mul (xuWeight_continuous q).continuousOn

private theorem xuIntegral_weighted_pos (f w : ℝ → ℝ) (hf : Continuous f)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1))
    (hn : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f x * w x)
    (hp : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < f x * w x) :
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1, f x * w x ∂volume := by
  have hi := xuIntegrable_weighted hf hw
  have hn' : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (fun x => f x * w x) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact hn x hx
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn') ?_
  intro he
  have ha := (setIntegral_eq_zero_iff_of_nonneg_ae hn' hi).mp he.symm
  have hz := Measure.eqOn_open_of_ae_eq ha isOpen_Ioo (hf.continuousOn.mul hc) continuous_zero.continuousOn
  obtain ⟨x, hx, hxp⟩ := hp
  exact hxp.ne' (hz hx)

private def xuMonicOrthogonal (w : ℝ → ℝ) (n : ℕ) (P : Polynomial ℝ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
    ∀ k : ℕ, k < n →
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * w x) (Set.Ioo (-1) 1) volume ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * w x ∂volume) = 0

open Polynomial in
private theorem xuExists_nonroot (P : Polynomial ℝ) (hP : P ≠ 0) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, P.eval x ≠ 0 := by
  by_contra! h
  exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1))
    (P.finite_setOfPred_isRoot hP |>.subset (fun x hx => h x hx))

open Polynomial in
private theorem xuOrthogonal_lower {w : ℝ → ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : ∀ k : ℕ, k < n →
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * w x) (Set.Ioo (-1) 1) volume ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * w x ∂volume) = 0)
    (R : Polynomial ℝ) (hR : R.natDegree < n) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * R.eval x * w x ∂volume = 0 := by
  have hsum (x : ℝ) : R.eval x = ∑ k ∈ Finset.range n, R.coeff k * x ^ k := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' hR]
    simp [eval_finsetSum]
  calc
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
        ∑ k ∈ Finset.range n, R.coeff k * (P.eval x * x ^ k * w x) ∂volume := by
        congr 1; ext x
        rw [hsum, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl
        intro k hk; ring
    _ = ∑ k ∈ Finset.range n, R.coeff k *
          (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * w x ∂volume) := by
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · intro k hk
          exact (hP k (Finset.mem_range.mp hk)).1.const_mul _
    _ = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [(hP k (Finset.mem_range.mp hk)).2, mul_zero]

open Polynomial in
private theorem xuOrthogonal_unique {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1)) (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x) {n : ℕ} {P R : Polynomial ℝ}
    (hP : xuMonicOrthogonal w n P) (hR : xuMonicOrthogonal w n R) : P = R := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_monic_natDegree_zero hP.1 hP.2.1,
      eq_one_of_monic_natDegree_zero hR.1 hR.2.1]
  · have hp : IsMonicOfDegree P n := ⟨hP.2.1, hP.1⟩
    have hr : IsMonicOfDegree R n := ⟨hR.2.1, hR.1⟩
    have hd := hp.natDegree_sub_lt hn hr; let S := P - R
    have h1 := xuOrthogonal_lower hP.2.2 S hd; have h2 := xuOrthogonal_lower hR.2.2 S hd
    have hi : ∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x ^ 2 * w x ∂volume = 0 := by
      have he : (fun x : ℝ => S.eval x ^ 2 * w x) =
          fun x => P.eval x * S.eval x * w x - R.eval x * S.eval x * w x := by
        ext x; simp [S]
        ring
      rw [he, integral_sub, h1, h2, sub_zero]
      · exact xuIntegrable_weighted (P.continuous.mul S.continuous) hw
      · exact xuIntegrable_weighted (R.continuous.mul S.continuous) hw
    by_contra hne
    have hs : S ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot S hs
    have hp' := xuIntegral_weighted_pos (fun x => S.eval x ^ 2) w (S.continuous.pow 2) hw hc
      (fun y hy => mul_nonneg (sq_nonneg _) (hpw y hy).le)
      ⟨x, hx, mul_pos (sq_pos_of_ne_zero hxs) (hpw x hx)⟩
    linarith

open Polynomial in
private theorem xuOrthogonal_no_root_right {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1)) (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x) {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal w n P) {a : ℝ} (ha : 1 ≤ a) :
    P.eval a ≠ 0 := by
  intro hz; obtain ⟨R, hR⟩ := (dvd_iff_isRoot).2 (show P.IsRoot a from hz)
  have hr : R ≠ 0 := by
    intro h; exact hP.1.ne_zero (by rw [hR, h, mul_zero])
  have hd : R.natDegree < n := by
    rw [← hP.2.1, hR, natDegree_mul (X_sub_C_ne_zero a) hr, natDegree_X_sub_C]; omega
  have h0 := xuOrthogonal_lower hP.2.2 R hd
  have he : (fun x : ℝ => (a - x) * R.eval x ^ 2 * w x) =
      fun x => -(P.eval x * R.eval x * w x) := by
    ext x
    conv_rhs => rw [hR]
    simp; ring
  have hzero : ∫ x in Set.Ioo (-1 : ℝ) 1, (a - x) * R.eval x ^ 2 * w x ∂volume = 0 := by
    rw [he, integral_neg, h0, neg_zero]
  obtain ⟨x, hx, hxs⟩ := xuExists_nonroot R hr
  have hpos := xuIntegral_weighted_pos (fun x => (a - x) * R.eval x ^ 2) w ((continuous_const.sub continuous_id).mul (R.continuous.pow 2)) hw hc
    (fun y hy => mul_nonneg (mul_nonneg (by linarith [hy.2]) (sq_nonneg _)) (hpw y hy).le)
    ⟨x, hx, mul_pos (mul_pos (by linarith [hx.2]) (sq_pos_of_ne_zero hxs)) (hpw x hx)⟩
  linarith

open Polynomial in
private theorem xuOrthogonal_endpoint_pos {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1)) (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x) {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal w n P) : 0 < P.eval 1 := by
  by_cases hn : n = 0
  · have he : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero (hP.2.1.trans hn)]
      have hh : P.coeff 0 = 1 := by rw [← hP.2.1.trans hn, coeff_natDegree, hP.1]
      simp [hh]
    simp [he]
  · by_contra! h
    have hd : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by rw [hP.2.1]; exact Nat.pos_of_ne_zero hn)
    have ht := P.tendsto_atTop_of_leadingCoeff_nonneg hd (by rw [hP.1]; positivity)
    have hv : ∀ᶠ x in Filter.atTop, 0 < P.eval x := ht.eventually_gt_atTop 0
    obtain ⟨b, hb'⟩ := Filter.eventually_atTop.mp hv; let y := max 1 b
    have hpy : 0 < P.eval y := hb' y (le_max_right _ _)
    have hmem : 0 ∈ Set.Icc (P.eval 1) (P.eval y) := ⟨h, hpy.le⟩
    obtain ⟨a, ha, hzero⟩ := intermediate_value_Icc (le_max_left 1 b) P.continuous.continuousOn hmem
    exact xuOrthogonal_no_root_right hw hc hpw hP ha.1 hzero

open Polynomial in
private theorem xuOrthogonal_exists {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1)) (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x) (n : ℕ) :
    ∃ P : Polynomial ℝ, xuMonicOrthogonal w n P := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by simp [xuMonicOrthogonal]⟩
  have hi (P : Polynomial ℝ) (k : ℕ) :
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * w x) (Set.Ioo (-1) 1) volume :=
    xuIntegrable_weighted (P.continuous.mul (continuous_id.pow k)) hw
  let B : Polynomial ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun P i => ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ (i : ℕ) * w x ∂volume
      map_add' := by
        intro P R; ext i
        simp only [eval_add, add_mul, Pi.add_apply]; exact integral_add (hi P i) (hi R i)
      map_smul' := by
        intro a P; ext i
        simp only [smul_eq_C_mul, eval_mul, eval_C, mul_assoc, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        exact integral_const_mul a _ }
  let E := degreeLTEquiv ℝ n
  let S : (Fin n → ℝ) →ₗ[ℝ] Polynomial ℝ :=
    (degreeLT ℝ n).subtype.comp E.symm.toLinearMap
  have hs (v : Fin n → ℝ) : (S v).natDegree < n := by
    by_cases hz : S v = 0
    · simp [hz, Nat.pos_of_ne_zero hn]
    · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.mp (E.symm v).property)
  have hsinj : Function.Injective S := by
    intro v w h; apply E.symm.injective
    exact Subtype.ext h
  let A := B.comp S
  have hainj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 ?_; intro v hv
    have hz (k : ℕ) (hk : k < n) :
        (∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ k * w x ∂volume) = 0 :=
      congrFun hv ⟨k, hk⟩
    have h0 := xuOrthogonal_lower (fun k hk => ⟨hi (S v) k, hz k hk⟩) (S v) (hs v)
    by_contra hne
    have hS : S v ≠ 0 := by
      intro h; apply hne
      apply hsinj; simpa using h
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot (S v) hS
    have hp := xuIntegral_weighted_pos (fun x => (S v).eval x * (S v).eval x) w ((S v).continuous.mul (S v).continuous) hw hc
      (fun y hy => mul_nonneg (mul_self_nonneg _) (hpw y hy).le)
      ⟨x, hx, mul_pos (mul_self_pos.mpr hxs) (hpw x hx)⟩
    linarith
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hainj) (B (X ^ n))
  let P : Polynomial ℝ := X ^ n - S v
  have hmonic : IsMonicOfDegree P n := (isMonicOfDegree_X_pow ℝ n).sub (hs v)
  have hz : B P = 0 := by
    rw [show P = X ^ n - S v from rfl, map_sub]; exact sub_eq_zero.mpr hv.symm
  exact ⟨P, hmonic.monic, hmonic.natDegree_eq, fun k hk => ⟨hi P k, congrFun hz ⟨k,hk⟩⟩⟩


open Polynomial in
private theorem xuFinite_polynomial_expansion (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, (P n).natDegree = n ∧ P n ≠ 0) (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree ≤ n) :
    ∃ c : Fin (n+1) → ℝ, R = ∑ k : Fin (n+1), C (c k)*P k := by
  let S : Polynomial.Sequence ℝ := ⟨P,fun k =>
    (degree_eq_natDegree (hP k).2).trans (by rw [(hP k).1])⟩
  have hspan : Submodule.span ℝ (S '' Set.Iio (n+1)) = degreeLT ℝ (n+1) :=
    S.span_degreeLT (fun k hk => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hP k).2))
  have hset : S '' Set.Iio (n+1) = Set.range (fun k : Fin (n+1) => P k) := by
    ext p; constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨⟨k,hk⟩,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k,k.isLt,rfl⟩
  have hr : R ∈ degreeLT ℝ (n+1) := mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hR))
  rw [← hspan,hset] at hr; obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hr
  refine ⟨c,?_⟩; simpa only [Polynomial.smul_eq_C_mul] using hc.symm


open Polynomial in
private theorem xuMonic_norm_pos {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1))
    (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x) (P : Polynomial ℝ) (hP : P ≠ 0) :
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * w x ∂volume := by
  obtain ⟨x,hx,hxs⟩ := xuExists_nonroot P hP
  exact xuIntegral_weighted_pos (fun x => P.eval x ^ 2) w (P.continuous.pow 2) hw hc
    (fun y hy => mul_nonneg (sq_nonneg _) (hpw y hy).le)
    ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (hpw x hx)⟩

open Polynomial in
private theorem xuNormalize_monic {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1))
    (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, xuMonicOrthogonal w n (P n)) :
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let S := fun n => C (1/Real.sqrt (h n))*P n
    (∀ n, (S n).natDegree = n ∧ 0 < (S n).leadingCoeff) ∧
    (∀ i j, IntegrableOn (fun x => (S i).eval x * (S j).eval x * w x) (Set.Ioo (-1 : ℝ) 1) volume ∧
       (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x * (S j).eval x * w x ∂volume) = if i = j then 1 else 0) := by
  intro h S
  have hh (n : ℕ) : 0 < h n := xuMonic_norm_pos hw hc hpw (P n) (hP n).1.ne_zero
  have hs (n : ℕ) : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh n)
  have heS (n : ℕ) (x : ℝ) : (S n).eval x = (P n).eval x/Real.sqrt (h n) := by
    simp only [S,eval_mul,eval_C,one_div,div_eq_mul_inv]; ring
  refine ⟨?_,?_⟩
  · intro n
    dsimp [S]
    refine ⟨by rw [natDegree_C_mul (one_div_ne_zero (hs n).ne'),(hP n).2.1],?_⟩
    rw [leadingCoeff_mul, leadingCoeff_C, (hP n).1]
    exact mul_pos (one_div_pos.mpr (hs n)) zero_lt_one
  · intro i j
    refine ⟨xuIntegrable_weighted ((S i).continuous.mul (S j).continuous) hw,?_⟩
    simp_rw [heS]
    rw [show (fun x => (P i).eval x / Real.sqrt (h i) * ((P j).eval x / Real.sqrt (h j)) * w x) =
      fun x => ((P i).eval x * (P j).eval x * w x) / (Real.sqrt (h i) * Real.sqrt (h j)) by
        ext x; ring, integral_div]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, ← pow_two, Real.sq_sqrt (hh i).le]
      exact div_self (hh i).ne'
    · rw [if_neg hij]
      rcases lt_or_gt_of_ne hij with hij' | hij'
      · have ho := xuOrthogonal_lower (hP j).2.2 (P i) (by rw [(hP i).2.1]; exact hij')
        rw [show (fun x => (P i).eval x * (P j).eval x * w x) =
            fun x => (P j).eval x * (P i).eval x * w x by ext x; ring, ho, zero_div]
      · have ho := xuOrthogonal_lower (hP i).2.2 (P j) (by rw [(hP j).2.1]; exact hij')
        rw [ho,zero_div]

open Polynomial in
private theorem xuOrthonormal_lower {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (S : ℕ → Polynomial ℝ) (hS : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (ho : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x * (S j).eval x * w x ∂volume) = if i = j then 1 else 0)
    (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < n) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x * R.eval x * w x ∂volume) = 0 := by
  obtain ⟨c,hc⟩ := xuFinite_polynomial_expansion S hS (n-1) R (by omega)
  rw [hc]
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro k hk
    rw [show (fun x => (S n).eval x * (c k * (S k).eval x) * w x) =
      fun x => c k * ((S n).eval x * (S k).eval x * w x) by ext x; ring,
      integral_const_mul,ho,if_neg (by omega : n ≠ (k : ℕ)), mul_zero]
  · intro k hk
    exact xuIntegrable_weighted (by fun_prop) hw

open Polynomial in
private theorem xuOrthonormal_unique {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ContinuousOn w (Set.Ioo (-1 : ℝ) 1))
    (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x)
    (S T : ℕ → Polynomial ℝ)
    (hS : ∀ n, (S n).natDegree = n ∧ 0 < (S n).leadingCoeff)
    (hT : ∀ n, (T n).natDegree = n ∧ 0 < (T n).leadingCoeff)
    (hoS : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x * (S j).eval x * w x ∂volume) = if i = j then 1 else 0)
    (hoT : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x * (T j).eval x * w x ∂volume) = if i = j then 1 else 0) :
    S = T := by
  have hm (U : ℕ → Polynomial ℝ)
      (hU : ∀ n, (U n).natDegree = n ∧ 0 < (U n).leadingCoeff)
      (ho : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (U i).eval x * (U j).eval x * w x ∂volume) = if i = j then 1 else 0)
      (n : ℕ) : xuMonicOrthogonal w n (C ((U n).leadingCoeff⁻¹) * U n) := by
    have hn := (hU n).2.ne'
    refine ⟨monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hn),
      by rw [natDegree_C_mul (inv_ne_zero hn), (hU n).1],?_⟩
    intro k hk
    refine ⟨xuIntegrable_weighted (by fun_prop) hw,?_⟩
    simp only [eval_mul, eval_C]
    rw [show (fun x => ((U n).leadingCoeff⁻¹ * (U n).eval x) * x^k * w x) =
        fun x => (U n).leadingCoeff⁻¹ * ((U n).eval x * x^k * w x) by ext x; ring,
        integral_const_mul]
    have hl := xuOrthonormal_lower hw U (fun j => ⟨(hU j).1, leadingCoeff_ne_zero.mp (hU j).2.ne'⟩) ho n (X^k)
      (by simpa using hk)
    simpa only [eval_pow,eval_X,hl,mul_zero] using congrArg (fun y : ℝ => (U n).leadingCoeff⁻¹ * y) hl
  funext n
  have he := xuOrthogonal_unique hw hc hpw (hm S hS hoS n) (hm T hT hoT n)
  have he' : S n = C ((S n).leadingCoeff / (T n).leadingCoeff) * T n := by
    calc
      S n = C (S n).leadingCoeff * (C ((S n).leadingCoeff⁻¹) * S n) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hS n).2.ne', C_1, one_mul]
      _ = _ := by rw [he, ← mul_assoc, ← C_mul, div_eq_mul_inv]
  have hnorm := hoS n n
  rw [he'] at hnorm
  simp only [if_pos rfl, eval_mul, eval_C] at hnorm
  rw [show (fun x => ((S n).leadingCoeff / (T n).leadingCoeff * (T n).eval x) *
      ((S n).leadingCoeff / (T n).leadingCoeff * (T n).eval x) * w x) =
      fun x => ((S n).leadingCoeff / (T n).leadingCoeff)^2 * ((T n).eval x * (T n).eval x * w x) by ext x; ring,
      integral_const_mul, hoT, if_pos rfl, mul_one] at hnorm
  have hp := div_pos (hS n).2 (hT n).2
  have hratio : (S n).leadingCoeff / (T n).leadingCoeff = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ (1 : ℝ) (by simpa using hnorm) with h | h
    · exact h
    · linarith
  rw [he', hratio, C_1, one_mul]

private theorem xuIntegral_weighted_hasDerivAt (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (F G : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hd : ∀ q x, HasDerivAt (fun t => F t x) (G q x) q) (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1, F t x * w x ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1, G q x * w x ∂volume) q := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  let K := Set.Icc (q-1) (q+1) ×ˢ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image hG.norm.continuousOn
  have hcont (t : ℝ) : Continuous (F t) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hgcont : Continuous (G q) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have hi (t : ℝ) := xuIntegrable_weighted (hcont t) hw
  have hgi := xuIntegrable_weighted hgcont hw
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t x => F t x * w x) (F' := fun t x => G t x * w x)
    (s := Set.Ioo (q-1) (q+1)) (bound := fun x => M * ‖w x‖)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall (fun t => (hi t).aestronglyMeasurable))
    (hi q) hgi.aestronglyMeasurable ?_ (hw.norm.const_mul M)
    (Filter.Eventually.of_forall (fun x t _ => (hd t x).mul_const (w x)))).2
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo] with x hx
  intro t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM ⟨(t,x), ⟨Set.Ioo_subset_Icc_self ht, Set.Ioo_subset_Icc_self hx⟩, rfl⟩) (norm_nonneg _)

private theorem xuWeight_hasDerivAt {U₀ : ℝ → ℝ} (q x : ℝ) :
    HasDerivAt (fun t => evenAngularWeight U₀ t x) (Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x) q := by
  simpa [evenAngularWeight, Real.log_exp, mul_comm] using (((hasDerivAt_id q).mul_const (U₀ (Real.arccos x))).exp)

private theorem xuWeight_joint_continuous {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)] :
    Continuous (fun p : ℝ × ℝ => evenAngularWeight U₀ p.1 p.2) := by
  have he (q x : ℝ) : evenAngularWeight U₀ q x = Real.exp (q * Real.log (evenAngularWeight U₀ 1 x)) := by
    simp [evenAngularWeight, Real.log_exp]
  rw [show (fun p : ℝ × ℝ => evenAngularWeight U₀ p.1 p.2) =
    fun p => Real.exp (p.1 * Real.log (evenAngularWeight U₀ 1 p.2)) from funext (fun p => he p.1 p.2)]
  exact Real.continuous_exp.comp (continuous_fst.mul
    ((((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne')).comp continuous_snd))

private theorem xuWeighted_moment_smooth {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)]
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume) (k : ℕ) :
    ContDiff ℝ 2 (fun q : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k * g x * evenAngularWeight U₀ q x ∂volume) := by
  let V (x : ℝ) := Real.log (evenAngularWeight U₀ 1 x)
  let f (l : ℕ) (q x : ℝ) := x^k * V x^l * evenAngularWeight U₀ q x
  let I (l : ℕ) (q : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, f l q x * g x ∂volume
  have hV : Continuous V := (xuWeight_continuous (U₀ := U₀) 1).log (fun x => (xuWeight_pos (U₀ := U₀) 1 x).ne')
  have hc (l : ℕ) : Continuous (Function.uncurry (f l)) :=
    ((continuous_snd.pow k).mul ((hV.comp continuous_snd).pow l)).mul xuWeight_joint_continuous
  have hD (l : ℕ) (q : ℝ) : HasDerivAt (I l) (I (l+1) q) q := by
    apply xuIntegral_weighted_hasDerivAt g hg (f l) (f (l+1)) (hc l) (hc (l+1))
    intro t x
    have hh := (xuWeight_hasDerivAt (U₀ := U₀) t x).const_mul (x^k * V x^l)
    convert hh using 1
    simp only [f, pow_succ, V]
    ring
  have hd (l : ℕ) : Differentiable ℝ (I l) := fun q => (hD l q).differentiableAt
  have he (l : ℕ) : deriv (I l) = I (l+1) := funext fun q => (hD l q).deriv
  have hI : ContDiff ℝ 2 (I 0) := by
    rw [show (2 : WithTop ENat) = 1 + 1 by decide, contDiff_succ_iff_deriv]
    refine ⟨hd 0, by intro h; norm_num at h, ?_⟩
    rw [he, contDiff_one_iff_deriv]
    refine ⟨hd 1, ?_⟩
    rw [he]
    exact (hd 2).continuous
  convert hI using 1
  ext q
  congr 1
  ext x
  simp only [I, f, pow_zero, mul_one]
  ring

private theorem xuDet_smooth {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, ContDiff ℝ 2 (fun q => M q i j)) :
    ContDiff ℝ 2 (fun q => (M q).det) := by
  simp only [Matrix.det_apply']; apply ContDiff.sum
  intro σ hσ; apply contDiff_const.mul
  exact contDiff_prod (fun i _ => h (σ i) i)

open Polynomial in
private theorem xuWeighted_coeff_smooth (w : ℝ → ℝ → ℝ)
    (hw : ∀ q, IntegrableOn (w q) (Set.Ioo (-1 : ℝ) 1) volume)
    (hc : ∀ q, ContinuousOn (w q) (Set.Ioo (-1 : ℝ) 1))
    (hp : ∀ q x, x ∈ Set.Ioo (-1 : ℝ) 1 → 0 < w q x)
    (hmom : ∀ j : ℕ, ContDiff ℝ 2 (fun q => ∫ x in Set.Ioo (-1 : ℝ) 1, x^j * w q x ∂volume))
    (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hO : ∀ q (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x * R.eval x * w q x ∂volume = 0)
    (k : ℕ) : ContDiff ℝ 2 (fun q => (P q).coeff k) := by
  classical
  by_cases hk : k < n
  · let mom (q : ℝ) (j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ j * w q x ∂volume
    let M (q : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => mom q ((i : ℕ) + (j : ℕ))
    let B (q : ℝ) (i : Fin n) := -mom q (n + (i : ℕ)); let E := degreeLTEquiv ℝ n
    let S (v : Fin n → ℝ) : Polynomial ℝ := (E.symm v).val
    have hsinj : Function.Injective S := by
      intro v z h; apply E.symm.injective
      exact Subtype.ext h
    have hev (v : Fin n → ℝ) (x : ℝ) :
        (S v).eval x = ∑ j : Fin n, v j * x ^ (j : ℕ) := by
      simpa [S,E] using eval_eq_sum_degreeLTEquiv (E.symm v).property x
    have hi (q : ℝ) (R : Polynomial ℝ) (i : ℕ) :
        IntegrableOn (fun x : ℝ => R.eval x * x ^ i * w q x) (Set.Ioo (-1) 1) volume :=
      xuIntegrable_weighted (R.continuous.mul (continuous_id.pow i)) (hw q)
    have hmul (q : ℝ) (v : Fin n → ℝ) (i : Fin n) :
        (M q).mulVec v i = ∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ (i : ℕ) * w q x ∂volume := by
      simp_rw [Matrix.mulVec, dotProduct,M,mom,hev,Finset.sum_mul]; rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j hj; rw [← integral_mul_const]
        congr 1; ext x
        rw [pow_add]; ring
      · intro j hj
        exact xuIntegrable_weighted ((continuous_const.mul (continuous_id.pow _)).mul (continuous_id.pow _)) (hw q)
    have hinj (q : ℝ) : Function.Injective (M q).mulVec := by
      change Function.Injective (M q).mulVecLin; refine (injective_iff_map_eq_zero (M q).mulVecLin).2 ?_
      intro v hv
      have hz (i : Fin n) :
          (∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ (i : ℕ) * w q x ∂volume) = 0 := by
        rw [← hmul q v i]; exact congrFun hv i
      have h0 : (∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * (S v).eval x * w q x ∂volume) = 0 := by
        calc
          _ = ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin n, v i *
                ((S v).eval x * x ^ (i : ℕ) * w q x) ∂volume := by
            congr 1; ext x
            conv_lhs => rw [show (S v).eval x * (S v).eval x * w q x =
                (S v).eval x * (∑ j : Fin n, v j * x ^ (j : ℕ)) * w q x by
                  rw [← hev]]
            rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl
            intro i _; ring
          _ = _ := by
            rw [integral_finsetSum]
            · simp_rw [integral_const_mul,hz,mul_zero,Finset.sum_const_zero]
            · intro i _
              exact (hi q (S v) i).const_mul _
      by_contra hne
      have hS : S v ≠ 0 := by
        intro h; apply hne
        apply hsinj; simpa [S,E] using h
      obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (S v) hS
      have hpos := xuIntegral_weighted_pos (fun x => (S v).eval x * (S v).eval x) (w q) ((S v).continuous.mul (S v).continuous) (hw q) (hc q)
        (fun y hy => mul_nonneg (mul_self_nonneg _) (hp q y hy).le)
        ⟨x,hx,mul_pos (mul_self_pos.mpr hxs) (hp q x hx)⟩
      linarith
    have hdet (q : ℝ) : (M q).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.mulVec_injective_iff_isUnit.mp (hinj q)))
    let c (q : ℝ) (i : Fin n) := Matrix.cramer (M q) (B q) i / (M q).det
    have hc (q : ℝ) : (M q).mulVec (c q) = B q := by
      rw [show c q = (M q).det⁻¹ • Matrix.cramer (M q) (B q) by
          ext i; simp [c,div_eq_mul_inv,mul_comm], Matrix.mulVec_smul,
        Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ (hdet q),one_smul]
    have he (q : ℝ) : (P q).coeff k = c q ⟨k,hk⟩ := by
      let R := P q - X^n
      have hR : R.natDegree < n := (hP q).natDegree_sub_X_pow (by omega)
      have hr : R ∈ degreeLT ℝ n :=
        mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hR))
      let v := E ⟨R,hr⟩; have hvR : S v = R := by simp [S,v,E]
      have hv : (M q).mulVec v = B q := by
        ext i; rw [hmul,hvR]
        simp only [R,eval_sub,eval_pow,eval_X,sub_mul]
        have hInt : IntegrableOn (fun x : ℝ => x^n*x^(i : ℕ)*w q x) (Set.Ioo (-1) 1) volume :=
          xuIntegrable_weighted ((continuous_id.pow n).mul (continuous_id.pow (i : ℕ))) (hw q)
        rw [integral_sub (hi q (P q) i) hInt]; have ho := hO q (X^(i : ℕ)) (by simp)
        simp only [eval_pow,eval_X] at ho
        rw [ho,zero_sub]; simp only [B,mom,pow_add]
      have hvc : v = c q := hinj q (hv.trans (hc q).symm)
      have h : v ⟨k,hk⟩ = R.coeff k := rfl; rw [hvc] at h
      simpa [R,coeff_X_pow,show k ≠ n by omega] using h.symm
    have hM (i j : Fin n) : ContDiff ℝ 2 (fun q => M q i j) := hmom _
    have hB (i : Fin n) : ContDiff ℝ 2 (fun q => B q i) := (hmom _).neg
    have hcramer (i : Fin n) : ContDiff ℝ 2 (fun q => Matrix.cramer (M q) (B q) i) := by
      simp only [Matrix.cramer_apply]; apply xuDet_smooth
      intro j l
      by_cases h : l = i
      · subst l
        simpa only [Matrix.updateCol_self] using hB j
      · simpa only [Matrix.updateCol_ne h] using hM j l
    simp_rw [he]; exact (hcramer _).div (xuDet_smooth M hM) hdet
  · by_cases h : k = n
    · subst k
      have he (q : ℝ) : (P q).coeff n = 1 := by rw [← (hP q).natDegree_eq,coeff_natDegree,(hP q).monic]
      simp_rw [he]; exact contDiff_const
    · have he (q : ℝ) : (P q).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [(hP q).natDegree_eq]; omega)
      simp_rw [he]; exact contDiff_const



private theorem xuPerturbed_weight_integrable {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)]
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume) (q : ℝ) :
    IntegrableOn (fun x => g x * evenAngularWeight U₀ q x) (Set.Ioo (-1 : ℝ) 1) volume := by
  have h := xuIntegrable_weighted (xuWeight_continuous (U₀ := U₀) q) hg
  simpa only [mul_comm] using h

private theorem xuPerturbed_integral_hasDerivAt {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)]
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (F D : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hD : Continuous (Function.uncurry D)) (hd : ∀ q x, HasDerivAt (fun t => F t x) (D q x) q) (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1, F t x * (g x * evenAngularWeight U₀ t x) ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1, (D q x + F q x * Real.log (evenAngularWeight U₀ 1 x)) *
        (g x * evenAngularWeight U₀ q x) ∂volume) q := by
  let V (x : ℝ) := Real.log (evenAngularWeight U₀ 1 x)
  have hV : Continuous V := (xuWeight_continuous (U₀ := U₀) 1).log
    (fun x => (xuWeight_pos (U₀ := U₀) 1 x).ne')
  let E (t x : ℝ) := F t x * evenAngularWeight U₀ t x
  let G (t x : ℝ) := (D t x + F t x * V x) * evenAngularWeight U₀ t x
  have hE : Continuous (Function.uncurry E) := hF.mul xuWeight_joint_continuous
  have hG : Continuous (Function.uncurry G) :=
    (hD.add (hF.mul (hV.comp continuous_snd))).mul xuWeight_joint_continuous
  have hder := xuIntegral_weighted_hasDerivAt g hg E G hE hG (fun t x => by
    have hh := (hd t x).mul (xuWeight_hasDerivAt (U₀ := U₀) t x)
    convert hh using 1
    simp only [G,V]
    ring) q
  convert hder using 1 <;> (try funext t) <;> congr 1 <;> ext x <;> dsimp [E,G,V] <;> ring

open Polynomial in
private theorem xuMonic_eval_smooth (P : ℝ → Polynomial ℝ) (n : ℕ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hc : ∀ i : ℕ, ContDiff ℝ 2 (fun q => (P q).coeff i)) :
    let V (q x : ℝ) := ∑ i ∈ Finset.range n, deriv (fun t => (P t).coeff i) q * x^i
    Continuous (Function.uncurry (fun q x => (P q).eval x)) ∧
    Continuous (Function.uncurry V) ∧
    ∀ q x, HasDerivAt (fun t => (P t).eval x) (V q x) q := by
  intro V
  have he (t x : ℝ) : (P t).eval x = (∑ i ∈ Finset.range n, (P t).coeff i * x ^ i) + x ^ n := by
    rw [(P t).eval_eq_sum_range, (hP t).natDegree_eq, Finset.sum_range_succ,
      ← (hP t).natDegree_eq, coeff_natDegree, (hP t).monic, (hP t).natDegree_eq, one_mul]
  refine ⟨?_,?_,?_⟩
  · change Continuous (fun p : ℝ × ℝ => (P p.1).eval p.2)
    simp_rw [he]
    exact (continuous_finsetSum _ (fun i _ => ((hc i).continuous.comp continuous_fst).mul
      (continuous_snd.pow i))).add (continuous_snd.pow n)
  · change Continuous (fun p : ℝ × ℝ => ∑ i ∈ Finset.range n, deriv (fun t => (P t).coeff i) p.1 * p.2 ^ i)
    exact continuous_finsetSum _ (fun i _ => (((hc i).continuous_deriv (by norm_num)).comp
      continuous_fst).mul (continuous_snd.pow i))
  · intro t x
    simp_rw [he]
    exact (HasDerivAt.fun_sum (u := Finset.range n) (fun i _ =>
      (((hc i).differentiable (by norm_num) t).hasDerivAt).mul_const (x ^ i))).add_const _

open Polynomial in
private theorem xuPerturbed_norm_hasDerivAt {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)]
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (n : ℕ) (P : ℝ → Polynomial ℝ) (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hc : ∀ i : ℕ, ContDiff ℝ 2 (fun q => (P q).coeff i))
    (hO : ∀ q (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x * R.eval x * (g x * evenAngularWeight U₀ q x) ∂volume = 0)
    (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1, (P t).eval x^2 * (g x * evenAngularWeight U₀ t x) ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x^2 * Real.log (evenAngularWeight U₀ 1 x) *
        (g x * evenAngularWeight U₀ q x) ∂volume) q := by
  let E (t x : ℝ) := (P t).eval x
  let V (t x : ℝ) := ∑ i ∈ Finset.range n, deriv (fun t => (P t).coeff i) t * x^i
  obtain ⟨hE,hV,hdE⟩ := xuMonic_eval_smooth P n hP hc
  have hE' : Continuous (Function.uncurry E) := hE
  have hV' : Continuous (Function.uncurry V) := hV
  have hEc2 : Continuous (Function.uncurry (fun t x => E t x^2)) := by
    change Continuous (fun p : ℝ × ℝ => E p.1 p.2 ^ 2)
    exact hE'.pow 2
  have hDc : Continuous (Function.uncurry (fun t x => 2 * E t x * V t x)) := by
    change Continuous (fun p : ℝ × ℝ => 2 * E p.1 p.2 * V p.1 p.2)
    exact (continuous_const.mul hE').mul hV'
  have hd := xuPerturbed_integral_hasDerivAt (U₀ := U₀) g hg (fun t x => E t x^2)
    (fun t x => 2 * E t x * V t x) hEc2 hDc
    (fun t x => by
      have h := (hdE t x).pow 2
      convert h using 1
      norm_num [E,V]) q
  have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, E q x * V q x * (g x * evenAngularWeight U₀ q x) ∂volume) = 0 := by
    by_cases hn : n = 0
    · simp [V,hn]
    · let R : Polynomial ℝ := ∑ i ∈ Finset.range n, C (deriv (fun t => (P t).coeff i) q) * X^i
      have hr : R.natDegree < n := by
        apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn)
        apply natDegree_sum_le_of_forall_le
        intro i hi
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
      have heR (x : ℝ) : R.eval x = V q x := by simp [R,V,eval_finsetSum]
      simpa only [E,heR] using hO q R hr
  have hw := xuPerturbed_weight_integrable (U₀ := U₀) hg q
  have hVlog : Continuous (fun x => Real.log (evenAngularWeight U₀ 1 x)) :=
    (xuWeight_continuous (U₀ := U₀) 1).log (fun x => (xuWeight_pos (U₀ := U₀) 1 x).ne')
  have hEc : Continuous (E q) := hE'.comp (continuous_const.prodMk continuous_id)
  have hVc : Continuous (V q) := hV'.comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (fun x => E q x * V q x * (g x * evenAngularWeight U₀ q x))
      (Set.Ioo (-1 : ℝ) 1) volume := xuIntegrable_weighted (hEc.mul hVc) hw
  have hj : IntegrableOn (fun x => E q x^2 * Real.log (evenAngularWeight U₀ 1 x) *
      (g x * evenAngularWeight U₀ q x)) (Set.Ioo (-1 : ℝ) 1) volume :=
    xuIntegrable_weighted ((hEc.pow 2).mul hVlog) hw
  have he : (∫ x in Set.Ioo (-1 : ℝ) 1, (2 * E q x * V q x + E q x^2 * Real.log (evenAngularWeight U₀ 1 x)) *
        (g x * evenAngularWeight U₀ q x) ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, E q x^2 * Real.log (evenAngularWeight U₀ 1 x) *
        (g x * evenAngularWeight U₀ q x) ∂volume := by
    rw [show (fun x => (2 * E q x * V q x + E q x^2 * Real.log (evenAngularWeight U₀ 1 x)) *
          (g x * evenAngularWeight U₀ q x)) =
        fun x => 2 * (E q x * V q x * (g x * evenAngularWeight U₀ q x)) +
          E q x^2 * Real.log (evenAngularWeight U₀ 1 x) * (g x * evenAngularWeight U₀ q x) by
          ext x; ring, integral_add (hi.const_mul 2) hj, integral_const_mul, hz, mul_zero, zero_add]
  rw [he] at hd
  exact hd
open Polynomial in
private theorem xuJacobi_pearson (α δ : ℝ) (ha : -1 < α) (hd : -1 < δ)
    (P : Polynomial ℝ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
      ((1-x^2)*P.derivative.eval x + (δ-α-(α+δ+2)*x)*P.eval x) *
        ((1-x)^α * (1+x)^δ) ∂volume) = 0 := by
  let F (x : ℝ) := (1-x)^(α+1) * (1+x)^(δ+1) * P.eval x
  let f (x : ℝ) := ((1-x^2)*P.derivative.eval x + (δ-α-(α+δ+2)*x)*P.eval x) *
        ((1-x)^α * (1+x)^δ)
  have hF : Continuous F := by
    exact (((Real.continuous_rpow_const (by linarith : 0 ≤ α+1)).comp
      (continuous_const.sub continuous_id)).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ δ+1)).comp
      (continuous_const.add continuous_id))).mul P.continuous
  have hf (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt F (f x) x := by
    have h₁ : 0 < 1-x := by linarith [hx.2]
    have h₂ : 0 < 1+x := by linarith [hx.1]
    have hL := (Real.hasDerivAt_rpow_const (p := α+1) (Or.inl h₁.ne')).comp x
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    have hR := (Real.hasDerivAt_rpow_const (p := δ+1) (Or.inl h₂.ne')).comp x
      ((hasDerivAt_const x 1).add (hasDerivAt_id x))
    have h := (hL.mul hR).mul (P.hasDerivAt x)
    convert h using 1
    · rfl
    · simp only [F,f, Pi.mul_apply, Function.comp_apply, id_eq, Real.rpow_add_one h₁.ne', Real.rpow_add_one h₂.ne',
        show α+1-1 = α by ring, show δ+1-1 = δ by ring]
      ring
  have hi : IntegrableOn f (Set.Ioo (-1 : ℝ) 1) volume :=
    xuIntegrable_weighted (by fun_prop) (xuJacobi_base_integrable α δ ha hd)
  have hint : IntervalIntegrable f volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr hi
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hF.continuousOn hf hint
  have hplus : F 1 = 0 := by
    simp [F,Real.zero_rpow (by linarith : α+1 ≠ 0)]
  have hminus : F (-1) = 0 := by
    norm_num [F,Real.zero_rpow (by linarith : δ+1 ≠ 0)]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo,hplus,hminus,sub_zero] at h
  exact h

open Polynomial in
private theorem xuJacobi_green (α δ : ℝ) (ha : -1 < α) (hd : -1 < δ)
    (P R : Polynomial ℝ) :
    let L (A : Polynomial ℝ) := (1-X^2)*A.derivative.derivative +
      (C (δ-α)-C (α+δ+2)*X)*A.derivative
    (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * (L P).eval x * ((1-x)^α * (1+x)^δ) ∂volume) =
    ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * (L R).eval x * ((1-x)^α * (1+x)^δ) ∂volume := by
  intro L
  let g (x : ℝ) := (1-x)^α * (1+x)^δ
  have hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuJacobi_base_integrable α δ ha hd
  have h (A B : Polynomial ℝ) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x * (L B).eval x * g x ∂volume) =
      -(∫ x in Set.Ioo (-1 : ℝ) 1, A.derivative.eval x * (1-x^2)* B.derivative.eval x * g x ∂volume) := by
    have hz := xuJacobi_pearson α δ ha hd (A * B.derivative)
    have he : (fun x : ℝ => ((1-x^2)*(A*B.derivative).derivative.eval x +
        (δ-α-(α+δ+2)*x)*(A*B.derivative).eval x)*g x) =
      fun x => A.eval x*(L B).eval x*g x + A.derivative.eval x*(1-x^2)*B.derivative.eval x*g x := by
      ext x
      simp only [L, derivative_mul, eval_add,eval_sub,eval_mul,eval_one,eval_pow,eval_X,eval_C]
      ring
    change (∫ x in Set.Ioo (-1 : ℝ) 1, ((1-x^2)*(A*B.derivative).derivative.eval x +
        (δ-α-(α+δ+2)*x)*(A*B.derivative).eval x)*g x ∂volume) = 0 at hz
    rw [he, integral_add (xuIntegrable_weighted (by fun_prop) hg) (xuIntegrable_weighted (by fun_prop) hg)] at hz
    linarith
  change (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*(L P).eval x*g x ∂volume) =
    ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x*(L R).eval x*g x ∂volume
  rw [h R P,h P R]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [] with x
  ring

open Polynomial in
private theorem xuJacobi_operator_coeff (α δ : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    ((1-X^2)*P.derivative.derivative + (C (δ-α)-C (α+δ+2)*X)*P.derivative).coeff k =
      ((k:ℝ)+1)*((k:ℝ)+2)*P.coeff (k+2) +
        (δ-α)*((k:ℝ)+1)*P.coeff (k+1) -
        (k:ℝ)*((k:ℝ)+α+δ+1)*P.coeff k := by
  simp only [sub_mul,one_mul, mul_assoc, coeff_add,coeff_sub,coeff_C_mul]
  rcases k with _|k
  · simp [coeff_derivative, coeff_X_pow_mul']
    ring
  · rcases k with _|k
    · simp [coeff_derivative, coeff_X_pow_mul', coeff_X_mul]
      ring
    · rw [coeff_X_pow_mul', ite_eq_left (by omega), coeff_X_mul]
      rw [show k+1+1-2 = k by omega]
      simp only [coeff_derivative, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.reduceAdd]
      ring

open Polynomial in
private theorem xuJacobi_operator_degree (α δ : ℝ) (P : Polynomial ℝ) :
    ((1-X^2)*P.derivative.derivative + (C (δ-α)-C (α+δ+2)*X)*P.derivative).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [xuJacobi_operator_coeff, coeff_eq_zero_of_natDegree_lt hk,
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+1),
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+2)]
  ring

open Polynomial in
private theorem xuJacobi_equation (α δ : ℝ) (ha : -1 < α) (hd : -1 < δ)
    (n : ℕ) (P : Polynomial ℝ)
    (hP : xuMonicOrthogonal (fun x : ℝ => (1-x)^α * (1+x)^δ) n P) :
    (1-X^2)*P.derivative.derivative + (C (δ-α)-C (α+δ+2)*X)*P.derivative =
      C (-(n:ℝ)*((n:ℝ)+α+δ+1))*P := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_monic_natDegree_zero hP.1 hP.2.1]
    simp
  let L (R : Polynomial ℝ) := (1-X^2)*R.derivative.derivative +
    (C (δ-α)-C (α+δ+2)*X)*R.derivative
  let ev : ℝ := (n:ℝ)*((n:ℝ)+α+δ+1)
  let S := L P + C ev * P
  have hPn := hP.2.1
  have hs : S.natDegree < n := by
    apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    change n - 1 < k at hk
    have hkn : n ≤ k := by omega
    change (L P + C ev * P).coeff k = 0
    rw [coeff_add,coeff_C_mul]
    change ((1-X^2)*P.derivative.derivative + (C (δ-α)-C (α+δ+2)*X)*P.derivative).coeff k + ev * P.coeff k = 0
    rw [xuJacobi_operator_coeff,
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+1),
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+2)]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · dsimp [ev]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
      ring
  let g (x : ℝ) := (1-x)^α * (1+x)^δ
  have hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuJacobi_base_integrable α δ ha hd
  have hgc : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := by
    have h₁ : ContinuousOn (fun x : ℝ => (1-x)^α) (Set.Ioo (-1) 1) := by
      intro x hx
      exact ((Real.continuousAt_rpow_const (1-x) α (.inl (by linarith [hx.2]))).comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have h₂ : ContinuousOn (fun x : ℝ => (1+x)^δ) (Set.Ioo (-1) 1) := by
      intro x hx
      exact ((Real.continuousAt_rpow_const (1+x) δ (.inl (by linarith [hx.1]))).comp
        (continuous_const.add continuous_id).continuousAt).continuousWithinAt
    exact h₁.mul h₂
  have hgp (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < g x :=
    mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _) (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
  have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2*g x ∂volume) = 0 := by
    have hi : IntegrableOn (fun x => S.eval x*(L P).eval x*g x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted (S.continuous.mul (L P).continuous) hg
    have hj : IntegrableOn (fun x => P.eval x*S.eval x*g x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted (P.continuous.mul S.continuous) hg
    rw [show (fun x => S.eval x^2*g x) = fun x =>
      S.eval x*(L P).eval x*g x + ev*(P.eval x*S.eval x*g x) by
        ext x; simp only [S,eval_add,eval_mul,eval_C]; ring,
      integral_add hi (hj.const_mul ev), integral_const_mul,
      xuOrthogonal_lower hP.2.2 S hs,mul_zero,add_zero]
    have h := xuJacobi_green α δ ha hd P S
    change (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x*(L P).eval x*g x ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x*(L S).eval x*g x ∂volume at h
    rw [h]
    exact xuOrthogonal_lower hP.2.2 (L S) ((xuJacobi_operator_degree α δ S).trans_lt hs)
  have hzero : S = 0 := by
    by_contra hne
    have hpos := xuMonic_norm_pos hg hgc hgp S hne
    linarith
  have hL := add_eq_zero_iff_eq_neg.mp hzero
  change L P = -(C ev * P) at hL
  simpa only [L, ev, neg_mul, C_neg] using hL

open Polynomial in
private theorem xuJacobi_second_coeff (α δ : ℝ) (ha : -(1/2 : ℝ) ≤ α)
    (hd : -(1/2 : ℝ) ≤ δ) (n : ℕ) (hn : 1 ≤ n) (P : Polynomial ℝ)
    (hP : xuMonicOrthogonal (fun x : ℝ => (1-x)^α * (1+x)^δ) n P) :
    P.coeff (n-1) = (n:ℝ)*(α-δ)/(2*(n:ℝ)+α+δ) := by
  have he := congrArg (fun T : Polynomial ℝ => T.coeff (n-1))
    (xuJacobi_equation α δ (by linarith) (by linarith) n P hP)
  rw [xuJacobi_operator_coeff, coeff_C_mul] at he
  have hdeg := hP.2.1
  have htop : P.coeff n = 1 := by rw [← hdeg,coeff_natDegree,hP.1]
  rw [show n-1+1 = n by omega, show n-1+2 = n+1 by omega, htop,
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n+1), Nat.cast_sub hn, Nat.cast_one] at he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2*(n:ℝ)+α+δ := by linarith
  apply (eq_div_iff hden.ne').mpr
  linear_combination he

open Polynomial in
private theorem xuJacobi_third_coeff (α δ : ℝ) (ha : -(1/2 : ℝ) ≤ α)
    (hd : -(1/2 : ℝ) ≤ δ) (n : ℕ) (hn : 2 ≤ n) (P : Polynomial ℝ)
    (hP : xuMonicOrthogonal (fun x : ℝ => (1-x)^α * (1+x)^δ) n P) :
    P.coeff (n-2) =
      (((n:ℝ)-1)*(α-δ)*P.coeff (n-1) - (n:ℝ)*((n:ℝ)-1)) /
        (2*(2*(n:ℝ)+α+δ-1)) := by
  have he := congrArg (fun T : Polynomial ℝ => T.coeff (n-2))
    (xuJacobi_equation α δ (by linarith) (by linarith) n P hP)
  rw [xuJacobi_operator_coeff, coeff_C_mul] at he
  have htop : P.coeff n = 1 := by rw [← hP.2.1,coeff_natDegree,hP.1]
  rw [show n-2+1 = n-1 by omega, show n-2+2 = n by omega, htop,
    Nat.cast_sub hn, Nat.cast_ofNat] at he
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2*(2*(n:ℝ)+α+δ-1) := by linarith
  apply (eq_div_iff hden.ne').mpr
  linear_combination he
open Polynomial in
private theorem xuOrthogonal_expansion (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (S : ℕ → Polynomial ℝ) (hS : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (R : Polynomial ℝ) (N : ℕ) (hR : R.natDegree ≤ N) :
    R = ∑ l ∈ Finset.range (N+1), C (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*(S l).eval x*w x ∂volume)*S l := by
  classical
  obtain ⟨c,hc⟩ := xuFinite_polynomial_expansion S hS N R hR
  have he (l : Fin (N+1)) : (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*(S l).eval x*w x ∂volume) = c l := by
    rw [hc]; simp only [eval_finsetSum,eval_mul,eval_C]
    simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ (fun k _ => xuIntegrable_weighted (by fun_prop) hw)]
    have h (k : Fin (N+1)) : (∫ x in Set.Ioo (-1 : ℝ) 1, c k*(S k).eval x*(S l).eval x*w x ∂volume) =
        c k*(if k=l then 1 else 0) := by
      rw [show (fun x => c k*(S k).eval x*(S l).eval x*w x) =
        fun x => c k*((S k).eval x*(S l).eval x*w x) from funext (fun x => by ring),integral_const_mul,horth]
      simp only [Fin.val_inj]
    simp_rw [h]; rw [Finset.sum_eq_single l]
    · simp
    · intro k hk hkl
      simp [hkl]
    · simp
  rw [← Fin.sum_univ_eq_sum_range]
  conv_lhs => rw [hc]
  apply Finset.sum_congr rfl; intro l hl
  rw [he]



open Polynomial in
private theorem xuWeighted_normalized_recurrence (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (S : ℕ → Polynomial ℝ) (hS : ∀ n, (S n).natDegree = n ∧ 0 < (S n).leadingCoeff)
    (hO : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0) :
    let a : ℕ → ℝ := fun n => if n = 0 then 0 else
      ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S (n-1)).eval x*(S n).eval x*w x ∂volume
    let b (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S n).eval x^2*w x ∂volume
    (∀ n, X*S (n+1) = C (a (n+1))*S n + C (b (n+1))*S (n+1) + C (a (n+2))*S (n+2)) ∧
    X*S 0 = C (b 0)*S 0 + C (a 1)*S 1 ∧
    ∀ n, a (n+1) = (S n).leadingCoeff / (S (n+1)).leadingCoeff := by
  intro a b
  have hne (n : ℕ) : S n ≠ 0 := leadingCoeff_ne_zero.mp (hS n).2.ne'
  have h (n : ℕ) := xuOrthogonal_expansion w hw S (fun n => ⟨(hS n).1,hne n⟩) hO (X*S n) (n+1)
    (by rw [natDegree_mul X_ne_zero (hne n),natDegree_X,(hS n).1]; omega)
  have hzero (n l : ℕ) (hl : l+1 < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (X*S n).eval x*(S l).eval x*w x ∂volume) = 0 := by
    have hz := xuOrthonormal_lower hw S (fun n => ⟨(hS n).1,hne n⟩) hO n (X*S l)
      (by rw [natDegree_mul X_ne_zero (hne l),natDegree_X,(hS l).1]; omega)
    rw [← hz]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [eval_mul,eval_X]
    ring
  have hDiag (n : ℕ) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (X*S n).eval x*(S n).eval x*w x ∂volume) = b n := by
    congr 1
    ext x
    simp only [eval_mul,eval_X,b]
    ring
  have hUp (n : ℕ) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (X*S n).eval x*(S (n+1)).eval x*w x ∂volume) = a (n+1) := by
    simp [a,eval_mul,eval_X]
  have hDown (n : ℕ) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (X*S (n+1)).eval x*(S n).eval x*w x ∂volume) = a (n+1) := by
    rw [← hUp n]
    congr 1
    ext x
    simp only [eval_mul,eval_X]
    ring
  have hrec (n : ℕ) : X*S (n+1) = C (a (n+1))*S n + C (b (n+1))*S (n+1) + C (a (n+2))*S (n+2) := by
    have hh := h (n+1)
    repeat rw [Finset.sum_range_succ] at hh

    have hz : (∑ l ∈ Finset.range n, C (∫ x in Set.Ioo (-1 : ℝ) 1,
        (X*S (n+1)).eval x*(S l).eval x*w x ∂volume)*S l) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [hzero (n+1) l (by simpa using Finset.mem_range.mp hl), C_0, zero_mul]
    rw [hz,zero_add,hDown,hDiag,hUp] at hh
    exact hh
  have hrec0 : X*S 0 = C (b 0)*S 0 + C (a 1)*S 1 := by
    have hh := h 0
    simp only [Nat.zero_add, Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hDiag,hUp] at hh
    exact hh
  refine ⟨hrec,hrec0,?_⟩
  intro n
  have hcoeff (k : ℕ) : (S k).coeff k = (S k).leadingCoeff := by
    simpa only [(hS k).1] using (coeff_natDegree (p := S k))
  apply (eq_div_iff (hS (n+1)).2.ne').mpr
  cases n with
  | zero =>
    have he := congrArg (fun P : Polynomial ℝ => P.coeff 1) hrec0
    have hz : (S 0).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [(hS 0).1]; omega)
    rw [coeff_X_mul,coeff_add,coeff_C_mul,coeff_C_mul,
      hz,mul_zero,zero_add,hcoeff 0,hcoeff 1] at he
    exact he.symm
  | succ n =>
    have he := congrArg (fun P : Polynomial ℝ => P.coeff (n+2)) (hrec n)
    have hz₁ : (S n).coeff (n+2) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [(hS n).1]; omega)
    have hz₂ : (S (n+1)).coeff (n+2) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [(hS (n+1)).1]; omega)
    rw [coeff_X_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      hz₁,hz₂,mul_zero,mul_zero,zero_add,zero_add,hcoeff (n+1),hcoeff (n+2)] at he
    exact he.symm

private theorem xuLog_rate_next (n : ℕ) (hn : 1 ≤ n) :
    (1+Real.log ((n:ℝ)+1))/((n:ℝ)+1)^3 ≤ 2*((1+Real.log (n:ℝ))/(n:ℝ)^3) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hlog := Real.log_nonneg hn'
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have h := Real.strictMonoOn_log.monotoneOn (show (n:ℝ)+1 ∈ Set.Ioi 0 by simpa using (by positivity : 0 < (n:ℝ)+1))
    (show 2*(n:ℝ) ∈ Set.Ioi 0 by simpa using (by positivity : 0 < 2*(n:ℝ))) (by linarith)
  rw [Real.log_mul (by norm_num) hn0.ne'] at h
  calc
    _ ≤ (2*(1+Real.log (n:ℝ)))/((n:ℝ)+1)^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ _ := by
      rw [mul_div_assoc]
      gcongr <;> linarith

open Polynomial in
private theorem xuJacobi_recurrence_formula (α δ : ℝ) (ha : -(1/2 : ℝ) ≤ α)
    (hd : -(1/2 : ℝ) ≤ δ)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, xuMonicOrthogonal (fun x : ℝ => (1-x)^α * (1+x)^δ) n (P n))
    (a b : ℕ → ℝ)
    (hrec : ∀ n, X*P (n+1) = P (n+2) + C (b (n+1))*P (n+1) + C (a (n+1)^2)*P n) :
    (∀ n, 1 ≤ n →
      b n = -(α+δ)*(α-δ)/((2*(n:ℝ)+α+δ)*(2*(n:ℝ)+α+δ+2))) ∧
    (∀ n, 2 ≤ n → a n^2 - 1/4 =
      ((2*(n:ℝ)+α+δ)^2*(1-(α+δ)^2-(α-δ)^2)+(α+δ)^2*(α-δ)^2) /
        (4*(2*(n:ℝ)+α+δ)^2*((2*(n:ℝ)+α+δ)^2-1))) := by
  have top (n : ℕ) : (P n).coeff n = 1 := by
    have h := coeff_natDegree (p := P n)
    rw [(hP n).2.1] at h
    exact h.trans (hP n).1
  have z (i j : ℕ) (hij : i < j) : (P i).coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [(hP i).2.1]; exact hij)
  have hA (n : ℕ) (hn : 1 ≤ n) := xuJacobi_second_coeff α δ ha hd n hn (P n) (hP n)
  have hB (n : ℕ) (hn : 2 ≤ n) := xuJacobi_third_coeff α δ ha hd n hn (P n) (hP n)
  have hb (n : ℕ) : b (n+1) = (P (n+1)).coeff n - (P (n+2)).coeff (n+1) := by
    have h := congrArg (fun R : Polynomial ℝ => R.coeff (n+1)) (hrec n)
    rw [coeff_X_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,top,z n (n+1) (by omega),mul_zero,mul_one,add_zero] at h
    linarith
  have hb' (n : ℕ) (hn : 1 ≤ n) :
      b n = -(α+δ)*(α-δ)/((2*(n:ℝ)+α+δ)*(2*(n:ℝ)+α+δ+2)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h₁ := hA (k+1) (by omega)
    have h₂ := hA (k+2) (by omega)
    rw [show k+1-1 = k by omega] at h₁
    rw [show k+2-1 = k+1 by omega] at h₂
    rw [hb k,h₁,h₂]
    push_cast
    have hk : (0:ℝ) ≤ k := by positivity
    field_simp (discharger := linarith)
    <;> ring
  refine ⟨hb',?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk1 : 1 ≤ k := by omega
  have h := congrArg (fun R : Polynomial ℝ => R.coeff k) (hrec k)
  have hcoeff : (X*P (k+1)).coeff k = (P (k+1)).coeff (k-1) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [coeff_X_mul]
  rw [hcoeff,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,top] at h
  have hrecA : a (k+1)^2 =
      (P (k+1)).coeff (k-1) - (P (k+2)).coeff k -
        b (k+1)*(P (k+1)).coeff k := by linarith
  rw [hrecA]
  have h₁ := hB (k+1) (by omega)
  have h₂ := hB (k+2) (by omega)
  have h₃ := hA (k+1) (by omega)
  have h₄ := hA (k+2) (by omega)
  rw [show k+1-2 = k-1 by omega,show k+1-1 = k by omega] at h₁
  rw [show k+2-2 = k by omega,show k+2-1 = k+1 by omega] at h₂
  rw [show k+1-1 = k by omega] at h₃
  rw [show k+2-1 = k+1 by omega] at h₄
  rw [h₁,h₂,hb' (k+1) (by omega),h₃,h₄]
  push_cast
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hD : 0 < (2*((k:ℝ)+1)+α+δ)^2-1 := by
    have hS : 1 < 2*((k:ℝ)+1)+α+δ := by linarith
    nlinarith [mul_pos (sub_pos.mpr hS) (show 0 < 2*((k:ℝ)+1)+α+δ+1 by linarith)]
  field_simp (discharger := first | positivity | linarith | nlinarith) <;> ring
private theorem xuStability_from_flow (a b : ℝ → ℕ → ℝ) (H : ℝ → ℕ → ℕ → ℝ) (q₀ C K : ℝ)
    (hq₀ : 0 < q₀) (hC : 0 < C) (hK : 0 ≤ K)
    (ha : ∀ q n, |q| ≤ q₀ → 1 ≤ n → 0 ≤ a q n ∧ a q n ≤ 1)
    (hH : ∀ q i j, |q| ≤ q₀ → |H q i j| ≤ C)
    (hshift : ∀ q i j, |q| ≤ q₀ → i ≤ j →
      |H q (i+1) (j+1)-H q i j| ≤ C*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+1)^2))
    (hinit : ∀ n, 1 ≤ n → |a 0 (n+1)-a 0 n| ≤ K/(n:ℝ)^3)
    (hda : ∀ q n, HasDerivAt (fun t => a t (n+1)) (a q (n+1)*(H q (n+1) (n+1)-H q n n)/2) q)
    (hdb : ∀ q n, HasDerivAt (fun t => b t (n+1))
      (a q (n+2)*H q (n+1) (n+2)-a q (n+1)*H q n (n+1)) q) :
    ∃ D : ℝ, 0 < D ∧ ∀ q n, |q| ≤ q₀ → 2 ≤ n →
      |a q n-a 0 n| ≤ D*|q| *Real.log (n:ℝ)/(n:ℝ)^3 ∧
      |b q n-b 0 n| ≤ D*|q| *Real.log (n:ℝ)/(n:ℝ)^3 := by
  let r (n : ℕ) := (1+Real.log (n:ℝ))/(n:ℝ)^3
  have hr (n : ℕ) (hn : 1 ≤ n) : 0 ≤ r n := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith [Real.log_nonneg hn']) (by positivity)
  have hr' (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hA (q : ℝ) (n : ℕ) (hq : |q| ≤ q₀) (hn : 1 ≤ n) :
      |a q n-a 0 n| ≤ C*r n*|q| := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hbound (x : ℝ) (hx : x ∈ Set.Icc (-q₀) q₀) :
        ‖a x (m+1)*(H x (m+1) (m+1)-H x m m)/2‖ ≤ C*r (m+1) := by
      have hx' := abs_le.mpr hx
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (ha x (m+1) hx' (by omega)).1, abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hh := hshift x m m hx' le_rfl
      have hh' : |H x (m+1) (m+1)-H x m m| ≤ C*r (m+1) := by
        simpa only [r,Nat.cast_succ,pow_succ,mul_assoc,mul_comm,mul_left_comm,mul_div_assoc] using hh
      calc
        _ ≤ 1* (C*r (m+1))/2 := by gcongr; exact (ha x (m+1) hx' (by omega)).2
        _ ≤ _ := by nlinarith [mul_nonneg hC.le (hr (m+1) (by omega))]
    have h := (convex_Icc (-q₀) q₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hda x m).hasDerivWithinAt) hbound
      (show (0:ℝ) ∈ Set.Icc (-q₀) q₀ from ⟨by linarith,hq₀.le⟩) (abs_le.mp hq)
    simpa only [Real.norm_eq_abs,sub_zero] using h
  let B := K+3*C*q₀
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hinc (q : ℝ) (n : ℕ) (hq : |q| ≤ q₀) (hn : 1 ≤ n) :
      |a q (n+1)-a q n| ≤ B*r n := by
    have hb1 := hA q (n+1) hq (by omega)
    have hb2 := hA q n hq hn
    have hrn : r (n+1) ≤ 2*r n := by simpa only [r,Nat.cast_succ] using xuLog_rate_next n hn
    have hbase : K/(n:ℝ)^3 ≤ K*r n := by
      dsimp [r]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg hK (hr' n hn)]
    calc
      |a q (n+1)-a q n| =
          |(a q (n+1)-a 0 (n+1))+(a 0 (n+1)-a 0 n)+(a 0 n-a q n)| := by congr 1; ring
      _ ≤ |a q (n+1)-a 0 (n+1)| +|a 0 (n+1)-a 0 n| +|a 0 n-a q n| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C*r (n+1)*|q| +K*r n+C*r n*|q| := by
        rw [abs_sub_comm (a 0 n) (a q n)]
        exact add_le_add (add_le_add hb1 ((hinit n hn).trans hbase)) hb2
      _ ≤ C*(2*r n)*q₀+K*r n+C*r n*q₀ := by gcongr
      _ = _ := by dsimp [B]; ring
  have hbb (q : ℝ) (n : ℕ) (hq : |q| ≤ q₀) (hn : 1 ≤ n) :
      |b q n-b 0 n| ≤ (B*C+C)*r n*|q| := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hbound (x : ℝ) (hx : x ∈ Set.Icc (-q₀) q₀) :
        ‖a x (m+2)*H x (m+1) (m+2)-a x (m+1)*H x m (m+1)‖ ≤ (B*C+C)*r (m+1) := by
      have hx' := abs_le.mpr hx
      rw [Real.norm_eq_abs,show a x (m+2)*H x (m+1) (m+2)-a x (m+1)*H x m (m+1) =
        (a x (m+2)-a x (m+1))*H x (m+1) (m+2)+a x (m+1)*(H x (m+1) (m+2)-H x m (m+1)) by ring]
      have hs := hshift x m (m+1) hx' (by omega)
      have hs' : |H x (m+1) (m+2)-H x m (m+1)| ≤ C*r (m+1) := by
        apply hs.trans
        dsimp [r]
        push_cast
        have hm : (0:ℝ) ≤ m := by positivity
        have hh : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg (by linarith)
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [pow_succ ((m:ℝ)+1) 2, mul_comm (((m:ℝ)+1)^2)]
        gcongr <;> linarith
      calc
        _ ≤ |(a x (m+2)-a x (m+1))*H x (m+1) (m+2)| +
            |a x (m+1)*(H x (m+1) (m+2)-H x m (m+1))| := abs_add_le _ _
        _ = |a x (m+2)-a x (m+1)| *|H x (m+1) (m+2)| +
            a x (m+1)*|H x (m+1) (m+2)-H x m (m+1)| := by
          rw [abs_mul,abs_mul,abs_of_nonneg (ha x (m+1) hx' (by omega)).1]
        _ ≤ (B*r (m+1))*C+1*(C*r (m+1)) := by
          gcongr
          · exact hinc x (m+1) hx' (by omega)
          · exact hH x (m+1) (m+2) hx'
          · exact (ha x (m+1) hx' (by omega)).2
        _ = _ := by ring
    have h := (convex_Icc (-q₀) q₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hdb x m).hasDerivWithinAt) hbound
      (show (0:ℝ) ∈ Set.Icc (-q₀) q₀ from ⟨by linarith,hq₀.le⟩) (abs_le.mp hq)
    simpa only [Real.norm_eq_abs,sub_zero] using h
  let E := B*C+C+C+1
  have hE : 0 < E := by dsimp [E]; positivity
  let L := 1+(Real.log 2)⁻¹
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨E*L,mul_pos hE hL,?_⟩
  intro q n hq hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlogn := Real.strictMonoOn_log.monotoneOn (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (n:ℝ) ∈ Set.Ioi 0 by simpa using (by linarith : (0:ℝ)<n)) hn2
  have hlog : 1+Real.log (n:ℝ) ≤ L*Real.log (n:ℝ) := by
    have hh : (1:ℝ) ≤ Real.log (n:ℝ)/Real.log 2 := (le_div_iff₀ hl).2 (by simpa using hlogn)
    dsimp [L]
    rw [add_mul,one_mul,← div_eq_inv_mul]
    linarith
  have hcompare : E*r n*|q| ≤ E*L*|q| *Real.log (n:ℝ)/(n:ℝ)^3 := by
    calc
      _ ≤ E*(L*Real.log (n:ℝ)/(n:ℝ)^3)*|q| := by
        dsimp [r]
        gcongr
      _ = _ := by ring
  constructor
  · apply (hA q n hq hn1).trans
    apply le_trans _ hcompare
    have hcE : C ≤ E := by dsimp [E]; nlinarith [mul_nonneg hB hC.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcE (hr n hn1)) (abs_nonneg _)
  · apply (hbb q n hq hn1).trans
    apply le_trans _ hcompare
    have hcE : B*C+C ≤ E := by dsimp [E]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcE (hr n hn1)) (abs_nonneg _)

open Polynomial in
private theorem xuMonic_recurrence_from_normalized (P S : ℕ → Polynomial ℝ)
    (c a b : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hP : ∀ n, (P n).Monic)
    (hS : ∀ n, S n = C (c n)*P n)
    (ha : ∀ n, a (n+1) = (S n).leadingCoeff/(S (n+1)).leadingCoeff)
    (hrec : ∀ n, X*S (n+1) = C (a (n+1))*S n + C (b (n+1))*S (n+1) + C (a (n+2))*S (n+2)) :
    ∀ n, X*P (n+1) = P (n+2)+C (b (n+1))*P (n+1)+C (a (n+1)^2)*P n := by
  have hl (n : ℕ) : (S n).leadingCoeff = c n := by rw [hS,leadingCoeff_mul,leadingCoeff_C,hP,mul_one]
  have hr (n : ℕ) : a (n+1) = c n/c (n+1) := by rw [ha,hl,hl]
  intro n
  apply Polynomial.funext
  intro x
  have h := congrArg (eval x) (hrec n)
  simp only [hS,eval_mul,eval_add,eval_X,eval_C] at h ⊢
  rw [hr n,hr (n+1)] at h
  rw [hr n]
  field_simp [(hc n).ne',(hc (n+1)).ne',(hc (n+2)).ne'] at h ⊢
  linear_combination h

private theorem xuWeighted_growth (A p u : ℕ → ℝ) (z : ℝ)
    (hz : 0 < z) (hA : ∀ n, 0 < A n) (hp : ∀ n, 0 < p n)
    (hu0 : 0 < u 0)
    (hrec0 : A 0*(u 1-u 0) = z*p 0*u 0)
    (hrec : ∀ n, A (n+1)*(u (n+2)-u (n+1)) =
      A n*(u (n+1)-u n)+z*p (n+1)*u (n+1)) :
    (∀ n, 0 < u n) ∧ Monotone u ∧
      ∀ l, A l*(u (l+1)-u l) = z*∑ j ∈ Finset.range (l+1), p j*u j := by
  have h (n : ℕ) : 0 < u n ∧ 0 < A n*(u (n+1)-u n) := by
    induction n with
    | zero =>
      refine ⟨hu0,?_⟩
      rw [hrec0]
      exact mul_pos (mul_pos hz (hp 0)) hu0
    | succ n ih =>
      have hinc : 0 < u (n+1)-u n := pos_of_mul_pos_right ih.2 (hA n).le
      have hpos : 0 < u (n+1) := by linarith [ih.1]
      refine ⟨hpos,?_⟩
      rw [hrec]
      exact add_pos ih.2 (mul_pos (mul_pos hz (hp (n+1))) hpos)
  refine ⟨fun n => (h n).1, monotone_nat_of_le_succ (fun n => ?_),?_⟩
  · exact sub_nonneg.mp (pos_of_mul_pos_right (h n).2 (hA n).le).le
  · intro l
    induction l with
    | zero => simpa [mul_assoc] using hrec0
    | succ l ih =>
      rw [hrec,ih]
      conv_rhs => rw [Finset.sum_range_succ]
      ring

private theorem xuWeighted_growth_block (A p u : ℕ → ℝ) (z c : ℝ)
    (hz : 0 < z) (hc : 0 < c)
    (hA : ∀ n, 0 < A n) (hp : ∀ n, 0 ≤ p n)
    (hu : ∀ n, 0 < u n) (hm : Monotone u)
    (hrec : ∀ l, A l*(u (l+1)-u l) = z*∑ j ∈ Finset.range (l+1), p j*u j)
    (hsum : ∀ n l : ℕ, n ≤ l → c*(l+1-n:ℕ)*A l ≤ ∑ j ∈ Finset.Ico n (l+1), p j) :
    ∀ n N : ℕ, (1+z*c*(N:ℝ)*((N:ℝ)+1)/2)*u n ≤ u (n+N) := by
  have hstep (n l : ℕ) (hnl : n ≤ l) :
      z*c*(l+1-n:ℕ)*u n ≤ u (l+1)-u l := by
    apply (le_of_mul_le_mul_left _ (hA l))
    rw [hrec]
    calc
      A l*(z*c*(l+1-n:ℕ)*u n) = z*(c*(l+1-n:ℕ)*A l)*u n := by ring
      _ ≤ z*(∑ j ∈ Finset.Ico n (l+1), p j)*u n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum n l hnl) hz.le) (hu n).le
      _ ≤ z*∑ j ∈ Finset.Ico n (l+1), p j*u j := by
        rw [mul_assoc, Finset.sum_mul]
        apply mul_le_mul_of_nonneg_left _ hz.le
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hm (Finset.mem_Ico.mp hj).1) (hp j)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hz.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (by intro j hj; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          (fun j _ _ => mul_nonneg (hp j) (hu j).le)
  intro n N
  induction N with
  | zero => simp
  | succ N ih =>
    have h := hstep n (n+N) (by omega)
    rw [show n+N+1-n = N+1 by omega] at h
    push_cast at h ⊢
    have hh : u (n+N)+z*c*((N:ℝ)+1)*u n ≤ u (n+(N+1)) := by
      rw [← Nat.add_assoc]
      linarith
    calc
      _ = (1+z*c*(N:ℝ)*((N:ℝ)+1)/2)*u n + z*c*((N:ℝ)+1)*u n := by ring
      _ ≤ _ := (add_le_add ih le_rfl).trans hh

private theorem xuResolvent_diagonal_from_growth (A p u rho : ℕ → ℝ) (c : ℝ) (N : ℕ) (B : ℝ)
    (hc : 0 < c) (hN : 0 < N) (hB : 0 < B)
    (hA : ∀ n, 0 < A n) (hp : ∀ n, 0 < p n) (hu : ∀ n, 0 < u n)
    (hm : Monotone u)
    (hgrowth : ∀ n, (1+c)*u n ≤ u (n+N))
    (hcomp : ∀ n k, n ≤ k → p n ≤ B*A k)
    (hdelta : ∀ k, rho k-rho (k+1) = 1/(A k*u k*u (k+1)))
    (hlim : Filter.Tendsto rho Filter.atTop (nhds 0)) :
    ∀ n, p n*u n^2*rho n ≤ B*(N:ℝ)/(1-(1+c)^(-2 : ℤ)) := by
  intro n
  let r : ℝ := (1+c)^(-2 : ℤ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [zpow_neg, zpow_ofNat]
    apply inv_lt_one_of_one_lt₀
    nlinarith
  have hG (k : ℕ) : (1+c)^k*u n ≤ u (n+k*N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← add_assoc,pow_succ']
      calc
        _ = (1+c)*((1+c)^k*u n) := by ring
        _ ≤ (1+c)*u (n+k*N) := by gcongr
        _ ≤ _ := hgrowth _
  have hstep (k j : ℕ) :
      p n*u n^2 * (rho (n+k*N+j)-rho (n+k*N+j+1)) ≤ B*r^k := by
    rw [hdelta]
    have hkn : n ≤ n+k*N+j := by omega
    have hu₁ := (hG k).trans (hm (show n+k*N ≤ n+k*N+j by omega))
    have hu₂ := (hG k).trans (hm (show n+k*N ≤ n+k*N+j+1 by omega))
    have hp' := hcomp n (n+k*N+j) hkn
    have hd : 0 < A (n+k*N+j)*u (n+k*N+j)*u (n+k*N+j+1) :=
      mul_pos (mul_pos (hA _) (hu _)) (hu _)
    have hc' : 0 < (1+c)^k*u n := mul_pos (by positivity) (hu n)
    rw [mul_one_div]
    apply (div_le_iff₀ hd).2
    have he : r^k*((1+c)^k*u n)*((1+c)^k*u n) = u n^2 := by
      dsimp [r]
      rw [zpow_neg, zpow_ofNat, inv_pow, pow_right_comm]
      field_simp (discharger := positivity) <;> ring
    calc
      p n*u n^2 ≤ B*A (n+k*N+j)*u n^2 := by gcongr
      _ = B*r^k*(A (n+k*N+j)*((1+c)^k*u n)*((1+c)^k*u n)) := by
        rw [← he]
        ring
      _ ≤ _ := by
        gcongr <;> first | exact (hA _).le | exact (mul_pos (hA _) (hu _)).le
  have hblock (k j : ℕ) : p n*u n^2 * (rho (n+k*N)-rho (n+k*N+j)) ≤ B*r^k*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show rho (n+k*N)-rho (n+k*N+(j+1)) =
        (rho (n+k*N)-rho (n+k*N+j))+(rho (n+k*N+j)-rho (n+k*N+j+1)) by ring_nf,
        mul_add]
      push_cast
      have hh := hstep k j
      linarith
  have htel (k : ℕ) : p n*u n^2*(rho n-rho (n+k*N)) ≤ B*N * ((1-r^k)/(1-r)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← add_assoc,show rho n-rho (n+k*N+N) =
        (rho n-rho (n+k*N))+(rho (n+k*N)-rho (n+k*N+N)) by ring,mul_add]
      have hb := hblock k N
      apply (add_le_add ih hb).trans
      rw [pow_succ]
      field_simp [sub_ne_zero.mpr hr1.ne']
      ring_nf
      exact le_rfl
  have htel' (k : ℕ) : p n*u n^2*(rho n-rho (n+k*N)) ≤ B*N/(1-r) := by
    apply (htel k).trans
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hrk : 0 ≤ r^k := by positivity
    nlinarith [mul_nonneg (show 0 ≤ B*(N:ℝ) by positivity) hrk]
  have hk : Filter.Tendsto (fun k : ℕ => n+k*N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun m => ⟨m,fun k hk => by
      have hm' : k ≤ k*N := Nat.le_mul_of_pos_right k hN
      omega⟩)
  have hlim' := hlim.comp hk
  have hlim'' : Filter.Tendsto (fun k : ℕ => p n*u n^2*(rho n-rho (n+k*N))) Filter.atTop
      (nhds (p n*u n^2*rho n)) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim'))
  exact le_of_tendsto' hlim'' htel'

open Polynomial in
private theorem xuMonic_recurrence_zero (P S : ℕ → Polynomial ℝ)
    (c : ℕ → ℝ) (a b : ℝ) (hc : ∀ n, 0 < c n)
    (hS : ∀ n, S n = C (c n)*P n) (ha : a = c 0/c 1)
    (hrec : X*S 0 = C b*S 0+C a*S 1) :
    X*P 0 = P 1+C b*P 0 := by
  apply Polynomial.funext
  intro x
  have h := congrArg (eval x) hrec
  simp only [hS,eval_mul,eval_add,eval_X,eval_C] at h ⊢
  rw [ha] at h
  field_simp [(hc 0).ne',(hc 1).ne'] at h
  linear_combination h

private theorem xuJacobi_reciprocal_bounds (s : ℝ) (hs : -2 ≤ s) (n : ℕ) (hn : 2 ≤ n) :
    |1/(2*(n:ℝ)+s)| ≤ 1/(n:ℝ) ∧
    |1/(2*((n:ℝ)+1)+s)-1/(2*(n:ℝ)+s)| ≤ 2/(n:ℝ)^2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hden : 0 < 2*(n:ℝ)+s := by linarith
  have hden' : 0 < 2*((n:ℝ)+1)+s := by linarith
  constructor
  · rw [abs_of_pos (one_div_pos.mpr hden)]
    exact one_div_le_one_div_of_le hn0 (by linarith)
  · have he : 1/(2*((n:ℝ)+1)+s)-1/(2*(n:ℝ)+s) =
        -2/((2*((n:ℝ)+1)+s)*(2*(n:ℝ)+s)) := by
      field_simp [hden.ne',hden'.ne']
      ring
    rw [he, abs_div, abs_of_pos (mul_pos hden' hden)]
    norm_num
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) hn0.le hden'.le

private theorem xuJacobi_product_bounds (u v : ℕ → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (j k : ℕ)
    (hu : ∀ n, 2 ≤ n → |u n| ≤ C/(n:ℝ)^j ∧ |u (n+1)-u n| ≤ C/(n:ℝ)^(j+1))
    (hv : ∀ n, 2 ≤ n → |v n| ≤ D/(n:ℝ)^k ∧ |v (n+1)-v n| ≤ D/(n:ℝ)^(k+1)) :
    ∀ n, 2 ≤ n → |u n*v n| ≤ (2*C*D)/(n:ℝ)^(j+k) ∧
      |u (n+1)*v (n+1)-u n*v n| ≤ (2*C*D)/(n:ℝ)^(j+k+1) := by
  intro n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0:ℝ) < n+1 := by positivity
  have hnv : |v (n+1)| ≤ D/(n:ℝ)^k := by
    apply ((hv (n+1) (by omega)).1).trans
    push_cast
    gcongr
    linarith
  constructor
  · rw [abs_mul]
    calc
      _ ≤ C/(n:ℝ)^j * (D/(n:ℝ)^k) := mul_le_mul (hu n hn).1 (hv n hn).1 (abs_nonneg _) (by positivity)
      _ = C*D/(n:ℝ)^(j+k) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hC hD]
  · rw [show u (n+1)*v (n+1)-u n*v n =
        (u (n+1)-u n)*v (n+1)+u n*(v (n+1)-v n) by ring]
    calc
      _ ≤ |(u (n+1)-u n)*v (n+1)| +|u n*(v (n+1)-v n)| := abs_add_le _ _
      _ ≤ (C/(n:ℝ)^(j+1))*(D/(n:ℝ)^k)+(C/(n:ℝ)^j)*(D/(n:ℝ)^(k+1)) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hu n hn).2 hnv (abs_nonneg _) (by positivity))
          (mul_le_mul (hu n hn).1 (hv n hn).2 (abs_nonneg _) (by positivity))
      _ = _ := by
        rw [show j+k+1 = j+1+k by omega, pow_add (n:ℝ) (j+1) k, pow_succ (n:ℝ) j, pow_succ (n:ℝ) k]
        ring
open Polynomial in
private theorem xuJacobi_recurrence_initial (α δ : ℝ) (ha : -(1/2 : ℝ) ≤ α)
    (hd : -(1/2 : ℝ) ≤ δ)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, xuMonicOrthogonal (fun x : ℝ => (1-x)^α * (1+x)^δ) n (P n))
    (a b : ℕ → ℝ)
    (hrec0 : X*P 0 = P 1+C (b 0)*P 0)
    (hrec : ∀ n, X*P (n+1) = P (n+2) + C (b (n+1))*P (n+1) + C (a (n+1)^2)*P n) :
    b 0 = (δ-α)/(α+δ+2) ∧
    a 1^2 = 4*(1+α)*(1+δ)/((α+δ+2)^2*(α+δ+3)) := by
  have hP0 : P 0 = 1 := eq_one_of_monic_natDegree_zero (hP 0).1 (hP 0).2.1
  have hP1 := xuJacobi_second_coeff α δ ha hd 1 (by omega) (P 1) (hP 1)
  have hP2A := xuJacobi_second_coeff α δ ha hd 2 (by omega) (P 2) (hP 2)
  have hP2B := xuJacobi_third_coeff α δ ha hd 2 (by omega) (P 2) (hP 2)
  norm_num at hP1 hP2A hP2B
  have h0 := congrArg (fun R : Polynomial ℝ => R.coeff 0) hrec0
  simp [hP0, coeff_add, coeff_C_mul] at h0
  have hb0 : b 0 = (δ-α)/(α+δ+2) := by rw [hP1] at h0; field_simp (discharger := linarith) at h0 ⊢; linarith
  refine ⟨hb0,?_⟩
  have h1 := congrArg (fun R : Polynomial ℝ => R.coeff 0) (hrec 0)
  norm_num [hP0,coeff_add,coeff_C_mul] at h1
  have hb1 := (xuJacobi_recurrence_formula α δ ha hd P hP a b hrec).1 1 (by omega)
  rw [hP2B,hP2A,hP1,hb1] at h1
  norm_num at h1
  rw [← C_pow, coeff_C_zero] at h1
  have he : a 1^2 = -((α-δ)*(2*(α-δ)/(4+α+δ))-2)/(2*(4+α+δ-1)) -
      (-(α+δ)*(α-δ)/((2+α+δ)*(2+α+δ+2)))*((α-δ)/(2+α+δ)) := by
    linear_combination -h1
  rw [he]
  field_simp (discharger := first | positivity | linarith) <;> ring

private theorem xuJacobi_squared_bounds (s e : ℝ) (hs : -1 ≤ s)
    (a b : ℕ → ℝ)
    (hb : ∀ n, 1 ≤ n → b n = -s*e/((2*(n:ℝ)+s)*(2*(n:ℝ)+s+2)))
    (ha : ∀ n, 2 ≤ n → a n^2-1/4 =
      ((2*(n:ℝ)+s)^2*(1-s^2-e^2)+s^2*e^2)/(4*(2*(n:ℝ)+s)^2*((2*(n:ℝ)+s)^2-1))) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, 2 ≤ n →
      |a n^2-1/4| ≤ K/(n:ℝ)^2 ∧ |a (n+1)^2-a n^2| ≤ K/(n:ℝ)^3 ∧
      |b n| ≤ K/(n:ℝ)^2 ∧ |b (n+1)-b n| ≤ K/(n:ℝ)^3 := by
  let u (d : ℝ) (n : ℕ) := 1/(2*(n:ℝ)+d)
  have hu (d : ℝ) (hd : -2 ≤ d) (n : ℕ) (hn : 2 ≤ n) :
      |u d n| ≤ 2/(n:ℝ)^1 ∧ |u d (n+1)-u d n| ≤ 2/(n:ℝ)^(1+1) := by
    have hh := xuJacobi_reciprocal_bounds d hd n hn
    constructor
    · dsimp [u]; rw [pow_one]
      exact hh.1.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · simpa only [u,Nat.cast_succ,Nat.reduceAdd] using hh.2
  let v (n : ℕ) := u (s-1) n*u (s+1) n
  let w (n : ℕ) := u s n*u s n
  let f (n : ℕ) := u s n*u (s+2) n
  have hv (n : ℕ) (hn : 2 ≤ n) : |v n| ≤ 8/(n:ℝ)^2 ∧ |v (n+1)-v n| ≤ 8/(n:ℝ)^3 := by
    simpa only [v,Nat.reduceAdd,show (2:ℝ)*2*2=8 by norm_num] using
      xuJacobi_product_bounds (u (s-1)) (u (s+1)) 2 2 (by norm_num) (by norm_num) 1 1
        (hu _ (by linarith)) (hu _ (by linarith)) n hn
  have hw (n : ℕ) (hn : 2 ≤ n) : |w n| ≤ 8/(n:ℝ)^2 ∧ |w (n+1)-w n| ≤ 8/(n:ℝ)^3 := by
    simpa only [w,Nat.reduceAdd,show (2:ℝ)*2*2=8 by norm_num] using
      xuJacobi_product_bounds (u s) (u s) 2 2 (by norm_num) (by norm_num) 1 1
        (hu _ (by linarith)) (hu _ (by linarith)) n hn
  have hf (n : ℕ) (hn : 2 ≤ n) : |f n| ≤ 8/(n:ℝ)^2 ∧ |f (n+1)-f n| ≤ 8/(n:ℝ)^3 := by
    simpa only [f,Nat.reduceAdd,show (2:ℝ)*2*2=8 by norm_num] using
      xuJacobi_product_bounds (u s) (u (s+2)) 2 2 (by norm_num) (by norm_num) 1 1
        (hu _ (by linarith)) (hu _ (by linarith)) n hn
  let g (n : ℕ) := v n*w n
  have hg (n : ℕ) (hn : 2 ≤ n) : |g n| ≤ 128/(n:ℝ)^2 ∧ |g (n+1)-g n| ≤ 128/(n:ℝ)^3 := by
    have h := xuJacobi_product_bounds v w 8 8 (by norm_num) (by norm_num) 2 2 hv hw n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    refine ⟨h.1.trans ?_, h.2.trans ?_⟩ <;> norm_num <;> gcongr <;> norm_num
  let A := (1-s^2-e^2)/4
  let B := s^2*e^2/4
  have ha' (n : ℕ) (hn : 2 ≤ n) : a n^2-1/4 = A*v n+B*g n := by
    rw [ha n hn]
    dsimp [A,B,v,g,w,u]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hS : 1 < 2*(n:ℝ)+s := by linarith
    have hD : 0 < (2*(n:ℝ)+s)^2-1 := by nlinarith [mul_pos (sub_pos.mpr hS) (show 0 < 2*(n:ℝ)+s+1 by linarith)]
    field_simp (discharger := first | positivity | linarith | nlinarith) <;> ring
  have hb' (n : ℕ) (hn : 2 ≤ n) : b n = (-s*e)*f n := by
    rw [hb n (by omega)]
    dsimp [f,u]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  let K := |A| *8+|B| *128+|-s*e| *8+1
  refine ⟨K, by dsimp [K]; positivity,?_⟩
  intro n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : 0 ≤ |A| := abs_nonneg _
  have hB : 0 ≤ |B| := abs_nonneg _
  have he : 0 ≤ |-s*e| := abs_nonneg _
  have hK1 : |A| *8+|B| *128 ≤ K := by dsimp [K]; nlinarith
  have hK2 : |-s*e| *8 ≤ K := by dsimp [K]; nlinarith
  have hbound (j : ℕ) (x y : ℝ) (hx : |x| ≤ 8/(n:ℝ)^j) (hy : |y| ≤ 128/(n:ℝ)^j) :
      |A*x+B*y| ≤ K/(n:ℝ)^j := by
    calc
      _ ≤ |A*x| +|B*y| := abs_add_le _ _
      _ ≤ |A| *(8/(n:ℝ)^j)+|B| *(128/(n:ℝ)^j) := by rw [abs_mul,abs_mul]; gcongr
      _ = (|A| *8+|B| *128)/(n:ℝ)^j := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hK1 (by positivity)
  have hbound' (j : ℕ) (x : ℝ) (hx : |x| ≤ 8/(n:ℝ)^j) :
      |(-s*e)*x| ≤ K/(n:ℝ)^j := by
    rw [abs_mul]
    calc
      _ ≤ |-s*e| *(8/(n:ℝ)^j) := by gcongr
      _ = (|-s*e| *8)/(n:ℝ)^j := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hK2 (by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · rw [ha' n hn]
    exact hbound 2 _ _ (hv n hn).1 (hg n hn).1
  · rw [show a (n+1)^2-a n^2 = (a (n+1)^2-1/4)-(a n^2-1/4) by ring,
      ha' (n+1) (by omega),ha' n hn,
      show A*v (n+1)+B*g (n+1)-(A*v n+B*g n) = A*(v (n+1)-v n)+B*(g (n+1)-g n) by ring]
    exact hbound 3 _ _ (hv n hn).2 (hg n hn).2
  · rw [hb' n hn]
    exact hbound' 2 _ (hf n hn).1
  · rw [hb' (n+1) (by omega),hb' n hn, ← mul_sub]
    exact hbound' 3 _ (hf n hn).2

private theorem xuClassical_bounds_from_squared (a b : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (ha : ∀ n, 1 ≤ n → 0 < a n ∧ a n ≤ 1) (hb : ∀ n, |b n| ≤ 1)
    (hs : ∀ n, 2 ≤ n → |a n^2-1/4| ≤ K/(n:ℝ)^2 ∧ |a (n+1)^2-a n^2| ≤ K/(n:ℝ)^3 ∧
      |b n| ≤ K/(n:ℝ)^2 ∧ |b (n+1)-b n| ≤ K/(n:ℝ)^3) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n →
      c ≤ a n ∧ |a n-1/2| ≤ C/(n:ℝ)^2 ∧ |a (n+1)-a n| ≤ C/(n:ℝ)^3 ∧
      |b n| ≤ C/(n:ℝ)^2 ∧ |b (n+1)-b n| ≤ C/(n:ℝ)^3 := by
  classical
  have hdev (n : ℕ) (hn : 2 ≤ n) : |a n-1/2| ≤ 2*K/(n:ℝ)^2 := by
    have h := (hs n hn).1
    rw [show a n^2-1/4 = (a n-1/2)*(a n+1/2) by ring,abs_mul,
      abs_of_pos (by linarith [(ha n (by omega)).1] : 0 < a n+1/2)] at h
    have h' := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ a n+1/2 by linarith [(ha n (by omega)).1])
      (abs_nonneg (a n-1/2))
    nlinarith [h, h', show 2*K/(n:ℝ)^2 = 2*(K/(n:ℝ)^2) by ring]
  obtain ⟨N,hN⟩ := exists_nat_gt (8*K+2)
  have hN2 : 2 ≤ N := by
    have hN' : (2:ℝ) < N := by linarith
    exact_mod_cast hN'.le
  let s := (Finset.Icc 1 N).image a
  have hne : s.Nonempty := ⟨a 1, Finset.mem_image.mpr ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,rfl⟩⟩
  let c := min (1/4 : ℝ) (s.min' hne)
  have hc : 0 < c := by
    apply lt_min (by norm_num)
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp (Finset.min'_mem s hne)
    rw [← h]
    exact (ha j (Finset.mem_Icc.mp hj).1).1
  have hca (n : ℕ) (hn : 1 ≤ n) : c ≤ a n := by
    by_cases h : n ≤ N
    · exact (min_le_right _ _).trans (Finset.min'_le s _ (Finset.mem_image.mpr ⟨n,Finset.mem_Icc.mpr ⟨hn,h⟩,rfl⟩))
    · have hn2 : 2 ≤ n := by omega
      have hn' : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
      have hnn : (2:ℝ) ≤ n := by exact_mod_cast hn2
      have hh : 2*K/(n:ℝ)^2 ≤ 1/4 := by
        apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).2
        nlinarith
      have hh' := abs_le.mp ((hdev n hn2).trans hh)
      exact (min_le_left _ _).trans (by linarith)
  have hinc (n : ℕ) (hn : 2 ≤ n) : |a (n+1)-a n| ≤ (K/c)/(n:ℝ)^3 := by
    have hh := (hs n hn).2.1
    rw [show a (n+1)^2-a n^2 = (a (n+1)-a n)*(a (n+1)+a n) by ring,
      abs_mul,abs_of_pos (by linarith [(ha n (by omega)).1,(ha (n+1) (by omega)).1] : 0 < a (n+1)+a n)] at hh
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)^3)).2
    apply (le_div_iff₀ hc).2
    have hh' := mul_le_mul_of_nonneg_left (show c ≤ a (n+1)+a n by
      linarith [hca n (by omega),(ha (n+1) (by omega)).1]) (abs_nonneg (a (n+1)-a n))
    have h := (le_div_iff₀ (by positivity : 0 < (n:ℝ)^3)).mp (hh'.trans hh)
    linear_combination h
  let C := 2*K+K/c+2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn
  refine ⟨hca n hn,?_⟩
  by_cases h2 : 2 ≤ n
  · refine ⟨(hdev n h2).trans (div_le_div_of_nonneg_right ?_ (by positivity)),
      (hinc n h2).trans (div_le_div_of_nonneg_right ?_ (by positivity)),
      (hs n h2).2.2.1.trans (div_le_div_of_nonneg_right ?_ (by positivity)),
      (hs n h2).2.2.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩ <;>
      dsimp [C] <;> linarith [div_nonneg hK.le hc.le]
  · have he : n = 1 := by omega
    subst n
    norm_num
    have hC2 : 2 ≤ C := by dsimp [C]; linarith [div_nonneg hK.le hc.le]
    have ha1 := ha 1 (by omega)
    have ha2 := ha 2 (by omega)
    refine ⟨abs_le.mpr ⟨by linarith [ha1.1],by linarith [ha1.2]⟩,
      abs_le.mpr ⟨by linarith [ha1.2,ha2.1],by linarith [ha1.1,ha2.2]⟩,
      (hb 1).trans (by linarith),?_⟩
    exact (abs_sub _ _).trans (by linarith [hb 1,hb 2])

private theorem xuJacobi_endpoint_ratio (α δ : ℝ) (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ)
    (r a b : ℕ → ℝ)
    (h0 : r 0 = 1-b 0)
    (hrec : ∀ n, r (n+1) = 1-b (n+1)-a (n+1)^2/r n)
    (hb0 : b 0 = (δ-α)/(α+δ+2))
    (ha1 : a 1^2 = 4*(1+α)*(1+δ)/((α+δ+2)^2*(α+δ+3)))
    (hb : ∀ n, 1 ≤ n → b n = -(α+δ)*(α-δ)/((2*(n:ℝ)+α+δ)*(2*(n:ℝ)+α+δ+2)))
    (ha2 : ∀ n, 2 ≤ n → a n^2-1/4 =
      ((2*(n:ℝ)+α+δ)^2*(1-(α+δ)^2-(α-δ)^2)+(α+δ)^2*(α-δ)^2) /
        (4*(2*(n:ℝ)+α+δ)^2*((2*(n:ℝ)+α+δ)^2-1))) :
    r 0 = 2*(1+α)/(α+δ+2) ∧
    ∀ n, 1 ≤ n → r n = 2*((n:ℝ)+1+α)*((n:ℝ)+1+α+δ) /
      ((2*(n:ℝ)+1+α+δ)*(2*(n:ℝ)+2+α+δ)) := by
  have hr0 : r 0 = 2*(1+α)/(α+δ+2) := by
    rw [h0,hb0]
    field_simp (discharger := linarith) <;> ring
  refine ⟨hr0,?_⟩
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction n with
  | zero =>
    rw [hrec 0,hr0,ha1,hb 1 (by omega)]
    norm_num
    field_simp (discharger := first | positivity | linarith) <;> ring
  | succ k ih =>
    have h := ih (by omega)
    have hA := ha2 (k+2) (by omega)
    have hA' : a (k+2)^2 = 1/4 +
      ((2*((k:ℝ)+2)+α+δ)^2*(1-(α+δ)^2-(α-δ)^2)+(α+δ)^2*(α-δ)^2) /
        (4*(2*((k:ℝ)+2)+α+δ)^2*((2*((k:ℝ)+2)+α+δ)^2-1)) := by
      push_cast at hA
      linarith
    rw [hrec (k+1),hb (k+2) (by omega),hA',h]
    push_cast
    have hk : (0:ℝ) ≤ k := by positivity
    have hS : 1 < 2*((k:ℝ)+2)+α+δ := by linarith
    have hD : 0 < (2*((k:ℝ)+2)+α+δ)^2-1 := by
      nlinarith [mul_pos (sub_pos.mpr hS) (show 0 < 2*((k:ℝ)+2)+α+δ+1 by linarith)]
    field_simp (discharger := first | positivity | linarith | nlinarith) <;> ring

private theorem xuJacobi_endpoint_weight_ratio (α δ : ℝ) (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ)
    (p r a : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hA : ∀ n, 0 < a (n+1))
    (hrel : ∀ n, p (n+1)/p n = r n^2/a (n+1)^2)
    (hr : ∀ n, 1 ≤ n → r n = 2*((n:ℝ)+1+α)*((n:ℝ)+1+α+δ) /
      ((2*(n:ℝ)+1+α+δ)*(2*(n:ℝ)+2+α+δ)))
    (ha2 : ∀ n, 2 ≤ n → a n^2-1/4 =
      ((2*(n:ℝ)+α+δ)^2*(1-(α+δ)^2-(α-δ)^2)+(α+δ)^2*(α-δ)^2) /
        (4*(2*(n:ℝ)+α+δ)^2*((2*(n:ℝ)+α+δ)^2-1))) :
    ∀ n, 1 ≤ n → p (n+1)/p n =
      ((n:ℝ)+1+α)*((n:ℝ)+1+α+δ)*(2*(n:ℝ)+3+α+δ) /
      (((n:ℝ)+1)*((n:ℝ)+1+δ)*(2*(n:ℝ)+1+α+δ)) := by
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hA' := ha2 (n+1) (by omega)
  rw [hrel,hr n hn]
  apply (div_eq_iff (pow_ne_zero 2 (hA n).ne')).2
  have hh : a (n+1)^2 = 1/4 +
    ((2*((n:ℝ)+1)+α+δ)^2*(1-(α+δ)^2-(α-δ)^2)+(α+δ)^2*(α-δ)^2) /
        (4*(2*((n:ℝ)+1)+α+δ)^2*((2*((n:ℝ)+1)+α+δ)^2-1)) := by
    push_cast at hA'
    linarith
  rw [hh]
  have hS : 1 < 2*((n:ℝ)+1)+α+δ := by linarith
  have hD : 0 < (2*((n:ℝ)+1)+α+δ)^2-1 := by
    nlinarith [mul_pos (sub_pos.mpr hS) (show 0 < 2*((n:ℝ)+1)+α+δ+1 by linarith)]
  field_simp (discharger := first | positivity | linarith | nlinarith) <;> ring
private theorem xuInteger_kernel_sum (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun k : ℤ => 1/(x+|(k : ℝ)|)^2) ∧
      (∑' k : ℤ, 1/(x+|(k : ℝ)|)^2) ≤ 3/x := by
  have hx0 : 0 < x := by linarith
  have hs : Summable (fun k : ℕ => 1/(x+(k : ℝ))^2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    have h' := (summable_nat_add_iff (f := fun j : ℕ => ((j : ℝ)^2)⁻¹) 1).mpr h
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h'
    intro k; push_cast
    rw [← one_div]; apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hs' : Summable (fun k : ℕ => 1/(x+(k : ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
      (summable_nat_add_iff (f := fun k : ℕ => 1/(x+(k : ℝ))^2) 1).mpr hs
  have htail : (∑' k : ℕ, 1/(x+(k : ℝ)+1)^2) ≤ 1/x := by
    apply le_of_tendsto hs'.hasSum.tendsto_sum_nat; filter_upwards [] with n
    calc
      _ ≤ ∑ k ∈ Finset.range n, (1/(x+(k : ℝ))-1/(x+(k : ℝ)+1)) := by
        apply Finset.sum_le_sum; intro k hk
        let y := x+(k : ℝ)
        have hy : 0 < y := by dsimp [y]; positivity
        change 1/(y+1)^2 ≤ 1/y-1/(y+1)
        rw [show 1/y-1/(y+1) = 1/(y*(y+1)) by field_simp; ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      _ = 1/x-1/(x+(n : ℝ)) := by
        have h := Finset.sum_range_sub' (fun j : ℕ => 1/(x+(j : ℝ))) n; push_cast at h
        simpa [add_assoc] using h
      _ ≤ _ := sub_le_self _ (by positivity)
  have hsn : Summable (fun k : ℕ => 1/(x+|((k : ℤ) : ℝ)|)^2) := by
    simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hs
  have hsn' : Summable (fun k : ℕ => 1/(x+|((-(k+1) : ℤ) : ℝ)|)^2) := by
    convert hs' using 1
    ext k; push_cast
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)+1)]
    ring
  have hsZ : Summable (fun k : ℤ => 1/(x+|(k : ℝ)|)^2) :=
    Summable.of_nat_of_neg_add_one hsn hsn'
  refine ⟨hsZ,?_⟩; rw [← tsum_nat_add_neg_add_one hsZ,hsn.tsum_add hsn']
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_one,Int.cast_neg,abs_neg]
  simp_rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have he : (∑' k : ℕ, 1/(x+|(k : ℝ)+1|)^2) = ∑' k : ℕ, 1/(x+(k : ℝ)+1)^2 := by
    apply tsum_congr; intro k
    rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)+1)]
    ring
  rw [he,← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,← add_assoc]
  have hxx : 1/x^2 ≤ 1/x := by
    apply one_div_le_one_div_of_le hx0; nlinarith
  calc
    _ ≤ 1/x+1/x+1/x := add_le_add (add_le_add hxx htail) htail
    _ = _ := by ring
private theorem xuInteger_kernel_convolution (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (k : ℤ) :
    (∑' g : ℤ, 1/((x+|(g : ℝ)|)^2*(y+|((k-g : ℤ) : ℝ)|)^2)) ≤
      12*(1/x+1/y)/(x+y+|(k : ℝ)|)^2 := by
  let A := fun g : ℤ => x+|(g : ℝ)|; let B := fun g : ℤ => y+|((k-g : ℤ) : ℝ)|
  let D := x+y+|(k : ℝ)|
  have hA (g : ℤ) : 0 < A g := by dsimp [A]; linarith [abs_nonneg (g : ℝ)]
  have hB (g : ℤ) : 0 < B g := by dsimp [B]; linarith [abs_nonneg ((k-g : ℤ) : ℝ)]
  have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg (k : ℝ)]
  obtain ⟨hsA,hbA⟩ := xuInteger_kernel_sum x hx
  obtain ⟨hsY,hbY⟩ := xuInteger_kernel_sum y hy
  have hsB : Summable (fun g : ℤ => 1/(B g)^2) := by
    exact (Equiv.subLeft k).summable_iff.mpr hsY
  have hbB : (∑' g : ℤ, 1/(B g)^2) ≤ 3/y := by
    dsimp [B]
    rw [show (∑' g : ℤ, 1/(y+|((k-g : ℤ) : ℝ)|)^2) =
      ∑' g : ℤ, 1/(y+|(g : ℝ)|)^2 from (Equiv.subLeft k).tsum_eq (fun g : ℤ => 1/(y+|(g : ℝ)|)^2)]
    exact hbY
  have hle (g : ℤ) : 1/((A g)^2*(B g)^2) ≤
      (4/D^2)*(1/(A g)^2+1/(B g)^2) := by
    have htri : D ≤ A g+B g := by
      dsimp [D,A,B]; have h := abs_add_le (g : ℝ) ((k : ℝ)-(g : ℝ))
      rw [show (g : ℝ)+((k : ℝ)-(g : ℝ)) = k by ring] at h
      push_cast; linarith
    have hnonA : 0 ≤ 1/(A g)^2 := by positivity
    have hnonB : 0 ≤ 1/(B g)^2 := by positivity
    have he : 1/((D/2)^2) = 4/D^2 := by ring
    rw [← one_div_mul_one_div]
    by_cases hg : D/2 ≤ A g
    · have h1 : 1/(A g)^2 ≤ 4/D^2 := by
        rw [← he]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) hg 2)
      calc
        _ ≤ (4/D^2)*(1/(B g)^2) := mul_le_mul_of_nonneg_right h1 hnonB
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h2 : 1/(B g)^2 ≤ 4/D^2 := by
        rw [← he]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      calc
        _ ≤ (1/(A g)^2)*(4/D^2) := mul_le_mul_of_nonneg_left h2 hnonA
        _ = (4/D^2)*(1/(A g)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum := (hsA.add hsB).mul_left (4/D^2)
  have hsum' : Summable (fun g : ℤ => 1/((A g)^2*(B g)^2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hsum
  change (∑' g : ℤ, 1/((A g)^2*(B g)^2)) ≤ 12*(1/x+1/y)/D^2
  calc
    _ ≤ ∑' g : ℤ, (4/D^2)*(1/(A g)^2+1/(B g)^2) := hsum'.tsum_le_tsum hle hsum
    _ = (4/D^2)*((∑' g : ℤ, 1/(A g)^2)+(∑' g : ℤ, 1/(B g)^2)) := by
      rw [tsum_mul_left,hsA.tsum_add hsB]
    _ ≤ (4/D^2)*(3/x+3/y) := mul_le_mul_of_nonneg_left (add_le_add hbA hbB) (by positivity)
    _ = _ := by ring
open Polynomial in
private theorem xuSigned_sum (f : ℕ → ℝ) (hf : Summable f) (i j : ℕ) :
    let w := fun k : ℕ =>
      1-(if k < i then (1 : ℝ) else 0)-(if k < j then 1 else 0)-
        (if k = i then 1/2 else 0)-(if k = j then 1/2 else 0)
    Summable (fun k => w k*f k) ∧
    (∑' k, w k*f k) =
      (∑' k, f k)-(∑ k ∈ Finset.range i, f k)-(∑ k ∈ Finset.range j, f k)-
        f i/2-f j/2 := by
  intro w; let A := fun n k : ℕ => if k < n then f k else 0
  let B := fun n k : ℕ => if k = n then f k/2 else 0
  have hA (n : ℕ) : Summable (A n) := by
    apply summable_of_ne_finset_zero (s := Finset.range n); intro k hk
    simp [A,show ¬k < n from fun h => hk (Finset.mem_range.mpr h)]
  have hB (n : ℕ) : Summable (B n) := by
    apply summable_of_ne_finset_zero (s := {n}); intro k hk
    simp [B,show k≠n from by simpa using hk]
  have hAs (n : ℕ) : (∑' k, A n k) = ∑ k ∈ Finset.range n, f k := by
    rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
      simp [A,show ¬k < n from fun h => hk (Finset.mem_range.mpr h)])]
    apply Finset.sum_congr rfl; intro k hk
    simp [A,Finset.mem_range.mp hk]
  have hBs (n : ℕ) : (∑' k, B n k) = f n/2 := by
    rw [tsum_eq_sum (s := {n}) (fun k hk => by simp [B,show k≠n from by simpa using hk])]
    simp [B]
  have he : (fun k => w k*f k) = fun k => f k-A i k-A j k-B i k-B j k := by
    funext k; dsimp [w,A,B]
    split <;> split <;> split <;> split <;> simp_all <;> ring
  rw [he]; refine ⟨(((hf.sub (hA i)).sub (hA j)).sub (hB i)).sub (hB j),?_⟩
  rw [Summable.tsum_sub (((hf.sub (hA i)).sub (hA j)).sub (hB i)) (hB j),
    Summable.tsum_sub ((hf.sub (hA i)).sub (hA j)) (hB i),
    Summable.tsum_sub (hf.sub (hA i)) (hA j),Summable.tsum_sub hf (hA i),hAs,hAs,hBs,hBs]

private theorem xuSigned_weight_abs (i j k : ℕ) :
    |1-(if k < i then (1 : ℝ) else 0)-(if k < j then 1 else 0)-
      (if k = i then 1/2 else 0)-(if k = j then 1/2 else 0)| ≤ 1 := by
  split <;> split <;> split <;> split <;> first | omega | norm_num

private theorem xuShift_flow (H : ℝ → ℕ → ℕ → ℝ) (q : ℝ) (i j : ℕ)
    (hf : ∀ l m, Summable (fun k : ℕ => H q l k*H q m k))
    (hd : ∀ l m, HasDerivAt (fun t => H t l m)
      ((∑' k : ℕ, H q l k*H q m k) -
        (∑ k ∈ Finset.range l, H q l k*H q m k) -
        (∑ k ∈ Finset.range m, H q l k*H q m k) -
        (H q l l+H q m m)*H q l m/2) q)
    (hsym : ∀ l m, H q l m = H q m l) :
    let w := fun k : ℕ =>
      1-(if k < i then (1 : ℝ) else 0)-(if k < j then 1 else 0)-
        (if k = i then 1/2 else 0)-(if k = j then 1/2 else 0)
    let Δ := fun l m => H q (l+1) (m+1)-H q l m
    Summable (fun k => w k*(Δ i k*H q (j+1) (k+1)+H q i k*Δ j k)) ∧
    HasDerivAt (fun t => H t (i+1) (j+1)-H t i j)
      (-H q (i+1) 0*H q (j+1) 0+
        ∑' k, w k*(Δ i k*H q (j+1) (k+1)+H q i k*Δ j k)) q := by
  intro w Δ
  let W := fun l m k : ℕ =>
      1-(if k < l then (1 : ℝ) else 0)-(if k < m then 1 else 0)-
        (if k = l then 1/2 else 0)-(if k = m then 1/2 else 0)
  let f := fun l m k => W l m k*(H q l k*H q m k)
  have hsum (l m : ℕ) : Summable (f l m) := (xuSigned_sum _ (hf l m) l m).1
  have hD (l m : ℕ) : HasDerivAt (fun t => H t l m) (∑' k, f l m k) q := by
    have h := (xuSigned_sum _ (hf l m) l m).2; change (∑' k, f l m k) = _ at h
    rw [h,hsym m l]
    convert hd l m using 1
    ring
  have hshift (k : ℕ) : f (i+1) (j+1) (k+1)-f i j k =
      w k*(Δ i k*H q (j+1) (k+1)+H q i k*Δ j k) := by
    dsimp [f,W,w,Δ]; simp only [Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
    ring
  have hs := ((summable_nat_add_iff (f := f (i+1) (j+1)) 1).2 (hsum _ _)).sub (hsum i j)
  have he : (fun k => f (i+1) (j+1) (k+1)-f i j k) =
      fun k => w k*(Δ i k*H q (j+1) (k+1)+H q i k*Δ j k) := funext hshift
  refine ⟨he ▸ hs,?_⟩
  rw [← he,((summable_nat_add_iff (f := f (i+1) (j+1)) 1).2 (hsum _ _)).tsum_sub (hsum i j)]
  have hhead := (hsum (i+1) (j+1)).sum_add_tsum_nat_add 1; simp only [Finset.sum_range_one] at hhead
  have htail : (∑' k, f (i+1) (j+1) (k+1)) = (∑' k, f (i+1) (j+1) k)-f (i+1) (j+1) 0 := by
    linarith
  rw [htail]
  have hzero : f (i+1) (j+1) 0 = -H q (i+1) 0*H q (j+1) 0 := by
    dsimp [f,W]; simp
  convert (hD (i+1) (j+1)).sub (hD i j) using 1
  rw [hzero]; ring
private theorem xuNat_kernel_convolution (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (i j : ℕ) :
    Summable (fun k : ℕ => 1/((x+|(i : ℝ)-(k : ℝ)|)^2*(y+|(j : ℝ)-(k : ℝ)|)^2)) ∧
    (∑' k : ℕ, 1/((x+|(i : ℝ)-(k : ℝ)|)^2*(y+|(j : ℝ)-(k : ℝ)|)^2)) ≤
      12*(1/x+1/y)/(x+y+|(j : ℝ)-(i : ℝ)|)^2 := by
  let l : ℤ := (j : ℤ)-(i : ℤ)
  let f := fun g : ℤ => 1/((x+|(g : ℝ)|)^2*(y+|((l-g : ℤ) : ℝ)|)^2)
  let e := fun k : ℕ => (k : ℤ)-(i : ℤ)
  have he : Function.Injective e := by
    intro k m hm; dsimp [e] at hm
    omega
  have hf0 (g : ℤ) : 0 ≤ f g := by positivity
  have hf : Summable f := by
    obtain ⟨hs,hb⟩ := xuInteger_kernel_sum x hx
    refine Summable.of_nonneg_of_le hf0 ?_ hs; intro g
    dsimp [f]; have hy' : 1 ≤ y+|((l-g : ℤ) : ℝ)| := by linarith [abs_nonneg (((l-g : ℤ) : ℝ))]
    apply one_div_le_one_div_of_le (by positivity)
    conv_lhs =>
      rw [← mul_one ((x+|(g : ℝ)|)^2)]
    gcongr
    nlinarith
  have heq (k : ℕ) : f (e k) =
      1/((x+|(i : ℝ)-(k : ℝ)|)^2*(y+|(j : ℝ)-(k : ℝ)|)^2) := by
    dsimp [f,e,l]; push_cast
    rw [show (j : ℝ)-(i : ℝ)-((k : ℝ)-(i : ℝ)) = (j : ℝ)-(k : ℝ) by ring,
      abs_sub_comm (k : ℝ) (i : ℝ)]
  have hfe := hf.comp_injective he; refine ⟨hfe.congr heq,?_⟩
  simp_rw [← heq]
  calc
    _ ≤ ∑' g : ℤ, f g := hfe.tsum_le_tsum_of_inj e he (fun g _ => hf0 g) (fun _ => le_rfl) hf
    _ ≤ 12*(1/x+1/y)/(x+y+|(j : ℝ)-(i : ℝ)|)^2 := by
      have h := xuInteger_kernel_convolution x y hx hy l; dsimp [f,l] at h ⊢
      push_cast at h ⊢; exact h

private theorem xuLog_kernel_antitone (x y d : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    (1+Real.log y)/(y*(y+d)^2) ≤ (1+Real.log x)/(x*(x+d)^2) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0); rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hlogx := Real.log_nonneg hx; have hlogy := Real.log_nonneg (hx.trans hxy)
  have h₁ : (1+Real.log y)/y ≤ (1+Real.log x)/x := by
    apply (div_le_div_iff₀ hy0 hx0).2
    have h := (le_div_iff₀ hx0).1 (show Real.log y-Real.log x+1 ≤ y/x by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr hxy) hlogx; nlinarith
  calc
    _ = ((1+Real.log y)/y)*(1/(y+d)^2) := by rw [div_mul_eq_div_div]; ring
    _ ≤ ((1+Real.log x)/x)*(1/(x+d)^2) := by
      apply mul_le_mul h₁ (one_div_le_one_div_of_le (by positivity) ?_) (by positivity) (by positivity)
      gcongr
    _ = _ := by rw [div_mul_eq_div_div]; ring
private theorem xuUniform_flow (q₀ K A : ℝ) (hq₀ : 0 ≤ q₀) (hK : 0 < K) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ f : ℕ → ℕ → ℝ → ℝ,
      (∃ B : ℝ, ∀ i j t, |t| ≤ q₀ → |f i j t| ≤ B) →
      (∀ i j, |f i j 0| ≤ A) →
      (∀ i j t, DifferentiableAt ℝ (f i j) t) →
      (∀ t Y, |t| ≤ q₀ → 0 ≤ Y → (∀ i j, |f i j t| ≤ Y) →
        ∀ i j, |deriv (f i j) t| ≤ K*(1+Y)) →
      ∀ i j t, |t| ≤ q₀ → |f i j t| ≤ C := by
  let δ := 1/(2*K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hKδ : K*δ = 1/2 := by dsimp [δ]; field_simp
  obtain ⟨m,hm⟩ := exists_nat_ge (q₀/δ)
  have hm' : q₀ ≤ (m : ℝ)*δ := (div_le_iff₀ hδ).mp hm
  refine ⟨(2 : ℝ)^m*(A+1),by positivity,?_⟩
  intro f hB hinit hdiff hderiv; obtain ⟨B,hB⟩ := hB
  let R := fun k : ℕ => min q₀ ((k : ℝ)*δ)
  let S := fun k : ℕ => {v : ℝ | ∃ i j t, |t| ≤ R k ∧ v = |f i j t|}
  let Y := fun k : ℕ => sSup (S k)
  have hR (k : ℕ) : 0 ≤ R k := le_min hq₀ (by positivity)
  have hRq (k : ℕ) : R k ≤ q₀ := min_le_left _ _
  have hS (k : ℕ) : (S k).Nonempty := ⟨|f 0 0 0|,0,0,0,by simpa using hR k,rfl⟩
  have hBd (k : ℕ) : BddAbove (S k) := by
    refine ⟨B,?_⟩
    rintro v ⟨i,j,t,ht,rfl⟩
    exact hB i j t (ht.trans (hRq k))
  have hY (k : ℕ) (i j : ℕ) (t : ℝ) (ht : |t| ≤ R k) : |f i j t| ≤ Y k :=
    le_csSup (hBd k) ⟨i,j,t,ht,rfl⟩
  have hY0 (k : ℕ) : 0 ≤ Y k := (abs_nonneg _).trans (hY k 0 0 0 (by simpa using hR k))
  have hin : Y 0 ≤ A := by
    apply csSup_le (hS 0)
    rintro v ⟨i,j,t,ht,rfl⟩
    have hzero : t = 0 := by
      have ht' : |t| ≤ 0 := ht.trans (by simp [R])
      exact abs_eq_zero.mp (le_antisymm ht' (abs_nonneg _))
    simpa only [hzero] using hinit i j
  have hrec (k : ℕ) : Y (k+1) ≤ Y k+(1+Y (k+1))/2 := by
    apply csSup_le (hS (k+1))
    rintro v ⟨i,j,t,ht,rfl⟩
    let r : ℝ := (k : ℝ)+1; let s := t*((k : ℝ)/r)
    have hr : 0 < r := by dsimp [r]; positivity
    have hkr : (k : ℝ)/r ≤ 1 := (div_le_iff₀ hr).2 (by dsimp [r]; linarith)
    have hkn : 0 ≤ (k : ℝ)/r := by positivity
    have hsabs : |s| = |t| *((k : ℝ)/r) := by dsimp [s]; rw [abs_mul,abs_of_nonneg hkn]
    have htq : |t| ≤ q₀ := ht.trans (hRq _)
    have htδ : |t| ≤ r*δ := by
      apply ht.trans; dsimp [R,r]
      push_cast; exact min_le_right _ _
    have hs₁ : |s| ≤ q₀ := by
      rw [hsabs]
      calc
        _ ≤ |t| *1 := mul_le_mul_of_nonneg_left hkr (abs_nonneg _)
        _ ≤ _ := by simpa using htq
    have hs₂ : |s| ≤ (k : ℝ)*δ := by
      rw [hsabs]
      calc
        _ ≤ r*δ*((k : ℝ)/r) := mul_le_mul_of_nonneg_right htδ hkn
        _ = _ := by field_simp <;> ring
    have hsR : |s| ≤ R k := le_min hs₁ hs₂
    have hsub : |t-s| ≤ δ := by
      have he : t-s = t/r := by dsimp [s]; field_simp <;> dsimp [r] <;> ring
      rw [he,abs_div,abs_of_pos hr]; exact (div_le_iff₀ hr).2 (by linarith)
    have hRmono : R k ≤ R (k+1) := by
      dsimp [R]; push_cast
      gcongr <;> linarith
    have htmem : t ∈ Set.Icc (-R (k+1)) (R (k+1)) := abs_le.mp ht
    have hsmem : s ∈ Set.Icc (-R (k+1)) (R (k+1)) := abs_le.mp (hsR.trans hRmono)
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le (f := f i j)
      (s := Set.Icc (-R (k+1)) (R (k+1))) (fun u _ => hdiff i j u)
      (C := K*(1+Y (k+1))) (fun u hu => by
        rw [Real.norm_eq_abs]; have hu' : |u| ≤ R (k+1) := abs_le.mpr hu
        exact hderiv u _ (hu'.trans (hRq _)) (hY0 _) (fun l n => hY _ l n u hu') i j)
      (convex_Icc _ _) hsmem htmem
    simp only [Real.norm_eq_abs] at hd
    calc
      _ ≤ |f i j s|+|f i j t-f i j s| := by
        have he : f i j s+(f i j t-f i j s) = f i j t := by ring
        simpa only [he] using abs_add_le (f i j s) (f i j t-f i j s)
      _ ≤ Y k+(K*(1+Y (k+1)))*δ :=
        add_le_add (hY k i j s hsR) (hd.trans (mul_le_mul_of_nonneg_left hsub (by have := hY0 (k+1); positivity)))
      _ = _ := by rw [show K*(1+Y (k+1))*δ = K*δ*(1+Y (k+1)) by ring,hKδ]; ring
  have hpow (k : ℕ) : Y k+1 ≤ (2 : ℝ)^k*(A+1) := by
    induction k with
    | zero => simpa using add_le_add_right hin 1
    | succ k ih =>
      rw [pow_succ]; have h := hrec k
      linarith
  intro i j t ht; have hRm : R m = q₀ := min_eq_left hm'
  have h := hY m i j t (by rwa [hRm])
  linarith [hpow m]
private theorem xuTruncated_weight_comparison (r s d : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hrs : r/2 ≤ s) (hd : 0 ≤ d) :
    (1+Real.log s)/(s*(s+1+d)^2) ≤
      (2*(1+Real.log r)/r)/((max 1 (r/2))+1+d)^2 := by
  let x := max 1 (r/2); have hx : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := by linarith
  have hxs : x ≤ s := max_le hs hrs; have hxr : x ≤ r := max_le hr (by linarith)
  have hr0 : 0 < r := by linarith
  have hlog := Real.log_le_log hx0 hxr
  have hden : r ≤ 2*x := by
    have h := le_max_right (1 : ℝ) (r/2); dsimp [x]
    linarith
  calc
    _ ≤ (1+Real.log x)/(x*(x+(1+d))^2) := by
      convert xuLog_kernel_antitone x s (1+d) hx hxs (by linarith) using 1 <;> ring
    _ = ((1+Real.log x)/x)/(x+1+d)^2 := by rw [div_mul_eq_div_div]; ring
    _ ≤ (2*(1+Real.log r)/r)/(x+1+d)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (div_le_div_iff₀ hx0 hr0).2
      calc
        _ ≤ (1+Real.log r)*r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
        _ ≤ (1+Real.log r)*(2*x) := mul_le_mul_of_nonneg_left hden (by have := Real.log_nonneg hr; linarith)
        _ = _ := by ring
private theorem xuShift_product_bound (A B : ℕ → ℕ → ℝ) (C Y : ℝ) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (N : ℕ) (hN : 1 ≤ N)
    (hA : ∀ i k, |A i k| ≤ 2*C/(1+|(i : ℝ)-(k : ℝ)|)^2)
    (hB : ∀ j k, |B j k| ≤ C/(1+|(j : ℝ)-(k : ℝ)|)^2)
    (hD : ∀ i k : ℕ, let r : ℝ := (min (min i k+1) N : ℕ)
      |A i k| ≤ Y*((1+Real.log r)/(r*(r+1+|(i : ℝ)-(k : ℝ)|)^2)))
    (i j : ℕ) :
    let r : ℝ := (min (min i j+1) N : ℕ)
    let F := (1+Real.log r)/(r*(r+1+|(i : ℝ)-(j : ℝ)|)^2)
    Summable (fun k : ℕ => |A i k*B j k|) ∧
    (∑' k : ℕ, |A i k*B j k|) ≤ (128*C^2+192*C*Y)*F := by
  intro r F; let I : ℝ := (i : ℝ)+1
  let J : ℝ := (j : ℝ)+1; let M : ℝ := ((min i j : ℕ) : ℝ)+1
  let x := max 1 (r/2); let L := 1+Real.log r
  let d := |(i : ℝ)-(j : ℝ)|; let low : ℝ := 32*C^2/(I^2*J^2)
  let f := fun k : ℕ => if k < min i j+1 then low else 0
  let g := fun k : ℕ => (2*C*Y*L/r)*
    (1/((x+1+|(i : ℝ)-(k : ℝ)|)^2*(1+|(j : ℝ)-(k : ℝ)|)^2))
  have hr : 1 ≤ r := by
    dsimp [r]
    exact_mod_cast (le_min (by omega : 1 ≤ min i j+1) hN)
  have hr0 : 0 < r := by linarith
  have hI : 1 ≤ I := by dsimp [I]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hJ : 1 ≤ J := by dsimp [J]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hM : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) (min i j)]
  have hI0 : 0 < I := by linarith
  have hJ0 : 0 < J := by linarith
  have hM0 : 0 < M := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hr]
  have hL0 : 0 < L := by linarith
  have hrM : r ≤ M := by
    dsimp [r,M]
    exact_mod_cast (min_le_left (min i j+1) N)
  have hMI : M ≤ I := by dsimp [M,I]; exact_mod_cast Nat.add_le_add_right (Nat.min_le_left i j) 1
  have hMJ : M ≤ J := by dsimp [M,J]; exact_mod_cast Nat.add_le_add_right (Nat.min_le_right i j) 1
  have hx : 1 ≤ x := le_max_left _ _; have hxr : r/2 ≤ x := le_max_right _ _
  have hf0 (k : ℕ) : 0 ≤ f k := by dsimp [f,low]; split <;> positivity
  have hg0 (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hpoint (k : ℕ) : |A i k*B j k| ≤ f k+g k := by
    rw [abs_mul]
    by_cases hk : (k : ℝ)+1 < M/2
    · have hki : (k : ℝ)+1 < I/2 := hk.trans_le (by linarith)
      have hkj : (k : ℝ)+1 < J/2 := hk.trans_le (by linarith)
      have h₁ : I/2 ≤ 1+|(i : ℝ)-(k : ℝ)| := by
        have h := le_abs_self ((i : ℝ)-(k : ℝ)); dsimp [I] at *
        linarith
      have h₂ : J/2 ≤ 1+|(j : ℝ)-(k : ℝ)| := by
        have h := le_abs_self ((j : ℝ)-(k : ℝ)); dsimp [J] at *
        linarith
      have hka : k < min i j+1 := by
        have : (k : ℝ) < ((min i j : ℕ) : ℝ)+1 := by dsimp [M] at hk; linarith
        exact_mod_cast this
      have ha : |A i k| ≤ 8*C/I^2 := by
        apply (hA i k).trans
        calc
          _ ≤ 2*C/(I/2)^2 := by gcongr
          _ = _ := by ring
      have hb : |B j k| ≤ 4*C/J^2 := by
        apply (hB j k).trans
        calc
          _ ≤ C/(J/2)^2 := by gcongr
          _ = _ := by ring
      calc
        _ ≤ (8*C/I^2)*(4*C/J^2) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
        _ = low := by dsimp [low]; ring
        _ ≤ f k+g k := by simp only [f,if_pos hka]; linarith [hg0 k]
    · let s : ℝ := (min (min i k+1) N : ℕ)
      have hs : 1 ≤ s := by dsimp [s]; exact_mod_cast (le_min (by omega : 1 ≤ min i k+1) hN)
      have hrs : r/2 ≤ s := by
        have hNi : r ≤ (N : ℝ) := by dsimp [r]; exact_mod_cast min_le_right (min i j+1) N
        have hki : r/2 ≤ (k : ℝ)+1 := by linarith [not_lt.mp hk]
        have hii : r/2 ≤ (i : ℝ)+1 := by linarith
        dsimp [s]; push_cast
        exact le_min (by rw [← min_add_add_right]; exact le_min hii hki) (by linarith)
      have hcmp := xuTruncated_weight_comparison r s |(i : ℝ)-(k : ℝ)| hr hs hrs (abs_nonneg _)
      have ha : |A i k| ≤ Y*((2*L/r)/(x+1+|(i : ℝ)-(k : ℝ)|)^2) :=
        (hD i k).trans (mul_le_mul_of_nonneg_left hcmp hY)
      calc
        _ ≤ _ := mul_le_mul ha (hB j k) (abs_nonneg _) (by positivity)
        _ = g k := by dsimp [g]; field_simp <;> ring
        _ ≤ _ := by linarith [hf0 k]
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s := Finset.range (min i j+1)); intro k hk
    exact if_neg (fun h => hk (Finset.mem_range.mpr h))
  have hfs : (∑' k, f k) = M*low := by
    rw [tsum_eq_sum (s := Finset.range (min i j+1)) (fun k hk => by
      exact if_neg (fun h => hk (Finset.mem_range.mpr h)))]
    calc
      _ = ∑ k ∈ Finset.range (min i j+1), low := by
        apply Finset.sum_congr rfl; intro k hk
        exact if_pos (Finset.mem_range.mp hk)
      _ = _ := by simp [M]
  obtain ⟨hg',hgb⟩ := xuNat_kernel_convolution (x+1) 1 (by linarith) (by norm_num) i j
  have hg : Summable g := hg'.mul_left _
  have hgs : (∑' k, g k) ≤ 192*C*Y*F := by
    dsimp [g]; rw [tsum_mul_left]
    have hcoeff : 0 ≤ 2*C*Y*L/r := by positivity
    have hden : (r+1+d)/2 ≤ x+1+1+d := by linarith [abs_nonneg ((i : ℝ)-(j : ℝ))]
    have hlog : 1/(x+1) ≤ 1 := by
      apply (div_le_iff₀ (by linarith : 0 < x+1)).2
      linarith
    rw [abs_sub_comm (j : ℝ) (i : ℝ)] at hgb
    calc
      _ ≤ (2*C*Y*L/r)*(12*(1/(x+1)+1/1)/(x+1+1+d)^2) :=
        mul_le_mul_of_nonneg_left hgb hcoeff
      _ ≤ (2*C*Y*L/r)*(24/((r+1+d)/2)^2) := by
        apply mul_le_mul_of_nonneg_left _ hcoeff
        gcongr
        linarith
      _ = _ := by
        dsimp [F,L,d]; field_simp
        ring
  have hfl : M*low ≤ 128*C^2*F := by
    have hprod : M^2*(r+1+d)^2 ≤ 4*I^2*J^2 := by
      rcases le_total i j with hij | hji
      · have hIJ : I ≤ J := by dsimp [I,J]; exact_mod_cast Nat.add_le_add_right hij 1
        have he : M = I := by simp [M,I,min_eq_left hij]
        have hd' : d = J-I := by dsimp [d,I,J]; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij) : (i : ℝ)-(j : ℝ) ≤ 0)] <;> ring
        rw [he,hd']; have hb : r+1+(J-I) ≤ 2*J := by linarith
        calc
          _ ≤ I^2*(2*J)^2 := by gcongr
          _ = _ := by ring
      · have hJI : J ≤ I := by dsimp [I,J]; exact_mod_cast Nat.add_le_add_right hji 1
        have he : M = J := by simp [M,J,min_eq_right hji]
        have hd' : d = I-J := by
          dsimp [d,I,J]; rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]
          ring
        rw [he,hd']; have hb : r+1+(I-J) ≤ 2*I := by linarith
        calc
          _ ≤ J^2*(2*I)^2 := by gcongr
          _ = _ := by ring
    have hfrac : M/(I^2*J^2) ≤ 4/(r*(r+1+d)^2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hmr : M*r ≤ M^2 := by nlinarith [mul_nonneg hM0.le (sub_nonneg.mpr hrM)]
      calc
        _ = (M*r)*(r+1+d)^2 := by ring
        _ ≤ M^2*(r+1+d)^2 := mul_le_mul_of_nonneg_right hmr (sq_nonneg _)
        _ ≤ _ := by convert hprod using 1 <;> ring
    calc
      _ = 32*C^2*(M/(I^2*J^2)) := by dsimp [low]; ring
      _ ≤ 32*C^2*(4/(r*(r+1+d)^2)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ 128*C^2*F := by
        dsimp [F]
        calc
          _ = 128*C^2*(1/(r*(r+1+d)^2)) := by ring
          _ ≤ _ := by gcongr
  have habs : Summable (fun k => |A i k*B j k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpoint (hf.add hg)
  refine ⟨habs,?_⟩
  calc
    _ ≤ ∑' k, (f k+g k) := habs.tsum_le_tsum hpoint (hf.add hg)
    _ = (∑' k, f k)+(∑' k, g k) := hf.tsum_add hg
    _ ≤ 128*C^2*F+192*C*Y*F := add_le_add (by rw [hfs]; exact hfl) hgs
    _ = _ := by ring
private theorem xuMatrix_propagation (H : ℝ → ℕ → ℕ → ℝ) (q₀ C A : ℝ)
    (hq₀ : 0 ≤ q₀) (hC : 0 < C) (hA : 0 ≤ A)
    (hdec : ∀ t i j, |t| ≤ q₀ → |H t i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2)
    (hsym : ∀ t i j, H t i j = H t j i)
    (hinit : ∀ i j, let r : ℝ := (min i j+1 : ℕ)
      |H 0 (i+1) (j+1)-H 0 i j| ≤ A*((1+Real.log r)/(r*(r+1+|(i : ℝ)-(j : ℝ)|)^2)))
    (hflow : ∀ t i j,
      Summable (fun k : ℕ => H t i k*H t j k) ∧
      HasDerivAt (fun v => H v i j)
      ((∑' k : ℕ, H t i k*H t j k) -
        (∑ k ∈ Finset.range i, H t i k*H t j k) -
        (∑ k ∈ Finset.range j, H t i k*H t j k) -
        (H t i i+H t j j)*H t i j/2) t) :
    ∃ B : ℝ, 0 < B ∧ ∀ t i j, |t| ≤ q₀ → i ≤ j →
      |H t (i+1) (j+1)-H t i j| ≤ B*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+1)^2) := by
  let K := 260*C^2+384*C
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨B,hB,huniform⟩ := xuUniform_flow q₀ K A hq₀ hK hA
  let Δ := fun t i j => H t (i+1) (j+1)-H t i j
  let r := fun N i j : ℕ => ((min (min i j+1) N : ℕ) : ℝ)
  let F := fun N i j : ℕ => (1+Real.log (r N i j))/(r N i j*(r N i j+1+|(i : ℝ)-(j : ℝ)|)^2)
  have hr (N : ℕ) (hN : 1 ≤ N) (i j : ℕ) : 1 ≤ r N i j := by
    dsimp [r]; exact_mod_cast le_min (by omega : 1 ≤ min i j+1) hN
  have hr0 (N : ℕ) (hN : 1 ≤ N) (i j : ℕ) : 0 < r N i j := by linarith [hr N hN i j]
  have hF (N : ℕ) (hN : 1 ≤ N) (i j : ℕ) : 0 < F N i j := by
    have h := hr0 N hN i j; have hl := Real.log_nonneg (hr N hN i j)
    dsimp only [F]; positivity
  have hFs (N i j : ℕ) : F N i j = F N j i := by
    dsimp [F,r]; rw [min_comm i j,abs_sub_comm (i : ℝ) (j : ℝ)]
  have hΔ (t : ℝ) (ht : |t| ≤ q₀) (i j : ℕ) :
      |Δ t i j| ≤ 2*C/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
    dsimp [Δ]; have h := hdec t (i+1) (j+1) ht
    push_cast at h; rw [show (i : ℝ)+1-((j : ℝ)+1) = (i : ℝ)-(j : ℝ) by ring] at h
    calc
      _ ≤ |H t (i+1) (j+1)|+|H t i j| := abs_sub _ _
      _ ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2+C/(1+|(i : ℝ)-(j : ℝ)|)^2 :=
        add_le_add h (hdec t i j ht)
      _ = _ := by ring
  have hshift (N : ℕ) (hN : 1 ≤ N) (t Y : ℝ) (ht : |t| ≤ q₀) (hY : 0 ≤ Y)
      (hDY : ∀ i j, |Δ t i j| ≤ Y*F N i j) (i j : ℕ) :
      |deriv (fun v => Δ v i j) t| ≤ K*(1+Y)*F N i j := by
    let w := fun k : ℕ =>
      1-(if k < i then (1 : ℝ) else 0)-(if k < j then 1 else 0)-
        (if k = i then 1/2 else 0)-(if k = j then 1/2 else 0)
    let u := fun k : ℕ => Δ t i k*H t (j+1) (k+1)
    let v := fun k : ℕ => H t i k*Δ t j k
    have hdec' (l k : ℕ) : |H t (l+1) (k+1)| ≤ C/(1+|(l : ℝ)-(k : ℝ)|)^2 := by
      have h := hdec t (l+1) (k+1) ht; push_cast at h
      rw [show (l : ℝ)+1-((k : ℝ)+1) = (l : ℝ)-(k : ℝ) by ring] at h
      exact h
    obtain ⟨hu,hub⟩ := xuShift_product_bound (Δ t) (fun l k => H t (l+1) (k+1)) C Y hC.le hY N hN
      (hΔ t ht) hdec' hDY i j
    obtain ⟨hv',hvb'⟩ := xuShift_product_bound (Δ t) (H t) C Y hC.le hY N hN
      (hΔ t ht) (fun l k => hdec t l k ht) hDY j i
    change Summable (fun k => |u k|) at hu; change (∑' k, |u k|) ≤ (128*C^2+192*C*Y)*F N i j at hub
    have hv : Summable (fun k => |v k|) := by simpa only [v,mul_comm] using hv'
    have hvb : (∑' k, |v k|) ≤ (128*C^2+192*C*Y)*F N i j := by
      rw [hFs N i j]; simpa only [v,mul_comm,F,r] using hvb'
    have hd := (xuShift_flow H t i j (fun l m => (hflow t l m).1)
      (fun l m => (hflow t l m).2) (hsym t)).2
    change HasDerivAt (fun z => Δ z i j)
      (-H t (i+1) 0*H t (j+1) 0+∑' k, w k*(u k+v k)) t at hd
    have hp (k : ℕ) : |w k*(u k+v k)| ≤ |u k|+|v k| := by
      rw [abs_mul]
      calc
        _ ≤ 1*|u k+v k| := mul_le_mul_of_nonneg_right (xuSigned_weight_abs i j k) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact abs_add_le _ _
    have hsum := Summable.of_nonneg_of_le (fun k => abs_nonneg (w k*(u k+v k))) hp (hu.add hv)
    have hts : |∑' k, w k*(u k+v k)| ≤ (256*C^2+384*C*Y)*F N i j := by
      calc
        _ ≤ ∑' k, |w k*(u k+v k)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
            (f := fun k => w k*(u k+v k)) (by simpa only [Real.norm_eq_abs] using hsum)
        _ ≤ ∑' k, (|u k|+|v k|) := hsum.tsum_le_tsum hp (hu.add hv)
        _ = (∑' k, |u k|)+(∑' k, |v k|) := hu.tsum_add hv
        _ ≤ (128*C^2+192*C*Y)*F N i j+(128*C^2+192*C*Y)*F N i j := add_le_add hub hvb
        _ = _ := by ring
    have hbound : |H t (i+1) 0*H t (j+1) 0| ≤ 4*C^2*F N i j := by
      have hi : |H t (i+1) 0| ≤ C/((i : ℝ)+2)^2 := by
        have h := hdec t (i+1) 0 ht; push_cast at h
        rw [sub_zero,abs_of_nonneg (show 0 ≤ (i : ℝ)+1 by positivity),show 1+((i : ℝ)+1) = (i : ℝ)+2 by ring] at h
        exact h
      have hj : |H t (j+1) 0| ≤ C/((j : ℝ)+2)^2 := by
        have h := hdec t (j+1) 0 ht; push_cast at h
        rw [sub_zero,abs_of_nonneg (show 0 ≤ (j : ℝ)+1 by positivity),show 1+((j : ℝ)+1) = (j : ℝ)+2 by ring] at h
        exact h
      let R := r N i j; have hR1 := hr N hN i j
      have hR0 := hr0 N hN i j
      have hRi : R ≤ (i : ℝ)+1 := by
        dsimp [R,r]
        exact_mod_cast (min_le_left (min i j+1) N).trans (Nat.add_le_add_right (Nat.min_le_left i j) 1)
      have hRj : R ≤ (j : ℝ)+1 := by
        dsimp [R,r]
        exact_mod_cast (min_le_left (min i j+1) N).trans (Nat.add_le_add_right (Nat.min_le_right i j) 1)
      have hprod : R*(R+1+|(i : ℝ)-(j : ℝ)|)^2 ≤ ((i : ℝ)+2)^2*((j : ℝ)+2)^2 := by
        rcases le_total i j with hij | hji
        · have hIJ : (i : ℝ) ≤ j := by exact_mod_cast hij
          rw [abs_of_nonpos (sub_nonpos.mpr hIJ)]
          have h₁ : R ≤ ((i : ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
          have h₂ : R+1+ -((i : ℝ)-(j : ℝ)) ≤ (j : ℝ)+2 := by linarith
          gcongr <;> linarith
        · have hJI : (j : ℝ) ≤ i := by exact_mod_cast hji
          rw [abs_of_nonneg (sub_nonneg.mpr hJI)]
          have h₁ : R ≤ ((j : ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have h₂ : R+1+((i : ℝ)-(j : ℝ)) ≤ (i : ℝ)+2 := by linarith
          rw [mul_comm (((i : ℝ)+2)^2)]
          gcongr <;> linarith
      have hlog := Real.log_nonneg hR1; rw [abs_mul]
      calc
        _ ≤ (C/((i : ℝ)+2)^2)*(C/((j : ℝ)+2)^2) := mul_le_mul hi hj (abs_nonneg _) (by positivity)
        _ = C^2/(((i : ℝ)+2)^2*((j : ℝ)+2)^2) := by rw [div_mul_div_comm,← pow_two]
        _ ≤ C^2/(R*(R+1+|(i : ℝ)-(j : ℝ)|)^2) := by gcongr
        _ ≤ 4*C^2*F N i j := by
          change _ ≤ 4*C^2*((1+Real.log R)/(R*(R+1+|(i : ℝ)-(j : ℝ)|)^2)); rw [← mul_div_assoc]
          gcongr
          nlinarith
    rw [hd.deriv]
    calc
      _ ≤ |H t (i+1) 0*H t (j+1) 0|+|∑' k, w k*(u k+v k)| := by
        simpa only [neg_mul,abs_neg] using abs_add_le (-(H t (i+1) 0*H t (j+1) 0)) (∑' k, w k*(u k+v k))
      _ ≤ (4*C^2)*F N i j+(256*C^2+384*C*Y)*F N i j := add_le_add hbound hts
      _ = (260*C^2+384*C*Y)*F N i j := by ring
      _ ≤ K*(1+Y)*F N i j := by
        have h := hF N hN i j; apply mul_le_mul_of_nonneg_right _ h.le
        dsimp [K]; nlinarith [mul_nonneg (sq_nonneg C) hY]
  have htrunc (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : |t| ≤ q₀) (i j : ℕ) :
      |Δ t i j| ≤ B*F N i j := by
    let f := fun i j t => Δ t i j/F N i j
    have hfB : ∃ M : ℝ, ∀ i j t, |t| ≤ q₀ → |f i j t| ≤ M := by
      refine ⟨2*C*(N : ℝ)*((N : ℝ)+1)^2,?_⟩; intro l k u hu
      have hpos := hF N hN l k; have hrp := hr0 N hN l k
      have hrl := hr N hN l k; let d := |(l : ℝ)-(k : ℝ)|
      let R := r N l k
      have hRN : R ≤ (N : ℝ) := by dsimp [R,r]; exact_mod_cast min_le_right (min l k+1) N
      have hlog := Real.log_nonneg hrl
      have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hdist : R+1+d ≤ ((N : ℝ)+1)*(1+d) := by
        dsimp [d] at *; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (abs_nonneg ((l : ℝ)-(k : ℝ)))]
      dsimp [f]; rw [abs_div,abs_of_pos hpos]
      calc
        _ ≤ (2*C/(1+d)^2)/F N l k := div_le_div_of_nonneg_right (hΔ u hu l k) hpos.le
        _ = (2*C*R*(R+1+d)^2)/((1+d)^2*(1+Real.log R)) := by
          dsimp only [F,R,d]
          field_simp <;> ring
        _ ≤ (2*C*(N : ℝ)*(((N : ℝ)+1)*(1+d))^2)/((1+d)^2*1) := by
          gcongr <;> linarith
        _ = _ := by
          have hd0 : 0 < 1+d := by dsimp [d]; positivity
          field_simp [hd0.ne'] <;> ring
    have hfinit (i j : ℕ) : |f i j 0| ≤ A := by
      have hpos := hF N hN i j; have hrp := hr N hN i j
      have hR : r N i j ≤ ((min i j+1 : ℕ) : ℝ) := by
        dsimp [r]; exact_mod_cast min_le_left (min i j+1) N
      have h := xuLog_kernel_antitone (r N i j) ((min i j+1 : ℕ) : ℝ)
        (1+|(i : ℝ)-(j : ℝ)|) hrp hR (by positivity)
      dsimp [f]; rw [abs_div,abs_of_pos hpos]
      apply (div_le_iff₀ hpos).2; have hc := hinit i j
      exact hc.trans (mul_le_mul_of_nonneg_left (by simpa only [F,add_assoc] using h) hA)
    have hfd (i j : ℕ) (v : ℝ) :
        HasDerivAt (f i j) ((deriv (fun u => Δ u i j) v)/F N i j) v :=
      (((hflow v (i+1) (j+1)).2.sub (hflow v i j).2).differentiableAt.hasDerivAt).div_const _
    have hfdiff (i j : ℕ) (v : ℝ) : DifferentiableAt ℝ (f i j) v := (hfd i j v).differentiableAt
    have hfderiv (v Y : ℝ) (hv : |v| ≤ q₀) (hY : 0 ≤ Y)
        (hy : ∀ i j, |f i j v| ≤ Y) (i j : ℕ) :
        |deriv (f i j) v| ≤ K*(1+Y) := by
      have hDY (l k : ℕ) : |Δ v l k| ≤ Y*F N l k := by
        have h := hy l k; dsimp [f] at h
        rw [abs_div,abs_of_pos (hF N hN l k)] at h; exact (div_le_iff₀ (hF N hN l k)).1 h
      rw [(hfd i j v).deriv,abs_div,abs_of_pos (hF N hN i j)]
      exact (div_le_iff₀ (hF N hN i j)).2 (hshift N hN v Y hv hY hDY i j)
    have hb := huniform f hfB hfinit hfdiff hfderiv i j t ht; dsimp [f] at hb
    rw [abs_div,abs_of_pos (hF N hN i j)] at hb; exact (div_le_iff₀ (hF N hN i j)).1 hb
  refine ⟨B,hB,?_⟩; intro t i j ht hij
  have h := htrunc (i+1) (by omega) t ht i j
  have he : r (i+1) i j = (i : ℝ)+1 := by simp [r,hij]
  have hd : |(i : ℝ)-(j : ℝ)| = (j : ℝ)-(i : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]
    ring
  dsimp only [F] at h; rw [he,hd,show (i : ℝ)+1+1+((j : ℝ)-(i : ℝ)) = (j : ℝ)+2 by ring] at h
  apply h.trans; rw [mul_div_assoc]
  have hlog := Real.log_nonneg (show 1 ≤ (i : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
  gcongr <;> norm_num

open Polynomial in
private theorem xuWeighted_projection_pair (w f : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (hf : Continuous f)
    (P : ℕ → Polynomial ℝ) (hP : ∀ j, IsMonicOfDegree (P j) j)
    (hOrth : ∀ i j, i ≠ j →
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume) = 0)
    (hNorm : ∀ j, 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume)
    (m : ℕ) (R : Polynomial ℝ) (hR : R = 0 ∨ R.natDegree < m) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, f x*R.eval x*w x ∂volume) =
      ∑ j ∈ Finset.range m,
        ((∫ x in Set.Ioo (-1 : ℝ) 1, f x*(P j).eval x*w x ∂volume)/
          (∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume))*
        (∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x*R.eval x*w x ∂volume) := by
  classical
  let B (g : ℝ → ℝ) (hg : Continuous g) : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun R => ∫ x in Set.Ioo (-1 : ℝ) 1, g x*R.eval x*w x ∂volume
      map_add' := by
        intro R S; simp only [eval_add,mul_add,add_mul]
        exact integral_add (xuIntegrable_weighted (hg.mul R.continuous) hw)
          (xuIntegrable_weighted (hg.mul S.continuous) hw)
      map_smul' := by
        intro c R; simp only [smul_eq_C_mul,eval_mul,eval_C,RingHom.id_apply,smul_eq_mul]
        rw [show (fun x => g x*(c*R.eval x)*w x) =
          (fun x => c*(g x*R.eval x*w x)) from funext (fun x => by ring),
          integral_const_mul] }
  let S : Polynomial.Sequence ℝ := ⟨P,fun j =>
    (degree_eq_natDegree (hP j).monic.ne_zero).trans (by rw [(hP j).natDegree_eq])⟩
  let c := fun j => B f hf (P j)/(∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume)
  let A := B f hf - ∑ j ∈ Finset.range m, c j • B ((P j).eval) (P j).continuous
  have hker (i : ℕ) (hi : i < m) : P i ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker]; simp only [A,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · change B f hf (P i) - c i*(∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P i).eval x*w x ∂volume) = 0
      simp_rw [← pow_two]; dsimp [c]
      rw [div_mul_cancel₀ _ (hNorm i).ne',sub_self]
    · intro j hj hji
      change c j*(∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x*(P i).eval x*w x ∂volume) = 0
      rw [hOrth j i hji,mul_zero]
  have hspan : Submodule.span ℝ (S '' Set.Iio m) = degreeLT ℝ m :=
    S.span_degreeLT (fun i hi => by
      change IsUnit (P i).leadingCoeff; rw [(hP i).monic]
      exact isUnit_one)
  have hle : Submodule.span ℝ (S '' Set.Iio m) ≤ LinearMap.ker A :=
    Submodule.span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact hker i hi)
  rw [hspan] at hle
  have hr : R ∈ degreeLT ℝ m := by
    rcases hR with rfl | h
    · exact Submodule.zero_mem _
    · exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast h))
  have h := LinearMap.mem_ker.mp (hle hr)
  simp only [A,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at h; exact sub_eq_zero.mp h
open Polynomial in
private theorem xuWeighted_parseval (w f : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (hf : Continuous f)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (P : ℕ → Polynomial ℝ) (hP : ∀ j, IsMonicOfDegree (P j) j)
    (hOrth : ∀ i j, i ≠ j →
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume) = 0)
    (hNorm : ∀ j, 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume) :
    HasSum (fun j : ℕ =>
      (∫ x in Set.Ioo (-1 : ℝ) 1, f x*(P j).eval x*w x ∂volume)^2/
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume))
      (∫ x in Set.Ioo (-1 : ℝ) 1, f x^2*w x ∂volume) := by
  classical
  let I := ∫ x in Set.Ioo (-1 : ℝ) 1, f x^2*w x ∂volume
  let h := fun j => ∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume
  let c := fun j => ∫ x in Set.Ioo (-1 : ℝ) 1, f x*(P j).eval x*w x ∂volume
  let A := fun m => ∑ j ∈ Finset.range m, (c j)^2/h j
  have hpos (j : ℕ) : 0 < h j := hNorm j
  have hSS (m : ℕ) : A m ≤ I := by
    let S := ∑ j ∈ Finset.range m, C (c j/h j)*P j
    have hS : S = 0 ∨ S.natDegree < m := by
      by_cases hm : m = 0
      · left; simp [S,hm]
      · right
        apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hm); apply natDegree_sum_le_of_forall_le
        intro j hj
        exact (natDegree_C_mul_le _ _).trans (by rw [(hP j).natDegree_eq]; exact Nat.le_pred_of_lt (Finset.mem_range.mp hj))
    have hcross (j : ℕ) (hj : j < m) :
        (∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x*S.eval x*w x ∂volume) = c j := by
      simp only [S,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,Finset.sum_mul]
      rw [integral_finsetSum _ (fun k _ => xuIntegrable_weighted (by fun_prop) hw),
        Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · rw [show (fun x => (P j).eval x*(c j/h j*(P j).eval x)*w x) =
          fun x => (c j/h j)*((P j).eval x^2*w x) from funext (fun x => by ring),
          integral_const_mul]
        change c j/h j*h j = c j; exact div_mul_cancel₀ _ (hpos j).ne'
      · intro k hk hkj
        rw [show (fun x => (P j).eval x*(c k/h k*(P k).eval x)*w x) =
          fun x => (c k/h k)*((P j).eval x*(P k).eval x*w x) from funext (fun x => by ring),
          integral_const_mul,hOrth j k hkj.symm,mul_zero]
    have hfs : (∫ x in Set.Ioo (-1 : ℝ) 1, f x*S.eval x*w x ∂volume) = A m := by
      rw [xuWeighted_projection_pair w f hw hf P hP hOrth hNorm m S hS]; dsimp [A]
      apply Finset.sum_congr rfl; intro j hj
      rw [hcross j (Finset.mem_range.mp hj)]; change c j/h j*c j = c j^2/h j
      ring
    have hss : (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2*w x ∂volume) = A m := by
      simp_rw [pow_two]; rw [xuWeighted_projection_pair w S.eval hw S.continuous P hP hOrth hNorm m S hS]
      dsimp [A]; apply Finset.sum_congr rfl
      intro j hj
      rw [show (fun x : ℝ => S.eval x*(P j).eval x*w x) =
        (fun x => (P j).eval x*S.eval x*w x) from funext (fun x => by ring),
        hcross j (Finset.mem_range.mp hj)]
      change c j/h j*c j = c j^2/h j; ring
    have hnon : 0 ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, (f x-S.eval x)^2*w x ∂volume := by
      apply integral_nonneg_of_ae; filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact mul_nonneg (sq_nonneg _) (hw0 x hx)
    rw [show (fun x : ℝ => (f x-S.eval x)^2*w x) =
      fun x => f x^2*w x-2*(f x*S.eval x*w x)+S.eval x^2*w x from funext (fun x => by ring),
      integral_add (show IntegrableOn (fun x => f x^2*w x-2*(f x*S.eval x*w x)) (Set.Ioo (-1 : ℝ) 1) volume from
        (xuIntegrable_weighted (f := fun x => f x^2) (hf.pow 2) hw).sub
        ((xuIntegrable_weighted (f := fun x => f x*S.eval x) (hf.mul S.continuous) hw).const_mul 2))
        (xuIntegrable_weighted (f := fun x => S.eval x^2) (S.continuous.pow 2) hw),
      integral_sub (xuIntegrable_weighted (f := fun x => f x^2) (hf.pow 2) hw)
        ((xuIntegrable_weighted (f := fun x => f x*S.eval x) (hf.mul S.continuous) hw).const_mul 2),
      integral_const_mul,hfs,hss] at hnon
    change 0 ≤ I-2*A m+A m at hnon; linarith
  have hApprox (m : ℕ) (R : Polynomial ℝ) (hR : R = 0 ∨ R.natDegree < m) :
      I-A m ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, (f x-R.eval x)^2*w x ∂volume := by
    let cR := fun j => ∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x*R.eval x*w x ∂volume
    have hfr : (∫ x in Set.Ioo (-1 : ℝ) 1, f x*R.eval x*w x ∂volume) =
        ∑ j ∈ Finset.range m, (c j/h j)*cR j :=
      xuWeighted_projection_pair w f hw hf P hP hOrth hNorm m R hR
    have hrr : (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x^2*w x ∂volume) =
        ∑ j ∈ Finset.range m, (cR j/h j)*cR j := by
      simp_rw [pow_two]; rw [xuWeighted_projection_pair w R.eval hw R.continuous P hP hOrth hNorm m R hR]
      apply Finset.sum_congr rfl; intro j hj
      rw [show (fun x : ℝ => R.eval x*(P j).eval x*w x) =
        (fun x => (P j).eval x*R.eval x*w x) from funext (fun x => by ring)]
    have hineq : 2*(∑ j ∈ Finset.range m, (c j/h j)*cR j)-
        (∑ j ∈ Finset.range m, (cR j/h j)*cR j) ≤ A m := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]; apply Finset.sum_le_sum
      intro j hj; have hnon := div_nonneg (sq_nonneg (c j-cR j)) (hpos j).le
      dsimp [A] at *
      rw [show 2*(c j/h j*cR j)-(cR j/h j*cR j) =
        c j^2/h j-(c j-cR j)^2/h j by ring]
      exact sub_le_self _ hnon
    rw [show (fun x : ℝ => (f x-R.eval x)^2*w x) =
      fun x => f x^2*w x-2*(f x*R.eval x*w x)+R.eval x^2*w x from funext (fun x => by ring),
      integral_add (show IntegrableOn (fun x => f x^2*w x-2*(f x*R.eval x*w x)) (Set.Ioo (-1 : ℝ) 1) volume from
        (xuIntegrable_weighted (f := fun x => f x^2) (hf.pow 2) hw).sub
        ((xuIntegrable_weighted (f := fun x => f x*R.eval x) (hf.mul R.continuous) hw).const_mul 2))
        (xuIntegrable_weighted (f := fun x => R.eval x^2) (R.continuous.pow 2) hw),
      integral_sub (xuIntegrable_weighted (f := fun x => f x^2) (hf.pow 2) hw)
        ((xuIntegrable_weighted (f := fun x => f x*R.eval x) (hf.mul R.continuous) hw).const_mul 2),
      integral_const_mul,hfr,hrr]
    change I-A m ≤ I-2*(∑ j ∈ Finset.range m, c j/h j*cR j)+_; linarith
  change HasSum (fun j => (c j)^2/h j) I
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => div_nonneg (sq_nonneg _) (hpos j).le) _).mpr
  change Filter.Tendsto A Filter.atTop (nhds I); apply tendsto_order.mpr
  constructor
  · intro b hb
    let W := ∫ x in Set.Ioo (-1 : ℝ) 1, w x ∂volume
    have hW : 0 ≤ W := by
      apply integral_nonneg_of_ae; filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact hw0 x hx
    let ε := Real.sqrt ((I-b)/(W+1))
    have he : 0 < ε := Real.sqrt_pos.2 (div_pos (sub_pos.mpr hb) (by positivity))
    obtain ⟨R,hR⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε he
    have herr : (∫ x in Set.Ioo (-1 : ℝ) 1, (f x-R.eval x)^2*w x ∂volume) ≤ ε^2*W := by
      rw [← integral_const_mul]
      apply integral_mono_ae (xuIntegrable_weighted (f := fun x => (f x-R.eval x)^2) ((hf.sub R.continuous).pow 2) hw) (hw.const_mul (ε^2))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      have h := hR x (Set.Ioo_subset_Icc_self hx); rw [abs_sub_comm] at h
      apply mul_le_mul_of_nonneg_right _ (hw0 x hx); rw [← sq_abs (f x-R.eval x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
    have hsmall : ε^2*W < I-b := by
      dsimp [ε]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hb.le) (by positivity)),div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith
    filter_upwards [Filter.eventually_ge_atTop (R.natDegree+1)] with m hm
    have h := hApprox m R (Or.inr (by omega))
    linarith
  · intro b hb
    exact Filter.Eventually.of_forall (fun m => (hSS m).trans_lt hb)
open Polynomial in
open Polynomial in
private theorem xuWeighted_cross_parseval (w f g : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hf : Continuous f) (hg : Continuous g)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (P : ℕ → Polynomial ℝ) (hP : ∀ j, IsMonicOfDegree (P j) j)
    (hOrth : ∀ i j, i ≠ j →
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume) = 0)
    (hNorm : ∀ j, 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume) :
    HasSum (fun j : ℕ =>
      (∫ x in Set.Ioo (-1 : ℝ) 1, f x*(P j).eval x*w x ∂volume)*
      (∫ x in Set.Ioo (-1 : ℝ) 1, g x*(P j).eval x*w x ∂volume)/
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume))
      (∫ x in Set.Ioo (-1 : ℝ) 1, f x*g x*w x ∂volume) := by
  let c (F : ℝ → ℝ) (j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(P j).eval x*w x ∂volume
  let I (F : ℝ → ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, F x^2*w x ∂volume
  let h (j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x^2*w x ∂volume
  have hs (F : ℝ → ℝ) (hF : Continuous F) : HasSum (fun j => c F j^2/h j) (I F) :=
    xuWeighted_parseval w F hw hF hw0 P hP hOrth hNorm
  have hc (j : ℕ) : c (fun x => f x+g x) j = c f j+c g j := by
    dsimp [c]; simp_rw [add_mul]
    rw [integral_add (xuIntegrable_weighted (by fun_prop) hw) (xuIntegrable_weighted (by fun_prop) hw)]
  have hI : I (fun x => f x+g x)-I f-I g =
      2*(∫ x in Set.Ioo (-1 : ℝ) 1, f x*g x*w x ∂volume) := by
    dsimp [I]
    rw [show (fun x => (f x+g x)^2*w x) =
      fun x => f x^2*w x+g x^2*w x+2*(f x*g x*w x) from funext (fun x => by ring),
      integral_add (show IntegrableOn (fun x => f x^2*w x+g x^2*w x) (Set.Ioo (-1 : ℝ) 1) volume from
        (xuIntegrable_weighted (f := fun x => f x^2) (hf.pow 2) hw).add
        (xuIntegrable_weighted (f := fun x => g x^2) (hg.pow 2) hw))
        ((xuIntegrable_weighted (f := fun x => f x*g x) (hf.mul hg) hw).const_mul 2),
      integral_add (xuIntegrable_weighted (f := fun x => f x^2) (hf.pow 2) hw)
        (xuIntegrable_weighted (f := fun x => g x^2) (hg.pow 2) hw),
      integral_const_mul]
    ring
  have hsum := (((hs (fun x => f x+g x) (hf.add hg)).sub (hs f hf)).sub (hs g hg)).mul_left (1/2 : ℝ)
  change HasSum (fun j => c f j*c g j/h j) _; rw [hI] at hsum
  convert hsum using 1
  · ext j
    rw [hc]; ring
  · ring
open Polynomial in
private theorem xuWeighted_eval_derivative (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hc : ∀ i : ℕ, ContDiff ℝ 2 (fun q => (P q).coeff i)) :
    ∃ D : ℝ → Polynomial ℝ,
      (∀ q, D q = 0 ∨ (D q).natDegree < n) ∧
      Continuous (fun y : ℝ × ℝ => (P y.1).eval y.2) ∧
      Continuous (fun y : ℝ × ℝ => (D y.1).eval y.2) ∧
      (∀ q x : ℝ, HasDerivAt (fun t => (P t).eval x) ((D q).eval x) q) := by
  let D (q : ℝ) := ∑ i ∈ Finset.range n, C (deriv (fun q => (P q).coeff i) q)*X^i
  have hD (q x : ℝ) : (D q).eval x = ∑ i ∈ Finset.range n, deriv (fun q => (P q).coeff i) q*x^i := by
    simp [D,eval_finsetSum]
  obtain ⟨hEc,hDc,hEd⟩ := xuMonic_eval_smooth P n hP hc
  refine ⟨D,?_,hEc,?_,?_⟩
  · intro q
    by_cases hn : n = 0
    · left; simp [D,hn]
    · right
      apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn)
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  · simp_rw [hD]
    exact hDc
  · intro q x
    rw [hD]
    exact hEd q x

private theorem xuRecurrence_a_hasDerivAt (h : ℝ → ℕ → ℝ) (H : ℝ → ℕ → ℕ → ℝ)
    (hh : ∀ q n, 0 < h q n) (hd : ∀ q n, HasDerivAt (fun t => h t n) (h q n*H q n n) q)
    (q : ℝ) (n : ℕ) :
    HasDerivAt (fun t => Real.sqrt (h t (n+1)/h t n))
      (Real.sqrt (h q (n+1)/h q n)*(H q (n+1) (n+1)-H q n n)/2) q := by
  have hr := div_pos (hh q (n+1)) (hh q n)
  have hder := ((hd q (n+1)).div (hd q n) (hh q n).ne').sqrt hr.ne'
  convert hder using 1
  have hs : 0 < Real.sqrt (h q (n+1)/h q n) := Real.sqrt_pos.2 hr
  have hsq := Real.sq_sqrt hr.le
  have hsq' := (eq_div_iff (hh q n).ne').mp hsq
  field_simp [(hh q n).ne',hs.ne']
  linear_combination (H q (n+1) (n+1)-H q n n) * hsq'

open Polynomial in
private theorem xuJacobi_monic_family (α δ : ℝ) (W : ℝ → ℝ)
    (ha : -1 < α) (hd : -1 < δ) (hW : XuAnalytic W) :
    ∃ P : ℝ → ℕ → Polynomial ℝ,
      (∀ q n, xuMonicOrthogonal (jacobiAngularWeight α δ W q) n (P q n)) ∧
      (∀ q n, 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*jacobiAngularWeight α δ W q x ∂volume) ∧
      let p (q : ℝ) (n : ℕ) := C (1/Real.sqrt (∫ x in Set.Ioo (-1 : ℝ) 1,
        (P q n).eval x^2*jacobiAngularWeight α δ W q x ∂volume))*P q n
      jacobiAngularOrthonormal α δ W p ∧
        ∀ p', jacobiAngularOrthonormal α δ W p' → p' = p := by
  letI : Fact (XuAnalytic W) := ⟨hW⟩
  have hw (q : ℝ) := xuJacobi_weight_integrable (W := W) α δ q ha hd
  have hc (q : ℝ) := xuJacobi_weight_continuousOn (W := W) α δ q
  have hp (q : ℝ) := xuJacobi_weight_positive α δ W q
  choose P hP using fun q n => xuOrthogonal_exists (hw q) (hc q) (hp q) n
  refine ⟨P,hP,?_,?_⟩
  · intro q n
    exact xuMonic_norm_pos (hw q) (hc q) (hp q) (P q n) (hP q n).1.ne_zero
  · intro p
    have hn (q : ℝ) := xuNormalize_monic (hw q) (hc q) (hp q) (P q) (hP q)
    have hpn : jacobiAngularOrthonormal α δ W p := ⟨fun q => (hn q).1,fun q => (hn q).2⟩
    refine ⟨hpn,?_⟩
    intro p' hp'
    funext q
    exact xuOrthonormal_unique (hw q) (hc q) (hp q) (p' q) (p q) (hp'.1 q) (hpn.1 q)
      (fun i j => (hp'.2 q i j).2) (fun i j => (hpn.2 q i j).2)
open Polynomial in
private theorem xuWeighted_entry_bounds (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (P R : Polynomial ℝ)
    (hP : (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x^2*w x ∂volume) = 1)
    (hR : (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x^2*w x ∂volume) = 1) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, x*P.eval x*R.eval x*w x ∂volume| ≤ 1 := by
  have hi : IntegrableOn (fun x => P.eval x^2*w x) (Set.Ioo (-1 : ℝ) 1) volume :=
    xuIntegrable_weighted (P.continuous.pow 2) hw
  have hj : IntegrableOn (fun x => R.eval x^2*w x) (Set.Ioo (-1 : ℝ) 1) volume :=
    xuIntegrable_weighted (R.continuous.pow 2) hw
  have hk : IntegrableOn (fun x => (P.eval x^2*w x+R.eval x^2*w x)/2) (Set.Ioo (-1 : ℝ) 1) volume :=
    (hi.add hj).div_const 2
  have h := norm_integral_le_of_norm_le hk (f := fun x => x*P.eval x*R.eval x*w x) ?_
  · rw [Real.norm_eq_abs,integral_div,integral_add hi hj,hP,hR] at h
    norm_num at h
    exact h
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (hp x hx)]
    have hx' : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
    have h' : |P.eval x| *|R.eval x| ≤ (P.eval x^2+R.eval x^2)/2 := by
      nlinarith [sq_nonneg (|P.eval x| -|R.eval x|),sq_abs (P.eval x),sq_abs (R.eval x)]
    calc
      _ ≤ 1*|P.eval x| *|R.eval x| *w x := by gcongr; exact hp x hx
      _ ≤ ((P.eval x^2+R.eval x^2)/2)*w x := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right h' (hp x hx)
      _ = _ := by ring

open Polynomial in
private theorem xuJacobi_coefficients_classical (α δ : ℝ) (W : ℝ → ℝ)
    (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ) (hW : XuAnalytic W)
    (p : ℝ → ℕ → Polynomial ℝ) (hp : jacobiAngularOrthonormal α δ W p) :
    let a := jacobiAngularA α δ W p 0
    let b := jacobiAngularB α δ W p 0
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n →
      c ≤ a n ∧ |a n-1/2| ≤ C/(n:ℝ)^2 ∧ |a (n+1)-a n| ≤ C/(n:ℝ)^3 ∧
      |b n| ≤ C/(n:ℝ)^2 ∧ |b (n+1)-b n| ≤ C/(n:ℝ)^3 := by
  letI : Fact (XuAnalytic W) := ⟨hW⟩
  intro a b
  let g (x : ℝ) := (1-x)^α*(1+x)^δ
  have he (x : ℝ) : jacobiAngularWeight α δ W 0 x = g x := by simp [jacobiAngularWeight,evenAngularWeight,g]
  let S := p 0
  have hw : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuJacobi_base_integrable α δ (by linarith) (by linarith)
  have hS (n : ℕ) : (S n).natDegree = n ∧ 0 < (S n).leadingCoeff := hp.1 0 n
  have hO (i j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*g x ∂volume) = if i=j then 1 else 0 := by
    simpa only [S,he] using (hp.2 0 i j).2
  have hwp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g x := by
    intro x hx
    exact (he x ▸ xuJacobi_weight_positive α δ W 0 x hx).le
  have hrec := xuWeighted_normalized_recurrence g hw S hS hO
  have ha' (n : ℕ) : a n = if n=0 then 0 else
      ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S (n-1)).eval x*(S n).eval x*g x ∂volume := by
    cases n with
    | zero => simp [a,jacobiAngularA]
    | succ n => simp [a,jacobiAngularA,S,he]
  have hb' (n : ℕ) : b n = ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S n).eval x^2*g x ∂volume := by
    simp [b,jacobiAngularB,S,he]
  simp only [← ha', ← hb'] at hrec
  obtain ⟨hrec,hrec0,hratio⟩ := hrec
  let P (n : ℕ) := C ((S n).leadingCoeff⁻¹)*S n
  have hP (n : ℕ) : xuMonicOrthogonal g n (P n) := by
    refine ⟨monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (hS n).2.ne'),
      by dsimp only [P]; rw [natDegree_C_mul (inv_ne_zero (hS n).2.ne'),(hS n).1],?_⟩
    intro k hk
    refine ⟨xuIntegrable_weighted (by fun_prop) hw,?_⟩
    have h := xuOrthonormal_lower hw S (fun n => ⟨(hS n).1,leadingCoeff_ne_zero.mp (hS n).2.ne'⟩) hO n (X^k) (by simpa using hk)
    simp only [eval_pow,eval_X] at h
    rw [show (fun x => (P n).eval x*x^k*g x) =
        fun x => (S n).leadingCoeff⁻¹*((S n).eval x*x^k*g x) by ext x; simp [P]; ring, integral_const_mul,h,mul_zero]
  have hSP (n : ℕ) : S n = C (S n).leadingCoeff*P n := by
    dsimp only [P]
    rw [← mul_assoc, ← C_mul,mul_inv_cancel₀ (hS n).2.ne',C_1,one_mul]
  have hrecP := xuMonic_recurrence_from_normalized P S (fun n => (S n).leadingCoeff) a b
    (fun n => (hS n).2) (fun n => (hP n).1) hSP hratio hrec
  have hnorm (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*g x ∂volume) = 1 := by
    simpa [pow_two] using hO n n
  have hAb (n : ℕ) (hn : 1 ≤ n) : 0 < a n ∧ a n ≤ 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    refine ⟨by rw [hratio]; exact div_pos (hS k).2 (hS (k+1)).2,?_⟩
    have h := xuWeighted_entry_bounds g hw hwp (S k) (S (k+1)) (hnorm k) (hnorm (k+1))
    exact (le_abs_self _).trans (by simpa [ha'] using h)
  have hBb (n : ℕ) : |b n| ≤ 1 := by
    simpa only [hb',pow_two,mul_assoc] using xuWeighted_entry_bounds g hw hwp (S n) (S n) (hnorm n) (hnorm n)
  obtain ⟨hbf,haf⟩ := xuJacobi_recurrence_formula α δ ha hd P hP a b hrecP
  obtain ⟨K,hK,hK'⟩ := xuJacobi_squared_bounds (α+δ) (α-δ) (by linarith) a b
    (fun n hn => by simpa only [add_assoc] using hbf n hn)
    (fun n hn => by simpa only [add_assoc] using haf n hn)
  exact xuClassical_bounds_from_squared a b K hK hAb hBb hK'

open Polynomial in
private theorem xuPerturbed_cross_derivative {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)]
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume) (f : ℝ → ℝ) (hf : Continuous f)
    (P R D E : ℝ → Polynomial ℝ)
    (hPc : Continuous (fun y : ℝ × ℝ => (P y.1).eval y.2))
    (hRc : Continuous (fun y : ℝ × ℝ => (R y.1).eval y.2))
    (hDc : Continuous (fun y : ℝ × ℝ => (D y.1).eval y.2))
    (hEc : Continuous (fun y : ℝ × ℝ => (E y.1).eval y.2))
    (hPd : ∀ q x : ℝ, HasDerivAt (fun t => (P t).eval x) ((D q).eval x) q)
    (hRd : ∀ q x : ℝ, HasDerivAt (fun t => (R t).eval x) ((E q).eval x) q) (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1,
      f x*(P t).eval x*(R t).eval x*(g x*evenAngularWeight U₀ t x) ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1,
        f x*((D q).eval x*(R q).eval x+(P q).eval x*(E q).eval x+
          (P q).eval x*(R q).eval x*Real.log (evenAngularWeight U₀ 1 x))*(g x*evenAngularWeight U₀ q x) ∂volume) q := by
  let F := fun t x => f x*(P t).eval x*(R t).eval x
  let G := fun t x => f x*((D t).eval x*(R t).eval x+(P t).eval x*(E t).eval x)
  have hF : Continuous (Function.uncurry F) := ((hf.comp continuous_snd).mul hPc).mul hRc
  have hG : Continuous (Function.uncurry G) :=
    (hf.comp continuous_snd).mul ((hDc.mul hRc).add (hPc.mul hEc))
  have hh := xuPerturbed_integral_hasDerivAt (U₀ := U₀) g hg F G hF hG (fun t x => by
    have h := ((hPd t x).mul (hRd t x)).const_mul (f x)
    convert h using 1
    funext y
    dsimp [F]; ring) q
  convert hh using 1
  congr 1
  ext x
  dsimp [F,G]
  ring

open Polynomial in
private theorem xuPerturbed_matrix_flow {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)] (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (hgc : ContinuousOn g (Set.Ioo (-1 : ℝ) 1))
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < g x)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(g x*evenAngularWeight U₀ q x) ∂volume = 0)
    (q : ℝ) (i j : ℕ) :
    let w := fun t x => g x*evenAngularWeight U₀ t x; let V := fun x => Real.log (evenAngularWeight U₀ 1 x)
    let h := fun t l => ∫ x in Set.Ioo (-1 : ℝ) 1, (P t l).eval x^2*w t x ∂volume
    let H := fun t i j => (∫ x in Set.Ioo (-1 : ℝ) 1,
      V x*(P t i).eval x*(P t j).eval x*w t x ∂volume)/Real.sqrt (h t i*h t j)
    Summable (fun k : ℕ => H q i k*H q j k) ∧
    HasDerivAt (fun t => H t i j)
      ((∑' k : ℕ, H q i k*H q j k) -
        (∑ k ∈ Finset.range i, H q i k*H q j k) -
        (∑ k ∈ Finset.range j, H q i k*H q j k) -
        (H q i i+H q j j)*H q i j/2) q := by
  intro w V h H
  have hw (t : ℝ) : IntegrableOn (w t) (Set.Ioo (-1 : ℝ) 1) volume := xuPerturbed_weight_integrable hg t
  have hwc (t : ℝ) : ContinuousOn (w t) (Set.Ioo (-1 : ℝ) 1) :=
    hgc.mul (xuWeight_continuous (U₀ := U₀) t).continuousOn
  have hwp (t : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) : 0 < w t x :=
    mul_pos (hp x hx) ((xuWeight_pos (U₀ := U₀)) t x)
  have hVc : Continuous V := ((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne')
  have hh (t : ℝ) (j : ℕ) : 0 < h t j :=
    xuMonic_norm_pos (hw t) (hwc t) (hwp t) (P t j) (hP t j).monic.ne_zero
  have hort (t : ℝ) (i j : ℕ) (hij : i ≠ j) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P t i).eval x*(P t j).eval x*w t x ∂volume) = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · have h := hO t j (P t i) (by rw [(hP t i).natDegree_eq]; exact hij)
      simpa only [w,← mul_assoc,mul_comm ((P t i).eval _)] using h
    · simpa only [w,← mul_assoc] using hO t i (P t j) (by rw [(hP t j).natDegree_eq]; exact hij)
  have hcoeff (j k : ℕ) : ContDiff ℝ 2 (fun q => (P q j).coeff k) := by
    apply xuWeighted_coeff_smooth w hw hwc hwp _ j (fun q => P q j) (fun q => hP q j) (fun q => hO q j)
    intro l
    have hm := xuWeighted_moment_smooth (U₀ := U₀) g hg l
    simpa only [w,mul_assoc] using hm
  choose D hD hPc hDc hPd using fun j : ℕ =>
    xuWeighted_eval_derivative j (fun t => P t j) (fun t => hP t j) (hcoeff j)
  let c := fun t i j => ∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P t i).eval x*(P t j).eval x*w t x ∂volume
  have hder (n j : ℕ) (hj : j < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (D n q).eval x*(P q j).eval x*w q x ∂volume) = -c q n j := by
    have hd := (xuPerturbed_cross_derivative (U₀ := U₀)) g hg (fun _ : ℝ => 1) continuous_const
      (fun t => P t n) (fun t => P t j) (D n) (D j) (hPc n) (hPc j) (hDc n) (hDc j)
      (hPd n) (hPd j) q
    have hzero : (fun t : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 : ℝ)*(P t n).eval x*(P t j).eval x*(g x*evenAngularWeight U₀ t x) ∂volume) = fun _ => 0 := by
      ext t; simpa only [one_mul,w,← mul_assoc] using hort t n j (ne_of_gt hj)
    rw [hzero] at hd; have hz := hd.unique (hasDerivAt_const q (0 : ℝ))
    have hz₂ : (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*(D j q).eval x*w q x ∂volume) = 0 := by
      rcases hD j q with hzero | hdeg
      · simp [hzero]
      · simpa only [w,← mul_assoc] using hO q n (D j q) (hdeg.trans hj)
    have he : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (1 : ℝ)*((D n q).eval x*(P q j).eval x+(P q n).eval x*(D j q).eval x+
        (P q n).eval x*(P q j).eval x*Real.log (evenAngularWeight U₀ 1 x))*(g x*evenAngularWeight U₀ q x) ∂volume) =
      (∫ x in Set.Ioo (-1 : ℝ) 1, (D n q).eval x*(P q j).eval x*w q x ∂volume)+
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*(D j q).eval x*w q x ∂volume)+c q n j := by
      rw [show (fun x : ℝ => (1 : ℝ)*((D n q).eval x*(P q j).eval x+(P q n).eval x*(D j q).eval x+
          (P q n).eval x*(P q j).eval x*Real.log (evenAngularWeight U₀ 1 x))*(g x*evenAngularWeight U₀ q x)) =
          fun x => (D n q).eval x*(P q j).eval x*w q x+
            (P q n).eval x*(D j q).eval x*w q x+V x*(P q n).eval x*(P q j).eval x*w q x
          from funext (fun x => by dsimp [V,w]; ring)]
      rw [integral_add (show IntegrableOn (fun x => (D n q).eval x*(P q j).eval x*w q x+
        (P q n).eval x*(D j q).eval x*w q x) (Set.Ioo (-1 : ℝ) 1) volume from
        (xuIntegrable_weighted (f := fun x => (D n q).eval x*(P q j).eval x) (by fun_prop) (hw q)).add
        (xuIntegrable_weighted (f := fun x => (P q n).eval x*(D j q).eval x) (by fun_prop) (hw q)))
        (xuIntegrable_weighted (by fun_prop) (hw q)),
        integral_add (xuIntegrable_weighted (by fun_prop) (hw q)) (xuIntegrable_weighted (by fun_prop) (hw q))]
    rw [he,hz₂,add_zero] at hz; linarith
  have hproj (l m : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1,
      V x*(P q l).eval x*(D m q).eval x*w q x ∂volume) =
      -(∑ k ∈ Finset.range m, c q l k*c q m k/h q k) := by
    rw [xuWeighted_projection_pair (w q) (fun x => V x*(P q l).eval x) (hw q)
      (hVc.mul (P q l).continuous) (P q) (hP q) (hort q) (hh q) m (D m q) (hD m q)]
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl
    intro k hk
    rw [show (fun x : ℝ => (P q k).eval x*(D m q).eval x*w q x) =
      (fun x => (D m q).eval x*(P q k).eval x*w q x) from funext (fun x => by ring),
      hder m k (Finset.mem_range.mp hk)]
    change c q l k/h q k*(-c q m k) = _; ring
  let I := ∫ x in Set.Ioo (-1 : ℝ) 1, (V x*(P q i).eval x)*(V x*(P q j).eval x)*w q x ∂volume
  let S (m : ℕ) := ∑ k ∈ Finset.range m, c q i k*c q j k/h q k
  have hcd : HasDerivAt (fun t => c t i j) (I-S i-S j) q := by
    have hd := (xuPerturbed_cross_derivative (U₀ := U₀)) g hg V hVc (fun t => P t i) (fun t => P t j) (D i) (D j)
      (hPc i) (hPc j) (hDc i) (hDc j) (hPd i) (hPd j) q
    have he : (∫ x in Set.Ioo (-1 : ℝ) 1,
      V x*((D i q).eval x*(P q j).eval x+(P q i).eval x*(D j q).eval x+
        (P q i).eval x*(P q j).eval x*Real.log (evenAngularWeight U₀ 1 x))*(g x*evenAngularWeight U₀ q x) ∂volume) =
      I-S i-S j := by
      rw [show (fun x : ℝ => V x*((D i q).eval x*(P q j).eval x+(P q i).eval x*(D j q).eval x+
          (P q i).eval x*(P q j).eval x*Real.log (evenAngularWeight U₀ 1 x))*(g x*evenAngularWeight U₀ q x)) =
          fun x => (V x*(P q i).eval x)*(V x*(P q j).eval x)*w q x+
            V x*(P q j).eval x*(D i q).eval x*w q x+
            V x*(P q i).eval x*(D j q).eval x*w q x
          from funext (fun x => by dsimp [V,w]; ring),
        integral_add (show IntegrableOn (fun x => (V x*(P q i).eval x)*(V x*(P q j).eval x)*w q x+
          V x*(P q j).eval x*(D i q).eval x*w q x) (Set.Ioo (-1 : ℝ) 1) volume from
          (xuIntegrable_weighted (f := fun x => (V x*(P q i).eval x)*(V x*(P q j).eval x)) (by fun_prop) (hw q)).add
          (xuIntegrable_weighted (f := fun x => V x*(P q j).eval x*(D i q).eval x) (by fun_prop) (hw q)))
          (xuIntegrable_weighted (by fun_prop) (hw q)),
        integral_add (xuIntegrable_weighted (by fun_prop) (hw q)) (xuIntegrable_weighted (by fun_prop) (hw q)),
        hproj j i,hproj i j]
      have hS : (∑ k ∈ Finset.range i, c q j k*c q i k/h q k) = S i := by
        dsimp [S]; apply Finset.sum_congr rfl
        intro k hk; ring
      rw [hS]; dsimp [I,S]
      ring
    rw [he] at hd
    exact hd
  have hhd (l : ℕ) : HasDerivAt (fun t => h t l) (c q l l) q := by
    convert (xuPerturbed_norm_hasDerivAt (U₀ := U₀)) g hg l (fun t => P t l) (fun t => hP t l) (hcoeff l) (fun t => hO t l) q using 1
    dsimp [c,V,w]
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  let s := fun t k => Real.sqrt (h t k)
  have hs (t : ℝ) (k : ℕ) : 0 < s t k := Real.sqrt_pos.2 (hh t k)
  have hs2 (t : ℝ) (k : ℕ) : s t k^2 = h t k := Real.sq_sqrt (hh t k).le
  have heH (t : ℝ) (l m : ℕ) : H t l m = c t l m/(s t l*s t m) := by
    dsimp [H,c,s]; rw [Real.sqrt_mul (hh t l).le]
  have hsd (k : ℕ) : HasDerivAt (fun t => s t k) (c q k k/(2*s q k)) q :=
    (hhd k).sqrt (hh q k).ne'
  have hpar := xuWeighted_cross_parseval (w q) (fun x => V x*(P q i).eval x)
    (fun x => V x*(P q j).eval x) (hw q) (hVc.mul (P q i).continuous)
    (hVc.mul (P q j).continuous) (fun x hx => (hwp q x hx).le) (P q) (hP q) (hort q) (hh q)
  change HasSum (fun k => c q i k*c q j k/h q k) I at hpar
  have hprod (k : ℕ) : H q i k*H q j k =
      (c q i k*c q j k/h q k)/(s q i*s q j) := by
    rw [heH,heH,← hs2 q k]; field_simp [(hs q i).ne',(hs q j).ne',(hs q k).ne']
  have hsum : HasSum (fun k => H q i k*H q j k) (I/(s q i*s q j)) := by
    convert hpar.div_const (s q i*s q j) using 1
    ext k; exact hprod k
  refine ⟨hsum.summable,?_⟩
  have hS (m : ℕ) : (∑ k ∈ Finset.range m, H q i k*H q j k) = S m/(s q i*s q j) := by
    simp_rw [hprod]; rw [Finset.sum_div]
  have hH := hcd.div ((hsd i).mul (hsd j)) (mul_ne_zero (hs q i).ne' (hs q j).ne'); rw [hsum.tsum_eq,hS,hS]
  simp_rw [heH]
  convert hH using 1
  simp only [Pi.mul_apply]; field_simp [ne_of_gt (hs q i),ne_of_gt (hs q j)]


open Polynomial in
private theorem xuDivided_difference (P : Polynomial ℝ) (z : ℝ) :
    ∃ R : Polynomial ℝ, (R = 0 ∨ R.natDegree < P.natDegree) ∧
      ∀ x : ℝ, (z-x)*R.eval x = P.eval z-P.eval x := by
  let F := P-C (P.eval z); have hz : F.IsRoot z := by simp [F,IsRoot]
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr hz; refine ⟨R,?_,?_⟩
  · by_cases hr : R = 0
    · exact Or.inl hr
    · right
      have hd : F.natDegree ≤ P.natDegree := by
        dsimp [F]; exact (natDegree_sub_le P (C (P.eval z))).trans (by simp)
      rw [hR,natDegree_mul (X_sub_C_ne_zero z) hr,natDegree_X_sub_C] at hd; omega
  · intro x
    have h := congrArg (eval x) hR; simp only [F,eval_sub,eval_mul,eval_C,eval_X] at h
    linarith


private theorem xuResolvent_weighted_integrable {f w : ℝ → ℝ} (hf : Continuous f)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (z : ℝ) (hz : 1 < z) :
    IntegrableOn (fun x => f x*w x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hc : ContinuousOn (fun x : ℝ => z-x) (Set.Icc (-1) 1) := by fun_prop
  have hw' : IntegrableOn w (Set.Icc (-1 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hw
  have h := xuIntegrable_mul_on measurableSet_Icc isCompact_Icc
    (hf.continuousOn.div hc (fun x hx => by linarith [hx.2])) hw'
  have h' := h.mono_set Set.Ioo_subset_Icc_self
  convert h' using 1
  ext x
  change f x*w x/(z-x) = f x/(z-x)*w x
  ring


open Polynomial in
private theorem xuResolvent_offdiag (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x) (P : ℕ → Polynomial ℝ)
    (hd : ∀ i, (P i).natDegree = i)
    (hO : ∀ (i : ℕ) (R : Polynomial ℝ), R.natDegree < i →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*R.eval x*w x ∂volume = 0)
    (t C : ℝ) (ht : 0 < t) (hC : 0 ≤ C)
    (hdiag : ∀ i, (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x^2*w x/(Real.cosh t-x) ∂volume) ≤ C/t)
    (i j : ℕ) (hij : i ≤ j) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x/(Real.cosh t-x) ∂volume| ≤
      2*C/t*Real.exp (-t*((j : ℝ)-(i : ℝ))) := by
  let z := Real.cosh t; let l : ℕ := j-i
  let T := Chebyshev.T ℝ (l : ℤ); have hz : 1 < z := Real.one_lt_cosh.mpr ht.ne'
  have hT : T.natDegree = l := by simp [T,Chebyshev.natDegree_T]
  have hTz : T.eval z = Real.cosh ((l : ℝ)*t) := by simp [T,z,Chebyshev.T_real_cosh]
  have hTz0 : 0 < T.eval z := by rw [hTz]; exact Real.cosh_pos _
  obtain ⟨R,hR,he⟩ := xuDivided_difference T z
  have hzero : (∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x*((P i)*R).eval x*w x ∂volume) = 0 := by
    rcases hR with rfl | hR
    · simp
    · apply hO
      apply natDegree_mul_le.trans_lt; rw [hd i,hT] at *
      dsimp [l] at hR; omega
  have hfactor : T.eval z*(∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x/(z-x) ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, T.eval x*(P i).eval x*(P j).eval x*w x/(z-x) ∂volume := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, T.eval x*(P i).eval x*(P j).eval x*w x/(z-x)+
          (P j).eval x*((P i)*R).eval x*w x ∂volume := by
        apply integral_congr_ae; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hne : z-x ≠ 0 := by linarith [hx.2]
        have h := he x; rw [eval_mul]
        field_simp
        linear_combination -(P i).eval x*(P j).eval x*w x*h
      _ = _ := by
        rw [integral_add (xuResolvent_weighted_integrable (by fun_prop) hw z hz)
          (xuIntegrable_weighted (by fun_prop) hw),hzero,add_zero]
  let f := fun x : ℝ => T.eval x*(P i).eval x*(P j).eval x*w x/(z-x)
  have hA : |∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume| ≤ C/t := by
    calc
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, |f x| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, ((P i).eval x^2*w x/(z-x)+(P j).eval x^2*w x/(z-x))/2 ∂volume := by
        have hi := xuResolvent_weighted_integrable ((P i).continuous.pow 2) hw z hz
        have hj := xuResolvent_weighted_integrable ((P j).continuous.pow 2) hw z hz
        have hf : IntegrableOn f (Set.Ioo (-1 : ℝ) 1) volume :=
          xuResolvent_weighted_integrable (by fun_prop) hw z hz
        apply integral_mono_ae hf.abs ((hi.add hj).div_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hxz : 0 < z-x := by linarith [hx.2]
        have hTx : |T.eval x| ≤ 1 := Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
        have hwx := hw0 x hx
        have he : |(P i).eval x| * |(P j).eval x| ≤ ((P i).eval x^2+(P j).eval x^2)/2 := by
          nlinarith [sq_nonneg (|(P i).eval x|-|(P j).eval x|),sq_abs ((P i).eval x),sq_abs ((P j).eval x)]
        dsimp [f]; rw [abs_div,abs_of_pos hxz,abs_mul,abs_mul,abs_mul,abs_of_nonneg hwx]
        calc
          _ ≤ (1*|(P i).eval x| * |(P j).eval x| * w x)/(z-x) := by gcongr
          _ ≤ (((P i).eval x^2+(P j).eval x^2)/2*w x)/(z-x) := by rw [one_mul]; gcongr
          _ = _ := by ring
      _ ≤ C/t := by
        have hi' : IntegrableOn (fun x => (P i).eval x^2*w x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          xuResolvent_weighted_integrable ((P i).continuous.pow 2) hw z hz
        have hj' : IntegrableOn (fun x => (P j).eval x^2*w x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          xuResolvent_weighted_integrable ((P j).continuous.pow 2) hw z hz
        rw [integral_div,integral_add hi' hj']; have hi := hdiag i
        have hj := hdiag j; change _ ≤ C/t
        dsimp [z]; linarith
  have h := congrArg abs hfactor; rw [abs_mul,abs_of_pos hTz0] at h
  change T.eval z*|∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x/(z-x) ∂volume| =
    |∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume| at h
  have hb : |∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x/(z-x) ∂volume| ≤
      C/t/T.eval z := by
    apply (le_div_iff₀ hTz0).2; rw [mul_comm,h]
    exact hA
  refine hb.trans ?_
  rw [hTz,Real.cosh_eq,show (l : ℝ)*t = t*((j : ℝ)-(i : ℝ)) by
    dsimp [l]; rw [Nat.cast_sub hij]; ring]
  rw [show -t*((j : ℝ)-(i : ℝ)) = -(t*((j : ℝ)-(i : ℝ))) by ring]
  let a := t*((j : ℝ)-(i : ℝ)); change C/t/((Real.exp a+Real.exp (-a))/2) ≤ 2*C/t*Real.exp (-a)
  have hpos : 0 < (Real.exp a+Real.exp (-a))/2 := by positivity
  have hcosh : Real.exp a/2 ≤ (Real.exp a+Real.exp (-a))/2 := by linarith [Real.exp_pos (-a)]
  calc
    _ ≤ C/t/(Real.exp a/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hcosh
    _ = _ := by rw [Real.exp_neg]; field_simp <;> ring
private theorem xuResolvent_recurrence (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (S : ℕ → Polynomial ℝ) (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (a v : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+v n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (z : ℝ) (hz : 1 < z) :
    let R := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(z-x) ∂volume
    (∀ i j, R i j = R j i) ∧
    ∀ i j, z*R (i+1) j-a i*R i j-v i*R (i+1) j-a (i+1)*R (i+2) j = if i+1=j then 1 else 0 := by
  intro R; refine ⟨?_,?_⟩
  · intro i j
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  · intro i j
    rw [← horth (i+1) j]; dsimp [R]
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul]
    have hI (k : ℕ) : IntegrableOn
      (fun x => (S k).eval x*(S j).eval x*w x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuResolvent_weighted_integrable (by fun_prop) hw z hz
    have hI₀ := (hI (i+1)).const_mul z; have hI₁ := (hI i).const_mul (a i)
    have hI₂ := (hI (i+1)).const_mul (v i); have hI₃ := (hI (i+2)).const_mul (a (i+1))
    rw [← integral_sub hI₀ hI₁]
    have hI01 : IntegrableOn (fun x => z*((S (i+1)).eval x*(S j).eval x*w x/(z-x))-a i*((S i).eval x*(S j).eval x*w x/(z-x))) (Set.Ioo (-1 : ℝ) 1) volume := hI₀.sub hI₁
    rw [← integral_sub hI01 hI₂]
    have hI012 : IntegrableOn (fun x => z*((S (i+1)).eval x*(S j).eval x*w x/(z-x))-a i*((S i).eval x*(S j).eval x*w x/(z-x))-v i*((S (i+1)).eval x*(S j).eval x*w x/(z-x))) (Set.Ioo (-1 : ℝ) 1) volume := hI01.sub hI₂
    rw [← integral_sub hI012 hI₃]; apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hne : z-x ≠ 0 := by linarith [hx.2]
    have hr := hrec i x; field_simp [hne]
    linear_combination (S j).eval x*w x*hr


open Polynomial in
private theorem xuResolvent_factor (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (S : ℕ → Polynomial ℝ) (hd : ∀ i, (S i).natDegree = i)
    (hO : ∀ (j : ℕ) (R : Polynomial ℝ), R.natDegree < j →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S j).eval x*R.eval x*w x ∂volume = 0)
    (z : ℝ) (hz : 1 < z) (i j : ℕ) (hij : i ≤ j) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(z-x) ∂volume) =
      (S i).eval z*(∫ x in Set.Ioo (-1 : ℝ) 1, (S j).eval x*w x/(z-x) ∂volume) := by
  obtain ⟨R,hR,he⟩ := xuDivided_difference (S i) z
  have hzero : (∫ x in Set.Ioo (-1 : ℝ) 1, (S j).eval x*R.eval x*w x ∂volume) = 0 := by
    rcases hR with rfl | hR
    · simp
    · exact hO j R ((hR.trans_le (by rw [hd i]; exact hij)))
  rw [← integral_const_mul]
  calc
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval z*((S j).eval x*w x/(z-x))-
        (S j).eval x*R.eval x*w x ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      have hne : z-x ≠ 0 := by linarith [hx.2]
      field_simp [hne]
      linear_combination (S j).eval x*w x*he x
    _ = _ := by
      rw [integral_sub ((xuResolvent_weighted_integrable (f := fun x => (S j).eval x) (S j).continuous hw z hz).const_mul _)
        (xuIntegrable_weighted (f := fun x => (S j).eval x*R.eval x) ((S j).continuous.mul R.continuous) hw),
        hzero,sub_zero]

open Polynomial in
private theorem xuResolvent_diagonal_elementary (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : Polynomial ℝ) (hN : (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2*w x ∂volume) = 1)
    (z : ℝ) (hz : 1 < z) :
    0 ≤ (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2*w x/(z-x) ∂volume) ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2*w x/(z-x) ∂volume) ≤ 1/(z-1) := by
  have hi := xuIntegrable_weighted (f := fun x => S.eval x^2) (S.continuous.pow 2) hw
  have hj := xuResolvent_weighted_integrable (f := fun x => S.eval x^2) (S.continuous.pow 2) hw z hz
  refine ⟨?_,?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hp x hx)) (by linarith [hx.2])
  · calc
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2*w x/(z-1) ∂volume := ?_
      _ = _ := by rw [integral_div,hN]
    apply integral_mono_ae hj (hi.div_const _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hp x hx)) (by linarith) (by linarith [hx.2])

private theorem xuWronskian_constant (a b L Psi : ℕ → ℝ) (z : ℝ)
    (hL : ∀ n, z*L (n+1) = a n*L n+b n*L (n+1)+a (n+1)*L (n+2))
    (hPsi : ∀ n, z*Psi (n+1) = a n*Psi n+b n*Psi (n+1)+a (n+1)*Psi (n+2))
    (h0 : a 0*(L 1*Psi 0-L 0*Psi 1) = 1) :
    ∀ n, a n*(L (n+1)*Psi n-L n*Psi (n+1)) = 1 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    linear_combination ih-Psi (n+1)*hL n+L (n+1)*hPsi n

private theorem xuWronskian_difference (a L Psi : ℕ → ℝ)
    (hL : ∀ n, 0 < L n) (ha : ∀ n, 0 < a n)
    (hW : ∀ n, a n*(L (n+1)*Psi n-L n*Psi (n+1))=1) :
    ∀ n, Psi n/L n-Psi (n+1)/L (n+1) = 1/(a n*L n*L (n+1)) := by
  intro n
  field_simp [(ha n).ne',(hL n).ne',(hL (n+1)).ne']
  linear_combination hW n

open Polynomial in
private theorem xuResolvent_growth_recurrences (S : ℕ → Polynomial ℝ) (a b : ℕ → ℝ)
    (hS : ∀ n, 0 < (S n).eval 1)
    (hrec0 : ∀ x, x*(S 0).eval x = b 0*(S 0).eval x+a 1*(S 1).eval x)
    (hrec : ∀ n x, x*(S (n+1)).eval x =
      a (n+1)*(S n).eval x+b (n+1)*(S (n+1)).eval x+a (n+2)*(S (n+2)).eval x)
    (z : ℝ) :
    let A (n : ℕ) := a (n+1)*(S n).eval 1*(S (n+1)).eval 1
    let p (n : ℕ) := (S n).eval 1^2
    let u (n : ℕ) := (S n).eval z/(S n).eval 1
    A 0*(u 1-u 0) = (z-1)*p 0*u 0 ∧
      (∀ n, A (n+1)*(u (n+2)-u (n+1)) =
        A n*(u (n+1)-u n)+(z-1)*p (n+1)*u (n+1)) := by
  intro A p u
  refine ⟨?_,?_⟩
  · dsimp [A,p,u]
    field_simp [(hS 0).ne',(hS 1).ne']
    linear_combination -((S 0).eval 1)*hrec0 z + ((S 0).eval z)*hrec0 1
  · intro n
    dsimp [A,p,u]
    field_simp [(hS n).ne',(hS (n+1)).ne',(hS (n+2)).ne']
    linear_combination -((S (n+1)).eval 1)*hrec n z + ((S (n+1)).eval z)*hrec n 1

open Polynomial in
private theorem xuResolvent_psi_equations (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (S : ℕ → Polynomial ℝ) (hS : ∀ n, (S n).natDegree = n ∧ 0 < (S n).leadingCoeff)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (a b : ℕ → ℝ)
    (hrec0 : ∀ x, x*(S 0).eval x = b 0*(S 0).eval x+a 0*(S 1).eval x)
    (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b (n+1)*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (z : ℝ) (hz : 1 < z) :
    let Psi (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*w x/(z-x) ∂volume
    (∀ n, z*Psi (n+1) = a n*Psi n+b (n+1)*Psi (n+1)+a (n+1)*Psi (n+2)) ∧
      a 0*((S 1).eval z*Psi 0-(S 0).eval z*Psi 1) = 1 := by
  intro Psi
  have hInt (n : ℕ) : IntegrableOn (fun x => (S n).eval x*w x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume :=
    xuResolvent_weighted_integrable (S n).continuous hw z hz
  have hμ (n : ℕ) (hn : 0 < n) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*w x ∂volume) = 0 := by
    have h := xuOrthonormal_lower hw S (fun j => ⟨(hS j).1,leadingCoeff_ne_zero.mp (hS j).2.ne'⟩)
      horth n 1 (by simpa using hn)
    simpa using h
  have hEq (n : ℕ) :
      z*Psi (n+1)-a n*Psi n-b (n+1)*Psi (n+1)-a (n+1)*Psi (n+2) =
        ∫ x in Set.Ioo (-1 : ℝ) 1, (S (n+1)).eval x*w x ∂volume := by
    dsimp [Psi]
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul]
    have hi₀ := (hInt (n+1)).const_mul z
    have hi₁ := (hInt n).const_mul (a n)
    have hi₂ := (hInt (n+1)).const_mul (b (n+1))
    have hi₃ := (hInt (n+2)).const_mul (a (n+1))
    rw [← integral_sub hi₀ hi₁]
    have hj : IntegrableOn (fun x => z*((S (n+1)).eval x*w x/(z-x))-a n*((S n).eval x*w x/(z-x))) (Set.Ioo (-1 : ℝ) 1) volume := hi₀.sub hi₁
    rw [← integral_sub hj hi₂]
    have hk : IntegrableOn (fun x => z*((S (n+1)).eval x*w x/(z-x))-a n*((S n).eval x*w x/(z-x))-
        b (n+1)*((S (n+1)).eval x*w x/(z-x))) (Set.Ioo (-1 : ℝ) 1) volume := hj.sub hi₂
    rw [← integral_sub hk hi₃]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    field_simp [show z-x ≠ 0 by linarith [hx.2]]
    linear_combination w x*hrec n x
  refine ⟨fun n => by have h := hEq n; rw [hμ (n+1) (by omega)] at h; linarith,?_⟩
  have hEq0 : z*Psi 0-b 0*Psi 0-a 0*Psi 1 =
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S 0).eval x*w x ∂volume := by
    dsimp [Psi]
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
    have hi₀ := (hInt 0).const_mul z
    have hi₁ := (hInt 0).const_mul (b 0)
    have hi₂ := (hInt 1).const_mul (a 0)
    rw [← integral_sub hi₀ hi₁]
    have hj : IntegrableOn (fun x => z*((S 0).eval x*w x/(z-x))-b 0*((S 0).eval x*w x/(z-x))) (Set.Ioo (-1 : ℝ) 1) volume := hi₀.sub hi₁
    rw [← integral_sub hj hi₂]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    field_simp [show z-x ≠ 0 by linarith [hx.2]]
    linear_combination w x*hrec0 x
  have hconst (x : ℝ) : (S 0).eval x = (S 0).eval z := by
    calc
      _ = (S 0).coeff 0 := by
        simpa using congrArg (eval x) (eq_C_of_natDegree_eq_zero (hS 0).1)
      _ = _ := by
        symm
        simpa using congrArg (eval z) (eq_C_of_natDegree_eq_zero (hS 0).1)
  have hnorm := horth 0 0
  simp only [if_pos rfl, ite_true] at hnorm
  have hI : (S 0).eval z*(∫ x in Set.Ioo (-1 : ℝ) 1, (S 0).eval x*w x ∂volume) = 1 := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, (S 0).eval x*(S 0).eval x*w x ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hconst x]
        ring
      _ = _ := hnorm
  linear_combination -Psi 0 * hrec0 z + (S 0).eval z*hEq0 + hI

open Polynomial in
private theorem xuMonic_top_projection (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (P : Polynomial ℝ) (n : ℕ) (hme : IsMonicOfDegree P n)
    (hO : ∀ R : Polynomial ℝ, R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x*R.eval x*w x ∂volume = 0)
    (D : Polynomial ℝ) (hD : D.natDegree ≤ n) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x*D.eval x*w x ∂volume) =
      D.coeff n*(∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x^2*w x ∂volume) := by
  let R := D-C (D.coeff n)*P
  have hR : R = 0 ∨ R.natDegree < n := by
    by_cases hn : n = 0
    · left
      subst n
      have hP := eq_one_of_monic_natDegree_zero hme.monic hme.natDegree_eq
      have hD0 : D.natDegree = 0 := by omega
      dsimp only [R]
      rw [hP,mul_one]
      exact sub_eq_zero.mpr (eq_C_of_natDegree_eq_zero hD0)
    · right
      apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn)
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      change n-1 < k at hk
      have hkn : n ≤ k := by omega
      simp only [R,coeff_sub,coeff_C_mul]
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · have htop := coeff_natDegree (p := P)
        rw [hme.natDegree_eq,hme.monic] at htop
        rw [htop,mul_one,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < k),
          coeff_eq_zero_of_natDegree_lt (by rw [hme.natDegree_eq]; omega : P.natDegree < k),mul_zero,sub_zero]
  have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x*R.eval x*w x ∂volume) = 0 := by
    rcases hR with hR | hR
    · simp [hR]
    · exact hO R hR
  rw [show (fun x => P.eval x*R.eval x*w x) =
      fun x => P.eval x*D.eval x*w x - D.coeff n*(P.eval x^2*w x) by ext x; simp [R]; ring,
    integral_sub (xuIntegrable_weighted (f := fun x => P.eval x*D.eval x) (P.continuous.mul D.continuous) hw)
      ((xuIntegrable_weighted (f := fun x => P.eval x^2) (P.continuous.pow 2) hw).const_mul _),
    integral_const_mul] at hz
  exact sub_eq_zero.mp hz

open Polynomial in
private theorem xuMonic_derivative_top (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) (n+1))
    (hc : ∀ i : ℕ, ContDiff ℝ 2 (fun q => (P q).coeff i))
    (q : ℝ) :
    let D := ∑ i ∈ Finset.range (n+1), C (deriv (fun t => (P t).coeff i) q)*X^i
    D.natDegree ≤ n ∧ D.coeff n = deriv (fun t => (P t).coeff n) q := by
  intro D
  refine ⟨?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · simp only [D,finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem n (by simp)]
    · simp [coeff_C_mul_X_pow]
    · intro j hj hne
      rw [coeff_C_mul_X_pow,if_neg (Ne.symm hne)]

open Polynomial in
private theorem xuMonic_adjacent_coeff_derivative {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)]
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(g x*evenAngularWeight U₀ q x) ∂volume = 0)
    (hcoeff : ∀ n k, ContDiff ℝ 2 (fun q => (P q n).coeff k))
    (hnorm : ∀ q n, 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*(g x*evenAngularWeight U₀ q x) ∂volume)
    (n : ℕ) (q : ℝ) :
    HasDerivAt (fun t => (P t (n+1)).coeff n)
      (-(∫ x in Set.Ioo (-1 : ℝ) 1, Real.log (evenAngularWeight U₀ 1 x)*(P q (n+1)).eval x*(P q n).eval x*
        (g x*evenAngularWeight U₀ q x) ∂volume) /
        (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*(g x*evenAngularWeight U₀ q x) ∂volume)) q := by
  let w (t x : ℝ) := g x*evenAngularWeight U₀ t x
  let V (x : ℝ) := Real.log (evenAngularWeight U₀ 1 x)
  let D (k : ℕ) (t : ℝ) := ∑ i ∈ Finset.range k, C (deriv (fun q => (P q k).coeff i) t)*X^i
  have hD (k : ℕ) (t x : ℝ) : (D k t).eval x =
      ∑ i ∈ Finset.range k, deriv (fun q => (P q k).coeff i) t*x^i := by simp [D,eval_finsetSum]
  have hPc (k : ℕ) : Continuous (fun y : ℝ × ℝ => (P y.1 k).eval y.2) :=
    (xuMonic_eval_smooth (fun t => P t k) k (fun t => hP t k) (hcoeff k)).1
  have hDc (k : ℕ) : Continuous (fun y : ℝ × ℝ => (D k y.1).eval y.2) := by
    simp_rw [hD]
    exact (xuMonic_eval_smooth (fun t => P t k) k (fun t => hP t k) (hcoeff k)).2.1
  have hPd (k : ℕ) (t x : ℝ) : HasDerivAt (fun q => (P q k).eval x) ((D k t).eval x) t := by
    rw [hD]
    exact (xuMonic_eval_smooth (fun t => P t k) k (fun t => hP t k) (hcoeff k)).2.2 t x
  have hd := xuPerturbed_cross_derivative (U₀ := U₀) g hg (fun _ => 1) continuous_const
    (fun t => P t (n+1)) (fun t => P t n) (D (n+1)) (D n)
    (hPc _) (hPc _) (hDc _) (hDc _) (hPd _) (hPd _) q
  have hz : (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1, (1:ℝ)*(P t (n+1)).eval x*(P t n).eval x*w t x ∂volume) =
      fun _ => 0 := by
    funext t
    simpa only [one_mul,w] using hO t (n+1) (P t n) (by rw [(hP t n).natDegree_eq]; omega)
  rw [hz] at hd
  have hh := hd.unique (hasDerivAt_const q (0:ℝ))
  have hDn : (D n q).natDegree < n+1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hzero := hO q (n+1) (D n q) hDn
  have htop := xuMonic_derivative_top n (fun t => P t (n+1)) (fun t => hP t (n+1)) (hcoeff (n+1)) q
  have hproj := xuMonic_top_projection (w q) (xuPerturbed_weight_integrable hg q) (P q n) n (hP q n) (hO q n)
    (D (n+1) q) htop.1
  rw [show (D (n+1) q).coeff n = deriv (fun t => (P t (n+1)).coeff n) q from htop.2] at hproj
  have hw := xuPerturbed_weight_integrable (U₀ := U₀) hg q
  have he : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (1:ℝ)*((D (n+1) q).eval x*(P q n).eval x+(P q (n+1)).eval x*(D n q).eval x+
        (P q (n+1)).eval x*(P q n).eval x*V x)*w q x ∂volume) =
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*(D (n+1) q).eval x*w q x ∂volume)+
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q (n+1)).eval x*(D n q).eval x*w q x ∂volume)+
      ∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P q (n+1)).eval x*(P q n).eval x*w q x ∂volume := by
    have hi : IntegrableOn (fun x => (P q n).eval x*(D (n+1) q).eval x*w q x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted (by fun_prop) hw
    have hj : IntegrableOn (fun x => (P q (n+1)).eval x*(D n q).eval x*w q x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted (by fun_prop) hw
    have hVc : Continuous V := (xuWeight_continuous (U₀ := U₀) 1).log (fun x => (xuWeight_pos (U₀ := U₀) 1 x).ne')
    have hk : IntegrableOn (fun x => V x*(P q (n+1)).eval x*(P q n).eval x*w q x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted (by fun_prop) hw
    rw [show (fun x => (1:ℝ)*((D (n+1) q).eval x*(P q n).eval x+(P q (n+1)).eval x*(D n q).eval x+
        (P q (n+1)).eval x*(P q n).eval x*V x)*w q x) =
      fun x => (P q n).eval x*(D (n+1) q).eval x*w q x +
        (P q (n+1)).eval x*(D n q).eval x*w q x+V x*(P q (n+1)).eval x*(P q n).eval x*w q x by ext x; ring]
    have hsum : IntegrableOn (fun x => (P q n).eval x*(D (n+1) q).eval x*w q x +
        (P q (n+1)).eval x*(D n q).eval x*w q x) (Set.Ioo (-1 : ℝ) 1) volume := hi.add hj
    rw [integral_add hsum hk,integral_add hi hj]
  have hEq : deriv (fun t => (P t (n+1)).coeff n) q*
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*w q x ∂volume) +
        (∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P q (n+1)).eval x*(P q n).eval x*w q x ∂volume) = 0 := by
    change (∫ x in Set.Ioo (-1 : ℝ) 1,
      (1:ℝ)*((D (n+1) q).eval x*(P q n).eval x+(P q (n+1)).eval x*(D n q).eval x+
        (P q (n+1)).eval x*(P q n).eval x*V x)*w q x ∂volume) = 0 at hh
    rw [he,hproj,hzero,add_zero] at hh
    exact hh
  have hd' := ((hcoeff (n+1) n).differentiable (by norm_num) q).hasDerivAt
  convert hd' using 1
  apply (div_eq_iff (hnorm q n).ne').mpr
  linarith

open Polynomial in
private theorem xuPerturbed_recurrence_flows {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)] (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (hgc : ContinuousOn g (Set.Ioo (-1 : ℝ) 1))
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < g x)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, xuMonicOrthogonal (fun x => g x*evenAngularWeight U₀ q x) n (P q n)) :
    let w (q x : ℝ) := g x*evenAngularWeight U₀ q x
    let V (x : ℝ) := Real.log (evenAngularWeight U₀ 1 x)
    let h (q : ℝ) (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*w q x ∂volume
    let S (q : ℝ) (n : ℕ) := C (1/Real.sqrt (h q n))*P q n
    let a (q : ℝ) (n : ℕ) := if n = 0 then 0 else
      ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S q (n-1)).eval x*(S q n).eval x*w q x ∂volume
    let b (q : ℝ) (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S q n).eval x^2*w q x ∂volume
    let H (q : ℝ) (i j : ℕ) := (∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P q i).eval x*(P q j).eval x*w q x ∂volume)/
        Real.sqrt (h q i*h q j)
    (∀ q n, 1 ≤ n → 0 < a q n ∧ a q n ≤ 1) ∧
    (∀ q n, HasDerivAt (fun t => a t (n+1)) (a q (n+1)*(H q (n+1) (n+1)-H q n n)/2) q) ∧
    (∀ q n, HasDerivAt (fun t => b t (n+1))
      (a q (n+2)*H q (n+1) (n+2)-a q (n+1)*H q n (n+1)) q) := by
  intro w V h S a b H
  have hw (q : ℝ) : IntegrableOn (w q) (Set.Ioo (-1 : ℝ) 1) volume := xuPerturbed_weight_integrable hg q
  have hwc (q : ℝ) : ContinuousOn (w q) (Set.Ioo (-1 : ℝ) 1) :=
    hgc.mul (xuWeight_continuous (U₀ := U₀) q).continuousOn
  have hwp (q x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < w q x := mul_pos (hp x hx) (xuWeight_pos q x)
  have hh (q : ℝ) (n : ℕ) : 0 < h q n := xuMonic_norm_pos (hw q) (hwc q) (hwp q) (P q n) (hP q n).1.ne_zero
  have hs (q : ℝ) (n : ℕ) : 0 < Real.sqrt (h q n) := Real.sqrt_pos.mpr (hh q n)
  have hPm (q : ℝ) (n : ℕ) : IsMonicOfDegree (P q n) n := ⟨(hP q n).2.1,(hP q n).1⟩
  have hO (q : ℝ) (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < n) :
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*w q x ∂volume = 0 :=
    xuOrthogonal_lower (hP q n).2.2 R hR
  have hcoeff (n k : ℕ) : ContDiff ℝ 2 (fun q => (P q n).coeff k) := by
    apply xuWeighted_coeff_smooth w hw hwc hwp _ n (fun q => P q n) (fun q => hPm q n) (fun q => hO q n)
    intro l
    simpa only [w,mul_assoc] using xuWeighted_moment_smooth (U₀ := U₀) g hg l
  have hSn (q : ℝ) := xuNormalize_monic (hw q) (hwc q) (hwp q) (P q) (hP q)
  have hS (q : ℝ) (n : ℕ) : (S q n).natDegree = n ∧ 0 < (S q n).leadingCoeff := (hSn q).1 n
  have horth (q : ℝ) (i j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S q i).eval x*(S q j).eval x*w q x ∂volume) =
      if i=j then 1 else 0 := ((hSn q).2 i j).2
  have hrec (q : ℝ) := xuWeighted_normalized_recurrence (w q) (hw q) (S q) (hS q) (horth q)
  have hrecS (q : ℝ) (n : ℕ) : X*S q (n+1) =
      C (a q (n+1))*S q n+C (b q (n+1))*S q (n+1)+C (a q (n+2))*S q (n+2) := (hrec q).1 n
  have hratio (q : ℝ) (n : ℕ) : a q (n+1) = (S q n).leadingCoeff/(S q (n+1)).leadingCoeff := (hrec q).2.2 n
  have hlead (q : ℝ) (n : ℕ) : (S q n).leadingCoeff = 1/Real.sqrt (h q n) := by
    dsimp only [S]
    rw [leadingCoeff_mul,leadingCoeff_C,(hP q n).1,mul_one]
  have ha (q : ℝ) (n : ℕ) : a q (n+1) = Real.sqrt (h q (n+1)/h q n) := by
    rw [hratio,hlead,hlead,Real.sqrt_div (hh q (n+1)).le]
    field_simp [(hs q n).ne',(hs q (n+1)).ne']
  have hn (q : ℝ) (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S q n).eval x^2*w q x ∂volume) = 1 := by
    simpa [pow_two] using horth q n n
  let c (q : ℝ) (i j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P q i).eval x*(P q j).eval x*w q x ∂volume
  have hH (q : ℝ) (i j : ℕ) : H q i j = c q i j/(Real.sqrt (h q i)*Real.sqrt (h q j)) := by
    dsimp [H,c]; rw [Real.sqrt_mul (hh q i).le]
  have hd (q : ℝ) (n : ℕ) : HasDerivAt (fun t => h t n) (h q n*H q n n) q := by
    have hd := xuPerturbed_norm_hasDerivAt (U₀ := U₀) g hg n (fun t => P t n) (fun t => hPm t n)
      (hcoeff n) (fun t => hO t n) q
    rw [hH,← pow_two,Real.sq_sqrt (hh q n).le, mul_div_cancel₀ _ (hh q n).ne']
    convert hd using 1
    dsimp [c,V,w]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  refine ⟨?_,?_,?_⟩
  · intro q n hn'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    refine ⟨by rw [ha]; exact Real.sqrt_pos.mpr (div_pos (hh q _) (hh q _)),?_⟩
    have hab := xuWeighted_entry_bounds (w q) (hw q) (fun x hx => (hwp q x hx).le) (S q k) (S q (k+1)) (hn q k) (hn q (k+1))
    exact (le_abs_self _).trans (by simpa [a] using hab)
  · intro q n
    simp_rw [ha]
    exact xuRecurrence_a_hasDerivAt h H hh hd q n
  · intro q n
    have hrecP (t : ℝ) := xuMonic_recurrence_from_normalized (P t) (S t)
      (fun n => 1/Real.sqrt (h t n)) (a t) (b t) (fun n => one_div_pos.mpr (hs t n))
      (fun n => (hP t n).1) (fun _ => rfl) (hratio t) (hrecS t)
    have hb (t : ℝ) (n : ℕ) : b t (n+1) = (P t (n+1)).coeff n - (P t (n+2)).coeff (n+1) := by
      have h' := congrArg (fun R : Polynomial ℝ => R.coeff (n+1)) (hrecP t n)
      have htop : (P t (n+1)).coeff (n+1) = 1 := by
        simpa only [(hP t (n+1)).2.1] using (coeff_natDegree (p := P t (n+1))).trans (hP t (n+1)).1
      have hz : (P t n).coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [(hP t n).2.1]; omega)
      rw [coeff_X_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,htop,hz,mul_one,mul_zero,add_zero] at h'
      linarith
    have hd₁ := xuMonic_adjacent_coeff_derivative (U₀ := U₀) g hg P hPm hO hcoeff hh n q
    have hd₂ := xuMonic_adjacent_coeff_derivative (U₀ := U₀) g hg P hPm hO hcoeff hh (n+1) q
    simp_rw [hb]
    convert hd₁.sub hd₂ using 1
    have hc (i j : ℕ) : c q i j = c q j i := by
      dsimp [c]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    change a q (n+2)*H q (n+1) (n+2)-a q (n+1)*H q n (n+1) =
      -c q (n+1) n/h q n-(-c q (n+2) (n+1)/h q (n+1))
    rw [ha q n,ha q (n+1),hH,hH,Real.sqrt_div (hh q (n+2)).le,Real.sqrt_div (hh q (n+1)).le,
      hc n (n+1),hc (n+1) (n+2)]
    field_simp [(hs q n).ne',(hs q (n+1)).ne',(hs q (n+2)).ne',(hh q n).ne',(hh q (n+1)).ne']
    rw [Real.sq_sqrt (hh q n).le,Real.sq_sqrt (hh q (n+1)).le]
    ring

private theorem xuEndpoint_log_comparison (p : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ n, 0 < p n)
    (hlo : ∀ n : ℕ, 1 ≤ n → -C/((n:ℝ)+1)^2 ≤ Real.log (p (n+1))-Real.log (p n))
    (hhi : ∀ n, 1 ≤ n → Real.log (p (n+1))-Real.log (p n) ≤ C/((n:ℝ)+1)) :
    (∀ i j, 1 ≤ i → i ≤ j → p i ≤ Real.exp C*p j) ∧
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ 2*i+1 → p j ≤ Real.exp C*p i := by
  have hlo' (i k : ℕ) (hi : 1 ≤ i) :
      Real.log (p i)-Real.log (p (i+k)) ≤ C*(1/(i:ℝ)-1/((i:ℝ)+(k:ℝ))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hik : (1:ℝ) ≤ (i:ℝ)+(k:ℝ) := by
        have hh : (1:ℝ) ≤ i := by exact_mod_cast hi
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h := hlo (i+k) (by omega)
      have hterm : C/((i:ℝ)+(k:ℝ)+1)^2 ≤
          C*(1/((i:ℝ)+(k:ℝ))-1/((i:ℝ)+(k:ℝ)+1)) := by
        have hpos : 0 < (i:ℝ)+(k:ℝ) := by linarith
        have hpos' : 0 < (i:ℝ)+(k:ℝ)+1 := by linarith
        rw [show 1/((i:ℝ)+(k:ℝ))-1/((i:ℝ)+(k:ℝ)+1) =
            1/(((i:ℝ)+(k:ℝ))*((i:ℝ)+(k:ℝ)+1)) by field_simp [hpos.ne',hpos'.ne']; ring,
          ← mul_div_assoc,mul_one]
        apply div_le_div_of_nonneg_left hC (by positivity)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by linarith) hpos'.le
      push_cast at h ⊢
      rw [← Nat.add_assoc]
      rw [neg_div] at h
      calc
        _ = (Real.log (p i)-Real.log (p (i+k)))+
            (Real.log (p (i+k))-Real.log (p (i+k+1))) := by ring
        _ ≤ C*(1/(i:ℝ)-1/((i:ℝ)+(k:ℝ)))+C/((i:ℝ)+(k:ℝ)+1)^2 := add_le_add ih (by linarith)
        _ ≤ C*(1/(i:ℝ)-1/((i:ℝ)+(k:ℝ)))+C*(1/((i:ℝ)+(k:ℝ))-1/((i:ℝ)+(k:ℝ)+1)) :=
          add_le_add le_rfl hterm
        _ = _ := by ring
  have hhi' (i k : ℕ) (hi : 1 ≤ i) :
      Real.log (p (i+k))-Real.log (p i) ≤ C*(k:ℝ)/((i:ℝ)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hhi (i+k) (by omega)
      have hterm : C/((i:ℝ)+(k:ℝ)+1) ≤ C/((i:ℝ)+1) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
      push_cast at h ⊢
      rw [← Nat.add_assoc]
      calc
        _ = (Real.log (p (i+k))-Real.log (p i))+
            (Real.log (p (i+k+1))-Real.log (p (i+k))) := by ring
        _ ≤ C*(k:ℝ)/((i:ℝ)+1)+C/((i:ℝ)+(k:ℝ)+1) := add_le_add ih h
        _ ≤ C*(k:ℝ)/((i:ℝ)+1)+C/((i:ℝ)+1) := add_le_add le_rfl hterm
        _ = _ := by ring
  constructor
  · intro i j hi hij
    have h := hlo' i (j-i) hi
    rw [Nat.add_sub_of_le hij, Nat.cast_sub hij, show (i:ℝ)+((j:ℝ)-(i:ℝ))=(j:ℝ) by ring] at h
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have hterm : C*(1/(i:ℝ)-1/(j:ℝ)) ≤ C := by
      calc
        _ ≤ C*(1/(i:ℝ)) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hC
        _ ≤ C*1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hi' (by linarith)) hC
        _ = _ := mul_one _
    have he := Real.exp_le_exp.mpr (show Real.log (p i) ≤ C+Real.log (p j) by linarith)
    rwa [Real.exp_log (hp i),Real.exp_add,Real.exp_log (hp j)] at he
  · intro i j hi hij hji
    have h := hhi' i (j-i) hi
    rw [Nat.add_sub_of_le hij,Nat.cast_sub hij] at h
    have hji' : (j:ℝ) ≤ 2*(i:ℝ)+1 := by exact_mod_cast hji
    have hterm : C*((j:ℝ)-(i:ℝ))/((i:ℝ)+1) ≤ C := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have he := Real.exp_le_exp.mpr (show Real.log (p j) ≤ C+Real.log (p i) by linarith)
    rwa [Real.exp_log (hp j),Real.exp_add,Real.exp_log (hp i)] at he

private theorem xuJacobi_endpoint_log_bounds (α δ : ℝ) (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ)
    (p : ℕ → ℝ) (hp : ∀ n, 0 < p n)
    (hr : ∀ n, 1 ≤ n → p (n+1)/p n =
      ((n:ℝ)+1+α)*((n:ℝ)+1+α+δ)*(2*(n:ℝ)+3+α+δ) /
      (((n:ℝ)+1)*((n:ℝ)+1+δ)*(2*(n:ℝ)+1+α+δ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      -C/((n:ℝ)+1)^2 ≤ Real.log (p (n+1))-Real.log (p n) ∧
      Real.log (p (n+1))-Real.log (p n) ≤ C/((n:ℝ)+1) := by
  let s := α+δ
  let M := 2*α*s+(α+s)*(s+1)-δ*(s-1)
  let E := α*s*(s+1)
  let K := 4*α+2+|M| +|E|
  have hα : 0 ≤ 4*α+2 := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := 4*K+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn
  let y : ℝ := (n:ℝ)+1
  have hy : 2 ≤ y := by
    dsimp [y]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hy0 : 0 < y := by linarith
  have hs : -1 ≤ s := by dsimp [s]; linarith
  let A := (y+α)*(y+s)*(2*y+s+1)
  let B := y*(y+δ)*(2*y+s-1)
  have hA : y^3/4 ≤ A := by
    have h1 : y/2 ≤ y+α := by linarith
    have h2 : y/2 ≤ y+s := by linarith
    have h3 : y ≤ 2*y+s+1 := by linarith
    calc
      _ = (y/2)*(y/2)*y := by ring
      _ ≤ _ := by
        dsimp [A]
        exact mul_le_mul (mul_le_mul h1 h2 (by linarith) (by linarith)) h3 hy0.le
          (mul_nonneg (by linarith) (by linarith))
  have hB : y^3/2 ≤ B := by
    have h1 : y/2 ≤ y+δ := by linarith
    have h2 : y ≤ 2*y+s-1 := by linarith
    calc
      _ = y*(y/2)*y := by ring
      _ ≤ _ := by
        dsimp [B]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hy0.le) h2 hy0.le
          (mul_nonneg hy0.le (by linarith))
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hdiff : A-B = (4*α+2)*y^2+M*y+E := by dsimp [A,B,M,E,s]; ring
  have hdiff1 : A-B ≤ K*y^2 := by
    have hy2 : y ≤ y^2 := by nlinarith
    calc
      _ = _ := hdiff
      _ ≤ (4*α+2)*y^2+|M| *y^2+|E| *y^2 := by
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self M) hy0.le
        have h2 := mul_le_mul_of_nonneg_left hy2 (abs_nonneg M)
        have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ y^2 by nlinarith) (abs_nonneg E)
        nlinarith [le_abs_self E]
      _ = _ := by dsimp [K]; ring
  have hdiff2 : B-A ≤ K*y := by
    have hM := neg_abs_le M; have hE := neg_abs_le E
    have h₁ := mul_le_mul_of_nonneg_right hM hy0.le
    have h₂ := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ y by linarith) (abs_nonneg E)
    dsimp [K]
    nlinarith [mul_nonneg hα (sq_nonneg y),mul_nonneg hα hy0.le]
  have hr' : p (n+1)/p n = A/B := by
    rw [hr n hn]
    dsimp [A,B,y,s]
    congr 1 <;> ring
  have hri : p n/p (n+1) = B/A := by
    rw [← inv_div,hr',inv_div]
  have hu' : A/B-1 ≤ C/y := by
    calc
      _ = (A-B)/B := by field_simp [hB0.ne']
      _ ≤ K*y^2/B := div_le_div_of_nonneg_right hdiff1 hB0.le
      _ ≤ K*y^2/(y^3/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hB
      _ = (2*K)/y := by field_simp [hy0.ne'] <;> ring
      _ ≤ _ := by dsimp [C]; gcongr; linarith
  have hl' : B/A-1 ≤ C/y^2 := by
    calc
      _ = (B-A)/A := by field_simp [hA0.ne']
      _ ≤ K*y/A := div_le_div_of_nonneg_right hdiff2 hA0.le
      _ ≤ K*y/(y^3/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hA
      _ = (4*K)/y^2 := by field_simp [hy0.ne'] <;> ring
      _ ≤ _ := by dsimp [C]; gcongr; linarith
  have hlog : Real.log (p (n+1)/p n) ≤ C/y :=
    (Real.log_le_sub_one_of_pos (div_pos (hp (n+1)) (hp n))).trans (by rw [hr']; exact hu')
  have hlog' : Real.log (p n/p (n+1)) ≤ C/y^2 :=
    (Real.log_le_sub_one_of_pos (div_pos (hp n) (hp (n+1)))).trans (by rw [hri]; exact hl')
  rw [Real.log_div (hp (n+1)).ne' (hp n).ne'] at hlog
  rw [Real.log_div (hp n).ne' (hp (n+1)).ne'] at hlog'
  refine ⟨?_,hlog⟩
  dsimp [y] at hlog'
  rw [neg_div]
  linarith

private theorem xuEndpoint_comparison_all (p : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ n, 0 < p n)
    (hlo : ∀ n : ℕ, 1 ≤ n → -C/((n:ℝ)+1)^2 ≤ Real.log (p (n+1))-Real.log (p n))
    (hhi : ∀ n : ℕ, 1 ≤ n → Real.log (p (n+1))-Real.log (p n) ≤ C/((n:ℝ)+1)) :
    ∃ D : ℝ, 1 ≤ D ∧
      (∀ i j, i ≤ j → p i ≤ D*p j) ∧
      ∀ i j, i ≤ j → j ≤ 2*i+1 → p j ≤ D*p i := by
  obtain ⟨h₁,h₂⟩ := xuEndpoint_log_comparison p C hC hp hlo hhi
  let D := Real.exp C+(p 0/p 1)*Real.exp C+p 1/p 0+1
  have hD : 1 ≤ D := by
    dsimp [D]
    have h₃ := div_pos (hp 0) (hp 1)
    have h₄ := div_pos (hp 1) (hp 0)
    have h₅ := Real.exp_pos C
    nlinarith [mul_nonneg h₃.le h₅.le]
  have hD₁ : Real.exp C ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (div_pos (hp 0) (hp 1)).le (Real.exp_pos C).le,div_pos (hp 1) (hp 0)]
  have hD₂ : (p 0/p 1)*Real.exp C ≤ D := by
    dsimp [D]; linarith [Real.exp_pos C,div_pos (hp 1) (hp 0)]
  have hD₃ : p 1/p 0 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (div_pos (hp 0) (hp 1)).le (Real.exp_pos C).le,Real.exp_pos C]
  refine ⟨D,hD,?_,?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simpa using mul_le_mul_of_nonneg_right hD (hp 0).le
      · calc
          p 0 = (p 0/p 1)*p 1 := by field_simp [(hp 1).ne']
          _ ≤ (p 0/p 1)*(Real.exp C*p j) :=
            mul_le_mul_of_nonneg_left (h₁ 1 j le_rfl (by omega)) (div_pos (hp 0) (hp 1)).le
          _ ≤ D*p j := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD₂ (hp j).le
    · exact (h₁ i j (by omega) hij).trans (mul_le_mul_of_nonneg_right hD₁ (hp j).le)
  · intro i j hij hji
    by_cases hi : i = 0
    · subst i
      have hj : j ≤ 1 := by omega
      interval_cases j
      · simpa using mul_le_mul_of_nonneg_right hD (hp 0).le
      · calc
          p 1 = (p 1/p 0)*p 0 := by field_simp [(hp 0).ne']
          _ ≤ D*p 0 := mul_le_mul_of_nonneg_right hD₃ (hp 0).le
    · exact (h₂ i j (by omega) hij hji).trans (mul_le_mul_of_nonneg_right hD₁ (hp i).le)

private theorem xuEndpoint_A_comparability (v a : ℕ → ℝ) (d D : ℝ)
    (hd : 0 < d) (hD : 1 ≤ D) (hv : ∀ n, 0 < v n)
    (ha : ∀ n, d ≤ a (n+1) ∧ a (n+1) ≤ 1)
    (hglobal : ∀ i j, i ≤ j → v i^2 ≤ D*v j^2)
    (hlocal : ∀ i j, i ≤ j → j ≤ 2*i+1 → v j^2 ≤ D*v i^2) :
    let A (n : ℕ) := a (n+1)*v n*v (n+1)
    let p (n : ℕ) := v n^2
    (∀ n k, n ≤ k → p n ≤ (D^2/d)*A k) ∧
    ∀ n l : ℕ, n ≤ l → (1/(2*D^2))*(l+1-n:ℕ)*A l ≤ ∑ j ∈ Finset.Ico n (l+1), p j := by
  intro A p
  have hD0 : 0 < D := by linarith
  have cmp (i j : ℕ) (h : v i^2 ≤ D*v j^2) : v i ≤ D*v j := by
    apply (sq_le_sq₀ (hv i).le (mul_pos hD0 (hv j)).le).mp
    calc
      _ ≤ D*v j^2 := h
      _ ≤ (D*v j)^2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith
  constructor
  · intro n k hnk
    dsimp [p,A]
    have h₁ := cmp n k (hglobal n k hnk)
    have h₂ := cmp n (k+1) (hglobal n (k+1) (by omega))
    have h₃ : v n*v n ≤ (D*v k)*(D*v (k+1)) :=
      mul_le_mul h₁ h₂ (hv n).le (mul_pos hD0 (hv k)).le
    calc
      _ ≤ D^2*v k*v (k+1) := by rw [pow_two] at *; nlinarith [h₃]
      _ = D^2/d*(d*v k*v (k+1)) := by field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha k).1 (hv k).le) (hv (k+1)).le)
        (div_nonneg (sq_nonneg D) hd.le)
  · intro n l hnl
    let m := max n (l/2)
    have hml : m ≤ l := by dsimp [m]; omega
    have hAm : A l ≤ D*p l := by
      dsimp only [A,p]
      have hh := cmp (l+1) l (hlocal l (l+1) (by omega) (by omega))
      calc
        _ ≤ 1*v l*(D*v l) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right (ha l).2 (hv l).le
          · exact hh
          · exact (hv (l+1)).le
          · exact mul_nonneg zero_le_one (hv l).le
        _ = _ := by ring
    have hnear (j : ℕ) (hj : j ∈ Finset.Ico m (l+1)) : p l/D ≤ p j := by
      apply (div_le_iff₀ hD0).mpr
      have hj₁ := (Finset.mem_Ico.mp hj).1
      have hj₂ := (Finset.mem_Ico.mp hj).2
      have hl' : l ≤ 2*j+1 := by dsimp [m] at hj₁; omega
      simpa [p,mul_comm] using hlocal j l (by omega) hl'
    have hs : ((l+1-m:ℕ):ℝ)*(p l/D) ≤ ∑ j ∈ Finset.Ico m (l+1), p j := by
      simpa [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] using Finset.sum_le_sum (fun j hj => hnear j hj)
    have hcount : (l+1-n:ℕ) ≤ 2*(l+1-m) := by dsimp [m]; omega
    have hcount' : ((l+1-n:ℕ):ℝ) ≤ 2*((l+1-m:ℕ):ℝ) := by exact_mod_cast hcount
    have h_p : 0 ≤ p l := sq_nonneg _
    calc
      _ ≤ (1/(2*D^2))*(l+1-n:ℕ)*(D*p l) := by gcongr
      _ = ((l+1-n:ℕ):ℝ)/2*(p l/D) := by field_simp [hD0.ne'] <;> ring
      _ ≤ ((l+1-m:ℕ):ℝ)*(p l/D) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg h_p hD0.le)
      _ ≤ _ := hs.trans (Finset.sum_le_sum_of_subset_of_nonneg (by
        intro j hj
        exact Finset.mem_Ico.mpr ⟨(le_max_left n _).trans (Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2⟩)
        (fun j _ _ => sq_nonneg (v j)))

private theorem xuGrowth_tendsto (u : ℕ → ℝ) (c : ℝ) (N : ℕ) (hc : 0 < c)
    (hu0 : 0 < u 0) (hm : Monotone u) (hG : ∀ n, (1+c)*u n ≤ u (n+N)) :
    Filter.Tendsto u Filter.atTop Filter.atTop := by
  have h (k : ℕ) : (1+c)^k*u 0 ≤ u (k*N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,pow_succ']
      calc
        _ = (1+c)*((1+c)^k*u 0) := by ring
        _ ≤ (1+c)*u (k*N) := by gcongr
        _ ≤ _ := hG _
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1+c by linarith)).atTop_mul_const hu0
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop B)
  exact ⟨k*N,fun n hn => (hk k le_rfl).trans ((h k).trans (hm hn))⟩

private theorem xuRho_tendsto (p u rho : ℕ → ℝ) (B c : ℝ)
    (hB : 0 ≤ B) (hc : 0 < c) (hp : ∀ n, c ≤ p n)
    (hu : ∀ n, 0 < u n) (ht : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hr : ∀ n, 0 ≤ rho n ∧ p n*u n^2*rho n ≤ B) :
    Filter.Tendsto rho Filter.atTop (nhds 0) := by
  have hbound (n : ℕ) : rho n ≤ (B/c)/(u n)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (hu n))).mpr
    apply (le_div_iff₀ hc).mpr
    have hh : c*u n^2*rho n ≤ B := by
      apply le_trans _ (hr n).2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp n) (sq_nonneg _)) (hr n).1
    linarith [show rho n*u n^2*c = c*u n^2*rho n by ring]
  have hlim : Filter.Tendsto (fun n => (B/c)/(u n)^2) Filter.atTop (nhds 0) := by
    have ht' := tendsto_inv_atTop_zero.comp ht
    simpa only [div_eq_mul_inv, inv_pow, Function.comp_apply, zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using
      (ht'.pow 2).const_mul (B/c)
  exact squeeze_zero (fun n => (hr n).1) hbound hlim

private theorem xuCosh_sub_one_lower (t : ℝ) (ht : 0 ≤ t) : t^2/2 ≤ Real.cosh t-1 := by
  have h₀ : t/2 ≤ Real.sinh (t/2) := Real.self_le_sinh_iff.2 (by positivity)
  have hs := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) h₀ 2
  have hcosh : Real.cosh t = 1+2*Real.sinh (t/2)^2 := by
    nth_rw 1 [show t=2*(t/2) by ring]
    rw [Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (t/2)]
  rw [hcosh]
  nlinarith

open Polynomial in
private theorem xuResolvent_diagonal_of_endpoint_comparison (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hpw : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hS : ∀ n, (S n).natDegree = n ∧ 0 < (S n).leadingCoeff)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) = if i=j then 1 else 0)
    (a b : ℕ → ℝ) (d D : ℝ) (hd : 0 < d) (hD : 1 ≤ D)
    (ha : ∀ n, d ≤ a (n+1) ∧ a (n+1) ≤ 1)
    (hv : ∀ n, 0 < (S n).eval 1)
    (hglobal : ∀ i j, i ≤ j → (S i).eval 1^2 ≤ D*(S j).eval 1^2)
    (hlocal : ∀ i j, i ≤ j → j ≤ 2*i+1 → (S j).eval 1^2 ≤ D*(S i).eval 1^2)
    (hrec0 : ∀ x, x*(S 0).eval x = b 0*(S 0).eval x+a 1*(S 1).eval x)
    (hrec : ∀ n x, x*(S (n+1)).eval x =
      a (n+1)*(S n).eval x+b (n+1)*(S (n+1)).eval x+a (n+2)*(S (n+2)).eval x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t n, 0 < t →
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x/(Real.cosh t-x) ∂volume) ≤ C/t := by
  let v (n : ℕ) := (S n).eval 1
  let p (n : ℕ) := v n^2
  let A (n : ℕ) := a (n+1)*v n*v (n+1)
  let B := D^2/d
  let c := 1/(2*D^2)
  have hD0 : 0 < D := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hp (n : ℕ) : 0 < p n := sq_pos_of_pos (hv n)
  have hA (n : ℕ) : 0 < A n := mul_pos (mul_pos (hd.trans_le (ha n).1) (hv n)) (hv (n+1))
  have hcmp := xuEndpoint_A_comparability v a d D hd hD hv ha hglobal hlocal
  have hcomp : ∀ n k, n ≤ k → p n ≤ B*A k := hcmp.1
  have hsum : ∀ n l : ℕ, n ≤ l → c*(l+1-n:ℕ)*A l ≤ ∑ j ∈ Finset.Ico n (l+1), p j := hcmp.2
  let C := 2+2*B/(1-(1+c/4)^(-2:ℤ))
  have hden : 0 < 1-(1+c/4)^(-2:ℤ) := by
    rw [zpow_neg,zpow_ofNat]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith [sq_nonneg (c/4)] : 1 < (1+c/4)^2))
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x ∂volume) = 1 := by
    simpa [pow_two] using horth n n
  refine ⟨C,hC,?_⟩
  intro t n ht
  let z := Real.cosh t
  have hz : 1 < z := Real.one_lt_cosh.mpr ht.ne'
  have hzlower : t^2/2 ≤ z-1 := xuCosh_sub_one_lower t ht.le
  have hdiag (k : ℕ) := xuResolvent_diagonal_elementary w hw hpw (S k) (hnorm k) z hz
  by_cases ht1 : 1 ≤ t
  · calc
      _ ≤ 1/(z-1) := (hdiag n).2
      _ ≤ 2/t := by
        rw [show 2/t = 1/(t/2) by ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      _ ≤ C/t := by
        apply div_le_div_of_nonneg_right _ ht.le
        dsimp [C]
        linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB.le) hden.le]
  · let N := ⌈1/t⌉₊
    have hN : 1/t ≤ (N:ℝ) := Nat.le_ceil _
    have hN0 : 0 < N := by
      have hh : (0:ℝ) < N := (one_div_pos.mpr ht).trans_le hN
      exact_mod_cast hh
    have hNupper : (N:ℝ) ≤ 2/t := by
      have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/t)
      have h1 : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
      dsimp [N]
      rw [show 2/t = 1/t+1/t by ring]
      linarith
    let u (n : ℕ) := (S n).eval z/v n
    have hu0 : u 0 = 1 := by
      dsimp [u,v]
      have hh := eq_C_of_natDegree_eq_zero (hS 0).1
      have hconst : (S 0).eval z = (S 0).eval 1 := by
        calc
          _ = (S 0).coeff 0 := by simpa using congrArg (eval z) hh
          _ = _ := by symm; simpa using congrArg (eval 1) hh
      rw [hconst,div_self (hv 0).ne']
    have hrecU := xuResolvent_growth_recurrences S a b hv hrec0 hrec z
    obtain ⟨hu,hm,hsumU⟩ := xuWeighted_growth A p u (z-1) (sub_pos.mpr hz) hA hp (by rw [hu0]; norm_num)
      hrecU.1 hrecU.2
    have hblock := xuWeighted_growth_block A p u (z-1) c (sub_pos.mpr hz) hc hA (fun k => (hp k).le) hu hm hsumU hsum
    have hG (k : ℕ) : (1+c/4)*u k ≤ u (k+N) := by
      have hNt : 1 ≤ (N:ℝ)*t := (div_le_iff₀ ht).mp hN
      have hNt2 : 1 ≤ (N:ℝ)^2*t^2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hNt 2
        simpa only [one_pow,mul_pow] using h
      have hzz : 1/2 ≤ (z-1)*(N:ℝ)*((N:ℝ)+1) := by
        have h := mul_le_mul_of_nonneg_right hzlower (sq_nonneg (N:ℝ))
        have h' := mul_nonneg (sub_nonneg.mpr hz.le) (Nat.cast_nonneg (α := ℝ) N)
        nlinarith
      calc
        _ ≤ (1+(z-1)*c*(N:ℝ)*((N:ℝ)+1)/2)*u k := by
          apply mul_le_mul_of_nonneg_right _ (hu k).le
          have hh := mul_le_mul_of_nonneg_left hzz hc.le
          linarith
        _ ≤ _ := hblock k N
    let L (k : ℕ) := (S k).eval z
    have hL (k : ℕ) : L k = v k*u k := by dsimp [L,u]; rw [mul_div_cancel₀ _ (hv k).ne']
    have hLpos (k : ℕ) : 0 < L k := by rw [hL]; exact mul_pos (hv k) (hu k)
    let Psi (k : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (S k).eval x*w x/(z-x) ∂volume
    let rho (k : ℕ) := Psi k/L k
    have hPsi := xuResolvent_psi_equations w hw S hS horth (fun k => a (k+1)) b hrec0 hrec z hz
    have hW := xuWronskian_constant (fun k => a (k+1)) (fun k => b (k+1)) L Psi z
      (fun k => hrec k z) hPsi.1 hPsi.2
    have hdelta (k : ℕ) : rho k-rho (k+1) = 1/(A k*u k*u (k+1)) := by
      have h := xuWronskian_difference (fun k => a (k+1)) L Psi hLpos (fun k => hd.trans_le (ha k).1) hW k
      change rho k-rho (k+1) = _ at h
      rw [h,hL k,hL (k+1)]
      dsimp only [A]
      ring
    have hO (j : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < j) :=
      xuOrthonormal_lower hw S (fun k => ⟨(hS k).1,leadingCoeff_ne_zero.mp (hS k).2.ne'⟩) horth j R hR
    have hfac (k : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S k).eval x^2*w x/(z-x) ∂volume) = p k*u k^2*rho k := by
      have h := xuResolvent_factor w hw S (fun k => (hS k).1) hO z hz k k le_rfl
      simp only [← pow_two] at h
      rw [h]
      change L k*Psi k = p k*u k^2*rho k
      dsimp [p,rho]
      rw [hL k]
      field_simp [(hv k).ne',(hu k).ne'] <;> ring
    have hr (k : ℕ) : 0 ≤ rho k ∧ p k*u k^2*rho k ≤ 1/(z-1) := by
      have h := hdiag k
      rw [hfac] at h
      exact ⟨nonneg_of_mul_nonneg_right h.1 (mul_pos (hp k) (sq_pos_of_pos (hu k))),h.2⟩
    have hpLower (k : ℕ) : p 0/D ≤ p k :=
      (div_le_iff₀ hD0).mpr (by rw [mul_comm]; exact hglobal 0 k (by omega))
    have htU := xuGrowth_tendsto u (c/4) N (by positivity) (hu 0) hm hG
    have hlim := xuRho_tendsto p u rho (1/(z-1)) (p 0/D) (by positivity) (div_pos (hp 0) hD0) hpLower hu htU hr
    have hR := xuResolvent_diagonal_from_growth A p u rho (c/4) N B (by positivity) hN0 hB hA hp hu hm hG hcomp hdelta hlim n
    calc
      _ = p n*u n^2*rho n := hfac n
      _ ≤ B*N/(1-(1+c/4)^(-2:ℤ)) := hR
      _ ≤ B*(2/t)/(1-(1+c/4)^(-2:ℤ)) := by gcongr
      _ ≤ C/t := by
        dsimp [C]
        field_simp [ht.ne',hden.ne']
        nlinarith

open Polynomial in
private theorem xuJacobi_classical_diagonal (α δ : ℝ) (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ)
    (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, xuMonicOrthogonal (fun x : ℝ => (1-x)^α*(1+x)^δ) n (P n)) :
    let g (x : ℝ) := (1-x)^α*(1+x)^δ
    let h (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*g x ∂volume
    let S (n : ℕ) := C (1/Real.sqrt (h n))*P n
    ∃ C : ℝ, 0 < C ∧ ∀ t n, 0 < t →
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*g x/(Real.cosh t-x) ∂volume) ≤ C/t := by
  intro g h S
  have hw : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuJacobi_base_integrable α δ (by linarith) (by linarith)
  have hgc : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := by
    haveI : Fact (XuAnalytic (fun _ : ℝ => (0:ℝ))) := ⟨fun _ _ => analyticAt_const⟩
    have hh := xuJacobi_weight_continuousOn (W := fun _ : ℝ => (0:ℝ)) α δ 0
    have he : jacobiAngularWeight α δ (fun _ => 0) 0 = g := by
      ext x; simp [jacobiAngularWeight,evenAngularWeight,g]
    exact he ▸ hh
  have hgp (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < g x :=
    mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _) (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
  have hh (n : ℕ) : 0 < h n := xuMonic_norm_pos hw hgc hgp (P n) (hP n).1.ne_zero
  have hs (n : ℕ) : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr (hh n)
  obtain ⟨hS,hSn⟩ := xuNormalize_monic hw hgc hgp P hP
  have hS' (n : ℕ) : (S n).natDegree = n ∧ 0 < (S n).leadingCoeff := hS n
  have horth (i j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*g x ∂volume) = if i=j then 1 else 0 := (hSn i j).2
  let a (n : ℕ) := if n = 0 then 0 else ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S (n-1)).eval x*(S n).eval x*g x ∂volume
  let b (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x*(S n).eval x^2*g x ∂volume
  have hrec := xuWeighted_normalized_recurrence g hw S hS' horth
  have hrecS (n : ℕ) : X*S (n+1) = C (a (n+1))*S n+C (b (n+1))*S (n+1)+C (a (n+2))*S (n+2) := hrec.1 n
  have hrecS0 : X*S 0 = C (b 0)*S 0+C (a 1)*S 1 := hrec.2.1
  have hratio (n : ℕ) : a (n+1) = (S n).leadingCoeff/(S (n+1)).leadingCoeff := hrec.2.2 n
  have hlead (n : ℕ) : (S n).leadingCoeff = 1/Real.sqrt (h n) := by
    dsimp only [S]
    rw [leadingCoeff_mul,leadingCoeff_C,(hP n).1,mul_one]
  have ha' (n : ℕ) : a (n+1) = Real.sqrt (h (n+1))/Real.sqrt (h n) := by
    rw [hratio,hlead,hlead]
    field_simp [(hs n).ne',(hs (n+1)).ne']
  have hnorm (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*g x ∂volume) = 1 := by
    simpa [pow_two] using horth n n
  have hapos (n : ℕ) (hn : 1 ≤ n) : 0 < a n ∧ a n ≤ 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    refine ⟨by rw [ha']; exact div_pos (hs _) (hs _),?_⟩
    have h := xuWeighted_entry_bounds g hw (fun x hx => (hgp x hx).le) (S k) (S (k+1)) (hnorm k) (hnorm (k+1))
    exact (le_abs_self _).trans (by simpa [a] using h)
  have hbb (n : ℕ) : |b n| ≤ 1 := by
    simpa only [b,pow_two,mul_assoc] using xuWeighted_entry_bounds g hw (fun x hx => (hgp x hx).le) (S n) (S n) (hnorm n) (hnorm n)
  have hrecP := xuMonic_recurrence_from_normalized P S (fun n => 1/Real.sqrt (h n)) a b
    (fun n => one_div_pos.mpr (hs n)) (fun n => (hP n).1) (fun _ => rfl) hratio hrecS
  have hrecP0 := xuMonic_recurrence_zero P S (fun n => 1/Real.sqrt (h n)) (a 1) (b 0)
    (fun n => one_div_pos.mpr (hs n)) (fun _ => rfl) (by rw [hratio,hlead,hlead]) hrecS0
  obtain ⟨hbf,haf⟩ := xuJacobi_recurrence_formula α δ ha hd P hP a b hrecP
  obtain ⟨hb0,ha1⟩ := xuJacobi_recurrence_initial α δ ha hd P hP a b hrecP0 hrecP
  obtain ⟨K,hK,hK'⟩ := xuJacobi_squared_bounds (α+δ) (α-δ) (by linarith) a b
    (fun n hn => by simpa only [add_assoc] using hbf n hn)
    (fun n hn => by simpa only [add_assoc] using haf n hn)
  obtain ⟨d,K',hd',hK',hclass⟩ := xuClassical_bounds_from_squared a b K hK hapos hbb hK'
  have hPend (n : ℕ) : 0 < (P n).eval 1 := xuOrthogonal_endpoint_pos hw hgc hgp (hP n)
  have hSend (n : ℕ) : 0 < (S n).eval 1 := by
    change 0 < (C (1/Real.sqrt (h n))*P n).eval 1
    rw [eval_mul,eval_C]
    exact mul_pos (one_div_pos.mpr (hs n)) (hPend n)
  let r (n : ℕ) := (P (n+1)).eval 1/(P n).eval 1
  let pi (n : ℕ) := (S n).eval 1^2
  have hr0 : r 0 = 1-b 0 := by
    have hP0 : P 0 = 1 := eq_one_of_monic_natDegree_zero (hP 0).1 (hP 0).2.1
    have h := congrArg (eval 1) hrecP0
    simp [hP0] at h
    dsimp [r]
    rw [hP0,eval_one,div_one]
    linarith
  have hrecR (n : ℕ) : r (n+1) = 1-b (n+1)-a (n+1)^2/r n := by
    have hh := congrArg (eval 1) (hrecP n)
    simp only [eval_mul,eval_add,eval_X,eval_C,one_mul] at hh
    dsimp [r]
    field_simp [(hPend n).ne',(hPend (n+1)).ne']
    linear_combination -hh
  obtain ⟨hr₀,hr⟩ := xuJacobi_endpoint_ratio α δ ha hd r a b hr0 hrecR hb0 ha1 hbf haf
  have hpi (n : ℕ) : 0 < pi n := sq_pos_of_pos (hSend n)
  have hrel (n : ℕ) : pi (n+1)/pi n = r n^2/a (n+1)^2 := by
    dsimp [pi,r]
    rw [ha']
    have he (k : ℕ) : (S k).eval 1 = (P k).eval 1/Real.sqrt (h k) := by simp [S,div_eq_mul_inv,mul_comm]
    rw [he,he]
    field_simp [(hPend n).ne',(hs n).ne',(hs (n+1)).ne']
  have hratioP := xuJacobi_endpoint_weight_ratio α δ ha hd pi r a hpi (fun n => (hapos (n+1) (by omega)).1) hrel hr haf
  obtain ⟨C,hC,hlog⟩ := xuJacobi_endpoint_log_bounds α δ ha hd pi hpi hratioP
  obtain ⟨D,hD,hglob,hloc⟩ := xuEndpoint_comparison_all pi C hC.le hpi (fun n hn => (hlog n hn).1) (fun n hn => (hlog n hn).2)
  apply xuResolvent_diagonal_of_endpoint_comparison g hw (fun x hx => (hgp x hx).le) S hS' horth a b d D hd' hD
    (fun n => ⟨(hclass (n+1) (by omega)).1,(hapos (n+1) (by omega)).2⟩) hSend hglob hloc
  · intro x
    have h' := congrArg (eval x) hrecS0
    simpa [eval_mul,eval_add,eval_X,eval_C] using h'
  · intro n x
    have h' := congrArg (eval x) (hrecS n)
    simpa [eval_mul,eval_add,eval_X,eval_C] using h'
private theorem xuIntegral_reflect (f : ℝ → ℝ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, f (-x) ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume := by
  simp only [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp


open Polynomial in
open Polynomial in
private theorem xuJacobi_classical_diagonal_both (α δ : ℝ) (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ)
    (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, xuMonicOrthogonal (fun x : ℝ => (1-x)^α*(1+x)^δ) n (P n)) :
    let g (x : ℝ) := (1-x)^α*(1+x)^δ
    let h (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*g x ∂volume
    let S (n : ℕ) := C (1/Real.sqrt (h n))*P n
    ∃ C : ℝ, 0 < C ∧ ∀ t n, 0 < t →
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*g x/(Real.cosh t-x) ∂volume) ≤ C/t ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*g x/(Real.cosh t+x) ∂volume) ≤ C/t := by
  intro g h S
  let g' (x : ℝ) := (1-x)^δ*(1+x)^α
  have hg' : IntegrableOn g' (Set.Ioo (-1 : ℝ) 1) volume := xuJacobi_base_integrable δ α (by linarith) (by linarith)
  have hgref (x : ℝ) : g' x = g (-x) := by dsimp [g',g]; rw [sub_neg_eq_add,← sub_eq_add_neg,mul_comm]
  let R (n : ℕ) := C ((-1:ℝ)^n)*(P n).comp (-X)
  have hRdeg (n : ℕ) : (R n).natDegree = n := by
    change (C ((-1:ℝ)^n)*(P n).comp (-X)).natDegree = n
    rw [natDegree_C_mul (by positivity : (-1:ℝ)^n ≠ 0),natDegree_comp,(hP n).2.1]
    simp
  have hRm (n : ℕ) : (R n).Monic := by
    unfold Monic
    rw [show R n = C ((-1:ℝ)^n)*(P n).comp (-X) from rfl,leadingCoeff_mul,leadingCoeff_C,
      leadingCoeff_comp (by simp),(hP n).1,(hP n).2.1]
    simp only [leadingCoeff_neg,leadingCoeff_X,one_mul,← mul_pow]; norm_num
  have hRe (n : ℕ) (x : ℝ) : (R n).eval x = (-1:ℝ)^n*(P n).eval (-x) := by simp [R]
  have hR (n : ℕ) : xuMonicOrthogonal g' n (R n) := by
    refine ⟨hRm n,hRdeg n,?_⟩
    intro k hk
    refine ⟨xuIntegrable_weighted (by fun_prop) hg',?_⟩
    rw [show (fun x : ℝ => (R n).eval x*x^k*g' x) =
      fun x => ((-1:ℝ)^n*(-1:ℝ)^k)*((P n).eval (-x)*(-x)^k*g (-x)) by
        ext x; rw [hRe,hgref,neg_pow]; ring_nf
        rw [Nat.mul_comm k 2,pow_mul]; norm_num,
      integral_const_mul,xuIntegral_reflect (fun x => (P n).eval x*x^k*g x),((hP n).2.2 k hk).2,mul_zero]
  obtain ⟨C₁,hC₁,h₁⟩ := xuJacobi_classical_diagonal α δ ha hd P hP
  obtain ⟨C₂,hC₂,h₂⟩ := xuJacobi_classical_diagonal δ α hd ha R hR
  let h' (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x^2*g' x ∂volume
  let T (n : ℕ) := C (1/Real.sqrt (h' n))*R n
  have hhh (n : ℕ) : h' n = h n := by
    dsimp [h',h]
    simp_rw [hRe,hgref,mul_pow]
    have he : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    simp_rw [he,one_mul]
    exact xuIntegral_reflect (fun x => (P n).eval x^2*g x)
  have hTe (n : ℕ) (x : ℝ) : (T n).eval x = (-1:ℝ)^n*(S n).eval (-x) := by
    simp only [T,S,eval_mul,eval_C,hhh,hRe]
    ring
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro t n ht
  refine ⟨(h₁ t n ht).trans (div_le_div_of_nonneg_right (by linarith) ht.le),?_⟩
  have h₂' := h₂ t n ht
  change (∫ x in Set.Ioo (-1 : ℝ) 1, (T n).eval x^2*g' x/(Real.cosh t-x) ∂volume) ≤ C₂/t at h₂'
  simp_rw [hTe,hgref,mul_pow] at h₂'
  have he : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp_rw [he,one_mul] at h₂'
  have h := xuIntegral_reflect (fun x => (S n).eval x^2*g x/(Real.cosh t+x))
  simp only [← sub_eq_add_neg] at h
  rw [h] at h₂'
  exact h₂'.trans (div_le_div_of_nonneg_right (by linarith) ht.le)

private theorem xuDiscrete_increment_average (y : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : ∀ k ≤ N, |y k| ≤ A)
    (hd : ∀ k, k+1 < N → |(y (k+2)-y (k+1))-(y (k+1)-y k)| ≤ B)
    (k : ℕ) (hk : k < N) :
    |y (k+1)-y k| ≤ 2*A/(N : ℝ)+(N : ℝ)*B := by
  let d := fun k => y (k+1)-y k
  have hstep (j : ℕ) (hj : j+1 < N) : |d (j+1)-d j| ≤ B := hd j hj
  have htel (l m : ℕ) (hlm : l ≤ m) (hm : m < N) :
      |d m-d l| ≤ ((m-l : ℕ) : ℝ)*B := by
    induction m with
    | zero =>
      have hl : l = 0 := by omega
      subst l; simp
    | succ m ih =>
      by_cases hl : l=m+1
      · subst l
        simp
      · have hle : l ≤ m := by omega
        have hm' : m < N := by omega
        calc
          _ ≤ |d (m+1)-d m|+|d m-d l| := abs_sub_le _ _ _
          _ ≤ B+((m-l : ℕ) : ℝ)*B := add_le_add (hstep m hm) (ih hle hm')
          _ = _ := by rw [show m+1-l=m-l+1 by omega,Nat.cast_add,Nat.cast_one]; ring
  have hdiff (j : ℕ) (hj : j < N) : |d k-d j| ≤ (N : ℝ)*B := by
    rcases le_total j k with h | h
    · exact (htel j k h hk).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k-j ≤ N by omega)) hB)
    · rw [abs_sub_comm]
      exact (htel k j h hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-k ≤ N by omega)) hB)
  have hsum (m : ℕ) : (∑ j ∈ Finset.range m, d j) = y m-y 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; dsimp [d]; ring
  have hsumdiff : |∑ j ∈ Finset.range N, (d k-d j)| ≤ (N : ℝ)^2*B := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, |d k-d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, ((N : ℝ)*B) := Finset.sum_le_sum
        (fun j hj => hdiff j (Finset.mem_range.mp hj))
      _ = (N : ℝ)^2*B := by simp [pow_two,nsmul_eq_mul,mul_assoc]
  have hidentity : (N : ℝ)*d k = (y N-y 0)+(∑ j ∈ Finset.range N, (d k-d j)) := by
    rw [Finset.sum_sub_distrib,hsum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  have hy' : |y N-y 0| ≤ 2*A := by
    calc
      _ ≤ |y N|+|y 0| := abs_sub _ _
      _ ≤ A+A := add_le_add (hy N le_rfl) (hy 0 (Nat.zero_le _))
      _ = _ := by ring
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (le_of_mul_le_mul_left ?_ hN0)
  calc
    (N : ℝ)*|y (k+1)-y k| = |(N : ℝ)*d k| := by rw [abs_mul,abs_of_pos hN0]
    _ ≤ |y N-y 0|+|∑ j ∈ Finset.range N, (d k-d j)| := by rw [hidentity]; exact abs_add_le _ _
    _ ≤ 2*A+(N : ℝ)^2*B := add_le_add hy' hsumdiff
    _ = _ := by field_simp <;> ring
private theorem xuRecurrence_second_difference (a c b z u v w ε δ M : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (ha : |a-1/2| ≤ ε) (hc : |c-1/2| ≤ ε) (hb : |b| ≤ ε)
    (hz : |z-1| ≤ δ) (hu : |u| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M)
    (hrec : a*u+b*v+c*w=z*v) :
    |w-2*v+u| ≤ 2*(δ+3*ε)*M := by
  have he : w-2*v+u = 2*((1/2-a)*u+(z-1-b)*v+(1/2-c)*w) := by
    linear_combination 2*hrec
  have ha' : |1/2-a| ≤ ε := by rwa [abs_sub_comm]
  have hc' : |1/2-c| ≤ ε := by rwa [abs_sub_comm]
  have hz' : |z-1-b| ≤ δ+ε := (abs_sub (z-1) b).trans (add_le_add hz hb)
  rw [he,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  rw [mul_assoc (2 : ℝ) (δ+3*ε) M]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ |(1/2-a)*u|+|(z-1-b)*v|+|(1/2-c)*w| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε*M+(δ+ε)*M+ε*M := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul ha' hu (abs_nonneg _) hε)
        (mul_le_mul hz' hv (abs_nonneg _) (add_nonneg hδ hε))) (mul_le_mul hc' hw (abs_nonneg _) hε)
    _ = _ := by ring

private theorem xuLocal_resolvent_shift_general (R : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (z t C K : ℝ) (ht : 0 < t) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hz : |z-1| ≤ 2*t^2)
    (ha : ∀ n, |a n-1/2| ≤ K/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ K/((n : ℝ)+1)^2)
    (hR : ∀ i j, |R i j| ≤ C/t*Real.exp (-t*|(i : ℝ)-(j : ℝ)|))
    (hsym : ∀ i j, R i j = R j i)
    (hrec : ∀ n j, z*R (n+1) j-a n*R n j-b n*R (n+1) j-a (n+1)*R (n+2) j =
      if n+1=j then 1 else 0) (i j : ℕ) (hij : i ≤ j) :
    |R (i+1) (j+1)-R i j| ≤ 100*K*(t+1/((i : ℝ)+1))*(C/t*Real.exp (-t*((j : ℝ)-(i : ℝ)))) := by
  have hK0 : 0 ≤ K := by linarith
  let m := (i : ℝ)+1; let η := t+1/m
  let M := C/t*Real.exp (-t*((j : ℝ)-(i : ℝ)))
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hm0 : 0 < m := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM' (u v : ℕ) (h : j-i ≤ v-u) (huv : u ≤ v) : |R u v| ≤ M := by
    have h' : (j : ℝ)-(i : ℝ) ≤ (v : ℝ)-(u : ℝ) := by
      rw [← Nat.cast_sub hij,← Nat.cast_sub huv]
      exact_mod_cast h
    refine (hR u v).trans ?_; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast huv)),neg_sub]
    dsimp [M]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h' (neg_nonpos.mpr ht.le))) (by positivity)
  by_cases hsmall : η ≤ 1/8
  · let N := ⌊1/(4*η)⌋₊
    have hNle : (N : ℝ) ≤ 1/(4*η) := Nat.floor_le (by positivity)
    have hNgt : 1/(4*η) < (N : ℝ)+1 := Nat.lt_floor_add_one _
    have htwo : 2 ≤ 1/(4*η) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hN2 : 1 ≤ N := by
      by_contra hn
      have he : N=0 := by omega
      rw [he,Nat.cast_zero,zero_add] at hNgt; linarith
    have hN0 : 0 < (N : ℝ) := by positivity
    have hηm : 1 ≤ η*m := by
      dsimp [η]; rw [add_mul,div_mul_cancel₀ _ hm0.ne']
      nlinarith
    have hNm : 4*(N : ℝ) ≤ m := by
      have hh : 1/(4*η) ≤ m/4 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
      linarith
    have hNi : N ≤ i := by
      have hh : 4*N ≤ i+1 := by
        dsimp [m] at hNm
        exact_mod_cast hNm
      omega
    have hNη : (N : ℝ)*η ≤ 1/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4*η)).1 hNle
      nlinarith
    have hηN : 1/8 ≤ (N : ℝ)*η := by
      have h' := (div_lt_iff₀ (by positivity : 0 < 4*η)).1 hNgt
      nlinarith
    have hNe (L : ℕ) (hL : L=N ∨ L=N+1) :
        2*M/(L : ℝ)+(L : ℝ)*(28*K*η^2*M) ≤ 50*K*η*M := by
      have hL0 : 0 < (L : ℝ) := by rcases hL with rfl | rfl <;> positivity
      have hLη₁ : 1/8 ≤ (L : ℝ)*η := by
        rcases hL with rfl | rfl
        · exact hηN
        · push_cast
          nlinarith
      have hLη₂ : (L : ℝ)*η ≤ 1/2 := by
        rcases hL with rfl | rfl
        · linarith
        · push_cast
          nlinarith
      have hlow : 2*M/(L : ℝ) ≤ 16*η*M := by
        apply (div_le_iff₀ hL0).2; nlinarith [mul_le_mul_of_nonneg_right hLη₁ hM]
      have hhigh : (L : ℝ)*(28*K*η^2*M) ≤ 14*K*η*M := by
        nlinarith [mul_le_mul_of_nonneg_right hLη₂ (show 0 ≤ 28*K*η*M by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hη.le hM)]
    have hcoef (n : ℕ) (hn : i-N ≤ n) :
        |a n-1/2| ≤ 4*K*η^2 ∧ |b n| ≤ 4*K*η^2 := by
      have hhalf : m/2 ≤ (n : ℝ)+1 := by
        have hn' : ((i-N : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
        rw [Nat.cast_sub hNi] at hn'; dsimp [m] at hNm ⊢
        linarith
      have hinv : 1/((n : ℝ)+1) ≤ 2*η := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_left hhalf hη.le]
      have hs : 1/((n : ℝ)+1)^2 ≤ 4*η^2 := by
        have h := pow_le_pow_left₀ (show 0 ≤ 1/((n : ℝ)+1) by positivity) hinv 2
        rw [div_pow,one_pow,mul_pow] at h; norm_num at h
        simpa only [one_div] using h
      have hs' : K/((n : ℝ)+1)^2 ≤ 4*K*η^2 := by
        calc
          _ = K*(1/((n : ℝ)+1)^2) := by ring
          _ ≤ K*(4*η^2) := mul_le_mul_of_nonneg_left hs (by linarith)
          _ = _ := by ring
      exact ⟨(ha n).trans hs',(hb n).trans hs'⟩
    have hz' : |z-1| ≤ 2*K*η^2 := by
      have htη : t ≤ η := by dsimp [η]; linarith [show 0 ≤ 1/m by positivity]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htη 2) (by norm_num : (0:ℝ) ≤ 2)
      exact hz.trans (h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg η)]))
    have hsec (n l : ℕ) (hn : i-N ≤ n) (hnl : n+1 ≠ l)
        (h0 : |R n l| ≤ M) (h1 : |R (n+1) l| ≤ M) (h2 : |R (n+2) l| ≤ M) :
        |(R (n+2) l-R (n+1) l)-(R (n+1) l-R n l)| ≤ 28*K*η^2*M := by
      have hr := hrec n l; rw [if_neg hnl] at hr
      have he := xuRecurrence_second_difference (a n) (a (n+1)) (b n) z (R n l) (R (n+1) l) (R (n+2) l)
        (4*K*η^2) (2*K*η^2) M (by positivity) (by positivity) hM (hcoef n hn).1
        (hcoef (n+1) (by omega)).1 (hcoef n hn).2 hz' h0 h1 h2 (by linarith)
      convert he using 1 <;> ring_nf
    let y := fun k : ℕ => R (i-N+k) (j+1)
    have hy (k : ℕ) (hk : k ≤ N+1) : |y k| ≤ M := hM' _ _ (by omega) (by omega)
    have hyd (k : ℕ) (hk : k+1 < N+1) :
        |(y (k+2)-y (k+1))-(y (k+1)-y k)| ≤ 28*K*η^2*M := by
      have h := hsec (i-N+k) (j+1) (by omega) (by omega) (hy k (by omega))
        (hy (k+1) (by omega)) (hy (k+2) (by omega))
      simpa only [y,Nat.add_assoc] using h
    have hleft := (xuDiscrete_increment_average y (N+1) (by omega) M (28*K*η^2*M) hM (by positivity) hy hyd N (by omega)).trans
      (hNe (N+1) (Or.inr rfl))
    have hleft' : |R (i+1) (j+1)-R i (j+1)| ≤ 50*K*η*M := by
      simpa only [y,show i-N+(N+1)=i+1 by omega,show i-N+N=i by omega] using hleft
    let y' := fun k : ℕ => R (j+k) i
    have hy' (k : ℕ) (hk : k ≤ N) : |y' k| ≤ M := by
      dsimp [y']; rw [hsym]
      exact hM' _ _ (by omega) (by omega)
    have hyd' (k : ℕ) (hk : k+1 < N) :
        |(y' (k+2)-y' (k+1))-(y' (k+1)-y' k)| ≤ 28*K*η^2*M := by
      have h := hsec (j+k) i (by omega) (by omega) (hy' k (by omega))
        (hy' (k+1) (by omega)) (hy' (k+2) (by omega))
      simpa only [y',Nat.add_assoc] using h
    have hright := (xuDiscrete_increment_average y' N (by omega) M (28*K*η^2*M) hM (by positivity) hy' hyd' 0 (by omega)).trans
      (hNe N (Or.inl rfl))
    have hright' : |R i (j+1)-R i j| ≤ 50*K*η*M := by
      simpa only [y',zero_add,Nat.add_zero,hsym (j+1) i,hsym j i] using hright
    change _ ≤ 100*K*η*M
    calc
      _ ≤ |R (i+1) (j+1)-R i (j+1)|+|R i (j+1)-R i j| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · have hη' : 1/8 ≤ η := by linarith
    change _ ≤ 100*K*η*M
    calc
      _ ≤ |R (i+1) (j+1)|+|R i j| := abs_sub _ _
      _ ≤ M+M := add_le_add (hM' _ _ (by omega) (by omega)) (hM' _ _ le_rfl hij)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hη' hM, mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hη.le hM)]

private theorem xuSinh_bound (t : ℝ) (ht : 0 ≤ t) :
    Real.sinh t^2 ≤ t^2*Real.exp (2*t) := by
  have he := Real.add_one_le_exp (-2*t)
  have he' := mul_le_mul_of_nonneg_left he (Real.exp_pos t).le; rw [← Real.exp_add] at he'
  rw [show t + -2*t = -t by ring] at he'
  have hs : Real.sinh t ≤ t*Real.exp t := by
    rw [Real.sinh_eq]; linarith
  have hs0 := Real.sinh_nonneg_iff.mpr ht
  calc
    _ ≤ (t*Real.exp t)^2 := pow_le_pow_left₀ hs0 hs 2
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; norm_num
private theorem xuHyperbolic_bounds (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t^2/2 ≤ Real.cosh t-1 ∧ |Real.cosh t-1| ≤ 2*t^2 ∧
    t^2/4 ≤ Real.cosh t-Real.cosh (t/2) ∧ Real.exp (t/2) ≤ 3 ∧ Real.exp (-t/2) ≤ 1 := by
  have h₀ : t/2 ≤ Real.sinh (t/2) := Real.self_le_sinh_iff.2 (by positivity)
  have hs := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) h₀ 2
  have hcosh : Real.cosh t = 1+2*Real.sinh (t/2)^2 := by
    nth_rw 1 [show t=2*(t/2) by ring]
    rw [Real.cosh_two_mul]; nlinarith [Real.cosh_sq_sub_sinh_sq (t/2)]
  have hl : t^2/2 ≤ Real.cosh t-1 := by rw [hcosh]; nlinarith
  have he : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr ht1).trans Real.exp_one_lt_three.le
  have hu := xuSinh_bound (t/2) (by positivity)
  rw [show 2*(t/2)=t by ring] at hu
  have hU : Real.cosh t-1 ≤ 2*t^2 := by
    rw [hcosh]; nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (t/2))]
  have hdiff : Real.cosh t-Real.cosh (t/2) =
      2*Real.sinh (3*t/4)*Real.sinh (t/4) := by
    calc
      _ = Real.cosh (3*t/4+t/4)-Real.cosh (3*t/4-t/4) := by
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.cosh_add,Real.cosh_sub]; ring
  have h₁ : 3*t/4 ≤ Real.sinh (3*t/4) := Real.self_le_sinh_iff.2 (by positivity)
  have h₂ : t/4 ≤ Real.sinh (t/4) := Real.self_le_sinh_iff.2 (by positivity)
  have hprod := mul_le_mul h₁ h₂ (by positivity : 0 ≤ t/4)
    (Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ 3*t/4))
  refine ⟨hl,?_,?_,?_,?_⟩
  · rwa [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh t))]
  · rw [hdiff]; nlinarith
  · exact (Real.exp_le_exp.mpr (by linarith : t/2 ≤ 1)).trans Real.exp_one_lt_three.le
  · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
private theorem xuTail_nonneg (y a b : ℕ → ℝ) (z : ℝ) (L : ℕ)
    (ha : ∀ n, 0 ≤ a n)
    (hrows : ∀ n ≥ L, 0 < z-b n-a n-a (n+1))
    (hleft : 0 ≤ y L)
    (hEventually : Filter.Eventually (fun n => 0 ≤ y n) Filter.atTop)
    (hineq : ∀ n ≥ L, 0 ≤ z*y (n+1)-a n*y n-b n*y (n+1)-a (n+1)*y (n+2)) :
    ∀ n ≥ L, 0 ≤ y n := by
  intro n hn
  by_contra hneg
  push_neg at hneg
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hEventually; let U := max (n+1) (N+1)
  let s := Finset.Icc L U
  have hns : n ∈ s := Finset.mem_Icc.mpr ⟨hn,by dsimp [U]; omega⟩
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image y ⟨n,hns⟩
  have hkneg := lt_of_le_of_lt (hmin n hns) hneg; have hk' := Finset.mem_Icc.mp hk
  have hkL : L < k := by
    by_contra he
    have h : k=L := by omega
    rw [h] at hkneg; linarith
  have hkU : k < U := by
    by_contra he
    have h : k=U := by omega
    have hU : N ≤ U := by dsimp [U]; omega
    rw [h] at hkneg; linarith [hN U hU]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hl : l ≥ L := by omega
  have hprev := hmin l (Finset.mem_Icc.mpr ⟨hl,by omega⟩)
  have hnext := hmin (l+2) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have h := hineq l hl; have hrow := hrows l hl
  have h1 := mul_le_mul_of_nonneg_left hprev (ha l)
  have h2 := mul_le_mul_of_nonneg_left hnext (ha (l+1)); nlinarith [mul_neg_of_pos_of_neg hrow hkneg]


private theorem xuTail_resolvent_shift_general (R : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (t C K : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 < C) (hK : 1 ≤ K)
    (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, |a n-1/2| ≤ K/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ K/((n : ℝ)+1)^2)
    (had : ∀ n, |a (n+1)-a n| ≤ 2*K/((n : ℝ)+1)^3)
    (hbd : ∀ n, |b (n+1)-b n| ≤ 2*K/((n : ℝ)+1)^3)
    (hR : ∀ i j, |R i j| ≤ C/t*Real.exp (-t*|(i : ℝ)-(j : ℝ)|))
    (hsym : ∀ i j, R i j = R j i)
    (hrec : ∀ n j, Real.cosh t*R (n+1) j-a n*R n j-b n*R (n+1) j-a (n+1)*R (n+2) j =
      if n+1=j then 1 else 0) (i j : ℕ) (hij : i ≤ j)
    (hi : 2 ≤ i) (hlarge : 16*K ≤ ((i : ℝ)+1)*t) :
    |R (i+1) (j+1)-R i j| ≤ 1000000*K*C/(((i : ℝ)+1)*t)^3 := by
  have hK0 : 0 ≤ K := by linarith
  let m := (i : ℝ)+1; let L := i/2
  let z := Real.cosh t; let D := fun n => R (n+1) (j+1)-R n j
  let A := 200*K*C/(m*t)^3; let B := 200*K*C
  let E := fun n : ℕ => Real.exp (-t*((n : ℝ)-(L : ℝ))/2); let v := fun n => A+B*E n
  have hm : 0 < m := by dsimp [m]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hL (n : ℕ) (hn : L ≤ n) : m/2 ≤ (n : ℝ)+1 := by
    have h : i+1 ≤ 2*(n+1) := by dsimp [L] at hn; omega
    try dsimp [m]
    have h' : (i : ℝ)+1 ≤ 2*((n : ℝ)+1) := by exact_mod_cast h
    linarith
  have hL' : L ≤ i := by dsimp [L]; omega
  have ht2 : 256*K/m^2 ≤ t^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (16 : ℝ)*K) hlarge 2
    rw [mul_pow] at h; apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ K by linarith)]
  have ht4 : 4*K/m^2 ≤ t^2/64 := by
    rw [show 4*K/m^2 = (256*K/m^2)/64 by ring]
    exact div_le_div_of_nonneg_right ht2 (by norm_num)
  have hcoeff (n : ℕ) (hn : L ≤ n) : K/((n : ℝ)+1)^2 ≤ 4*K/m^2 ∧ 2*K/((n : ℝ)+1)^3 ≤ 16*K/m^3 := by
    have h := hL n hn; have h2 : m^2 ≤ 4*((n : ℝ)+1)^2 := by nlinarith
    have h3 : m^3 ≤ 8*((n : ℝ)+1)^3 := by
      have hm' : m ≤ 2*((n : ℝ)+1) := by linarith
      have he := pow_le_pow_left₀ hm.le hm' 3; nlinarith
    constructor
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ K by linarith)]
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ K by linarith)]
  obtain ⟨hz0,hz1,hz2,hep,hen⟩ := xuHyperbolic_bounds t ht.le ht1
  have hrows (n : ℕ) (hn : L ≤ n) : t^2/4 ≤ z-b (n+1)-a (n+1)-a (n+2) := by
    have h1 := (abs_le.mp ((ha (n+1)).trans (hcoeff (n+1) (by omega)).1)).2
    have h2 := (abs_le.mp ((ha (n+2)).trans (hcoeff (n+2) (by omega)).1)).2
    have h3 := (abs_le.mp ((hb (n+1)).trans (hcoeff (n+1) (by omega)).1)).2
    try dsimp [z]
    have h1' := h1.trans ht4; have h2' := h2.trans ht4
    have h3' := h3.trans ht4; nlinarith only [hz0,h1',h2',h3',sq_nonneg t]
  have hexp (n : ℕ) (hn : L ≤ n) :
      0 ≤ z*E (n+1)-a (n+1)*E n-b (n+1)*E (n+1)-a (n+2)*E (n+2) := by
    have hE₁ : E n = Real.exp (t/2)*E (n+1) := by
      try dsimp [E]
      rw [← Real.exp_add]; push_cast
      congr 1; ring
    have hE₂ : E (n+2) = Real.exp (-t/2)*E (n+1) := by
      try dsimp [E]
      rw [← Real.exp_add]; push_cast
      congr 1; ring
    rw [hE₁,hE₂,show z*E (n+1)-a (n+1)*(Real.exp (t/2)*E (n+1))-b (n+1)*E (n+1)-
        a (n+2)*(Real.exp (-t/2)*E (n+1)) =
        (z-a (n+1)*Real.exp (t/2)-b (n+1)-a (n+2)*Real.exp (-t/2))*E (n+1) by ring]
    apply mul_nonneg _ (Real.exp_pos _).le; have h1 := (abs_le.mp ((ha (n+1)).trans (hcoeff (n+1) (by omega)).1)).2
    have h2 := (abs_le.mp ((ha (n+2)).trans (hcoeff (n+2) (by omega)).1)).2
    have h3 := (abs_le.mp ((hb (n+1)).trans (hcoeff (n+1) (by omega)).1)).2
    have hm₁ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (t/2)).le
    have hm₂ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t/2)).le
    have he₁ := mul_le_mul_of_nonneg_left hep (by positivity : 0 ≤ 4*K/m^2)
    have he₂ := mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ 4*K/m^2)
    have hcosh : Real.cosh (t/2) = (Real.exp (t/2)+Real.exp (-t/2))/2 := by rw [Real.cosh_eq]; ring_nf
    try dsimp [z]
    have hq₁ := (hm₁.trans he₁).trans (mul_le_mul_of_nonneg_right ht4 (by norm_num : 0 ≤ (3 : ℝ)))
    have hq₂ := (hm₂.trans he₂).trans (mul_le_mul_of_nonneg_right ht4 (by norm_num : 0 ≤ (1 : ℝ)))
    nlinarith only [hq₁,hq₂,h3.trans ht4,hz2,hcosh]
  have hR0 (n k : ℕ) : |R n k| ≤ C/t :=
    (hR n k).trans (by
      have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (abs_nonneg ((n : ℝ)-(k : ℝ))))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (show 0 ≤ C/t by positivity))
  have hsrc (n : ℕ) (hn : L ≤ n) :
      |z*D (n+1)-a (n+1)*D n-b (n+1)*D (n+1)-a (n+2)*D (n+2)| ≤ 48*K*C/(m^3*t) := by
    have hr₀ := hrec n j; have hr₁ := hrec (n+1) (j+1)
    have he : (if n+1+1=j+1 then (1 : ℝ) else 0) = (if n+1=j then 1 else 0) := by
      split <;> split <;> simp_all <;> omega
    rw [he] at hr₁
    have hh : z*D (n+1)-a (n+1)*D n-b (n+1)*D (n+1)-a (n+2)*D (n+2) =
        (a (n+1)-a n)*R n j+(b (n+1)-b n)*R (n+1) j+(a (n+2)-a (n+1))*R (n+2) j := by
      try dsimp [D,z]
      linear_combination hr₁-hr₀
    rw [hh]
    calc
      _ ≤ |(a (n+1)-a n)*R n j|+|(b (n+1)-b n)*R (n+1) j|+|(a (n+2)-a (n+1))*R (n+2) j| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (16*K/m^3)*(C/t)+(16*K/m^3)*(C/t)+(16*K/m^3)*(C/t) := by
        simp_rw [abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul ((had n).trans (hcoeff n hn).2) (hR0 n j) (abs_nonneg _) (by positivity))
          (mul_le_mul ((hbd n).trans (hcoeff n hn).2) (hR0 (n+1) j) (abs_nonneg _) (by positivity)))
          (mul_le_mul ((had (n+1)).trans (hcoeff (n+1) (by omega)).2) (hR0 (n+2) j) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hv (n : ℕ) (hn : L ≤ n) :
      48*K*C/(m^3*t) ≤ z*v (n+1)-a (n+1)*v n-b (n+1)*v (n+1)-a (n+2)*v (n+2) := by
    have he : z*v (n+1)-a (n+1)*v n-b (n+1)*v (n+1)-a (n+2)*v (n+2) =
      (z-b (n+1)-a (n+1)-a (n+2))*A +
      B*(z*E (n+1)-a (n+1)*E n-b (n+1)*E (n+1)-a (n+2)*E (n+2)) := by
        try dsimp [v]; ring
    rw [he]
    calc
      _ ≤ (t^2/4)*A := by
        try dsimp [A]
        field_simp; nlinarith [mul_nonneg (mul_nonneg hC.le hK0) (sq_nonneg t)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (hrows n hn) hA.le; linarith [mul_nonneg hB.le (hexp n hn)]
  have hleft : |D L| ≤ v L := by
    have hl := xuLocal_resolvent_shift_general R a b z t C K ht hC.le hK hz1 ha hb hR hsym hrec L j (hL'.trans hij)
    have hl2 := hL L le_rfl
    have htL : 1 ≤ ((L : ℝ)+1)*t := by
      nlinarith [mul_le_mul_of_nonneg_right hl2 ht.le]
    have hsmall : 1/((L : ℝ)+1) ≤ t := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hExp : Real.exp (-t*((j : ℝ)-(L : ℝ))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr; have hr : (L : ℝ) ≤ j := by exact_mod_cast hL'.trans hij
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sub_nonneg.mpr hr)
    change |D L| ≤ _; refine hl.trans ?_
    calc
      _ ≤ 100*K*(2*t)*(C/t*1) := by
        apply mul_le_mul
        · nlinarith
        · exact mul_le_mul_of_nonneg_left hExp (by positivity)
        · positivity
        · positivity
      _ = B := by dsimp [B]; field_simp <;> ring
      _ ≤ v L := by dsimp [v,E]; simp; positivity
  have hvanish : Filter.Eventually (fun n => |D n| ≤ A) Filter.atTop := by
    have htend (k : ℕ) : Filter.Tendsto (fun n : ℕ => -t*((n : ℝ)-(k : ℝ))) Filter.atTop Filter.atBot := by
      apply Filter.tendsto_atBot.mpr; intro r
      obtain ⟨N,hN⟩ := exists_nat_gt ((k : ℝ)-r/t)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hdiff : -r/t < (N : ℝ)-k := by
        apply lt_sub_iff_add_lt.mpr; rw [neg_div,add_comm,← sub_eq_add_neg]
        exact hN
      have h := (div_lt_iff₀ ht).1 hdiff; nlinarith [mul_le_mul_of_nonneg_left hn' ht.le]
    have hlim : Filter.Tendsto (fun n : ℕ => C/t*Real.exp (-t*((n : ℝ)-(j : ℝ)))) Filter.atTop (nhds 0) := by
      have h := (Real.tendsto_exp_atBot.comp (htend j)).const_mul (C/t); simpa using h
    have hlim' := hlim.add hlim; rw [add_zero] at hlim'
    have hev := hlim'.eventually_le_const hA
    filter_upwards [hev,Filter.eventually_ge_atTop j] with n hn hn'
    have hr : (j : ℝ) ≤ n := by exact_mod_cast hn'
    have hR₁ := hR (n+1) (j+1); have hR₂ := hR n j
    push_cast at hR₁
    rw [show (n : ℝ)+1-((j : ℝ)+1)=(n : ℝ)-(j : ℝ) by ring,
      abs_of_nonneg (sub_nonneg.mpr hr)] at hR₁
    rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hR₂; exact ((abs_sub _ _).trans (add_le_add hR₁ hR₂)).trans hn
  have hcomp (s : ℝ) (hs : s=1 ∨ s = -1) : 0 ≤ v i+s*D i := by
    let y := fun n => v n+s*D n
    have hleft' : 0 ≤ y L := by
      try dsimp [y]
      have hh := abs_le.mp hleft
      rcases hs with rfl | rfl <;> linarith
    have hevent : Filter.Eventually (fun n => 0 ≤ y n) Filter.atTop := by
      filter_upwards [hvanish] with n hn; have hh := abs_le.mp hn
      try dsimp [y,v]
      have he : 0 ≤ B*E n := mul_nonneg hB.le (Real.exp_pos _).le
      rcases hs with rfl | rfl <;> linarith
    apply xuTail_nonneg y (fun n => a (n+1)) (fun n => b (n+1)) z L (fun n => ha0 _) (fun n hn =>
      lt_of_lt_of_le (by positivity : 0 < t^2/4) (hrows n hn)) hleft' hevent _ i hL'
    intro n hn
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hh := hsrc n hn; have hr := hv n hn
    change 0 ≤ z*(v (n+1)+s*D (n+1))-a (n+1)*(v n+s*D n)-b (n+1)*(v (n+1)+s*D (n+1))-a (n+2)*(v (n+2)+s*D (n+2))
    have hsign : -(48*K*C/(m^3*t)) ≤ s*(z*D (n+1)-a (n+1)*D n-b (n+1)*D (n+1)-a (n+2)*D (n+2)) := by
      apply (abs_le.mp (show |s*(z*D (n+1)-a (n+1)*D n-b (n+1)*D (n+1)-a (n+2)*D (n+2))| ≤ 48*K*C/(m^3*t) by
        rw [abs_mul,hs',one_mul]; exact hh)).1
    linarith
  have hD : |D i| ≤ v i := by
    apply abs_le.mpr
    constructor <;> linarith [hcomp 1 (Or.inl rfl),hcomp (-1) (Or.inr rfl)]
  have hiL : m/3 ≤ (i : ℝ)-(L : ℝ) := by
    have h : 2*L ≤ i := by dsimp [L]; omega
    have h' : (2 : ℝ)*(L : ℝ) ≤ i := by exact_mod_cast h
    have hi' : 2 ≤ (i : ℝ) := by exact_mod_cast hi
    try dsimp [m]
    linarith
  have hE : E i ≤ 1296/(m*t)^3 := by
    have hE' : E i ≤ Real.exp (-(m*t)/6) := by
      apply Real.exp_le_exp.mpr
      try dsimp [E]
      nlinarith [mul_le_mul_of_nonneg_left hiL ht.le]
    refine hE'.trans ?_
    have h : ((m*t/6)^3)/6 ≤ Real.exp (m*t/6) := by
      simpa [Nat.factorial] using (Real.pow_div_factorial_le_exp (m*t/6) (show 0 ≤ m*t/6 by positivity) 3)
    rw [show -(m*t)/6 = -(m*t/6) by ring,Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1296/(m*t)^3)
    have he : 1296/(m*t)^3*((m*t/6)^3/6)=1 := by field_simp <;> ring
    rwa [he] at h'
  change |D i| ≤ 1000000*K*C/(m*t)^3; refine hD.trans ?_
  try dsimp [v,A,B]
  have hh := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 200*K*C)
  calc
    _ ≤ 200*K*C/(m*t)^3+200*K*C*(1296/(m*t)^3) := add_le_add le_rfl hh
    _ = 259400*K*C/(m*t)^3 := by ring
    _ ≤ _ := by gcongr <;> norm_num

private theorem xuIntegrated_kernel_shift (F : ℝ → ℝ) (hf : IntegrableOn F (Set.Ioo (0 : ℝ) 1) volume)
    (m d C : ℝ) (hm : 1 ≤ m) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hl : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |F t| ≤ C*(t^2+t/m)*Real.exp (-d*t))
    (hh : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 16 ≤ m*t → |F t| ≤ C/(m^3*t)) :
    |∫ t in Set.Ioo (0 : ℝ) 1, F t ∂volume| ≤
      20000*C*(1+Real.log m)/(m*(m+d)^2) := by
  have hm0 : 0 < m := by linarith
  have hfAbs : IntegrableOn (fun t => |F t|) (Set.Ioo (0 : ℝ) 1) volume := hf.abs
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm
  by_cases hfar : m ≤ d
  · have hd0 : 0 < d := lt_of_lt_of_le hm0 hfar
    have hmajor (t : ℝ) (ht : 0 < t) : C*(t^2+t/m)*Real.exp (-d*t) ≤
        C*(10/(m*d))*Real.exp (-d*t/2) := by
      have h1 : d*t/2 ≤ Real.exp (d*t/2) := by linarith [Real.add_one_le_exp (d*t/2)]
      have h2 : (d*t/2)^2/2 ≤ Real.exp (d*t/2) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (d*t/2) (by positivity) 2
      have h11 : t ≤ 2/d*Real.exp (d*t/2) := by
        rw [div_mul_eq_mul_div]; apply (le_div_iff₀ hd0).2
        linarith
      have h22 : t^2 ≤ 8/d^2*Real.exp (d*t/2) := by
        rw [div_mul_eq_mul_div]; apply (le_div_iff₀ (by positivity : 0 < d^2)).2
        nlinarith
      have hc' : 8/d^2+2/(m*d) ≤ 10/(m*d) := by
        rw [show 10/(m*d)=8/(m*d)+2/(m*d) by ring]
        gcongr <;> nlinarith
      calc
        _ ≤ C*(8/d^2*Real.exp (d*t/2)+(2/d*Real.exp (d*t/2))/m)*Real.exp (-d*t) := by gcongr
        _ = C*(8/d^2+2/(m*d))*Real.exp (-d*t/2) := by
          rw [show C*(8/d^2*Real.exp (d*t/2)+(2/d*Real.exp (d*t/2))/m)*Real.exp (-d*t) =
            C*(8/d^2+2/(m*d))*(Real.exp (d*t/2)*Real.exp (-d*t)) by ring,
            ← Real.exp_add]
          congr 1; ring
        _ ≤ _ := by gcongr
    have hi : IntegrableOn (fun t : ℝ => C*(10/(m*d))*Real.exp (-d*t/2)) (Set.Ioi 0) volume := by
      have h := (integrableOn_exp_mul_Ioi (a := -d/2) (by linarith) 0).const_mul (C*(10/(m*d)))
      have he : (fun t : ℝ => C*(10/(m*d))*Real.exp (-d*t/2)) = fun t => C*(10/(m*d))*Real.exp ((-d/2)*t) := by
        ext t; congr 2; ring
      rw [he]; exact h
    have hI : (∫ t in Set.Ioi (0 : ℝ), C*(10/(m*d))*Real.exp (-d*t/2) ∂volume) = 20*C/(m*d^2) := by
      rw [show (fun t : ℝ => C*(10/(m*d))*Real.exp (-d*t/2)) =
        fun t => C*(10/(m*d))*Real.exp ((-d/2)*t) from funext (fun t => by congr 2; ring),
        integral_const_mul,integral_exp_mul_Ioi (by linarith : -d/2 < 0)]
      norm_num
      field_simp <;> ring
    calc
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |F t| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, C*(10/(m*d))*Real.exp (-d*t/2) ∂volume := by
        apply integral_mono_ae hf.abs (hi.mono_set Set.Ioo_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact (hl t ht).trans (hmajor t ht.1)
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), C*(10/(m*d))*Real.exp (-d*t/2) ∂volume :=
        setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => by positivity)) (Filter.Eventually.of_forall (fun _ hx => hx.1))
      _ = _ := hI
      _ ≤ _ := by
        have hpow : (m+d)^2 ≤ 4*d^2 := by nlinarith
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 20*C*m by positivity)
        nlinarith [mul_nonneg hlog (show 0 ≤ C*m*d^2 by positivity),mul_nonneg hC (show 0 ≤ m*d^2 by positivity)]
  · let r := min 1 (16/m)
    have hr : 0 < r := by dsimp [r]; positivity
    have hr1 : r ≤ 1 := min_le_left _ _; have hrm : r ≤ 16/m := min_le_right _ _
    have hi : IntervalIntegrable (fun t => |F t|) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).2 hf.abs
    have hleft : (∫ t in (0 : ℝ)..r, |F t|) ≤ 4352*C/m^3 := by
      have hi' : IntegrableOn (fun t => |F t|) (Set.Ioo (0 : ℝ) r) volume := hfAbs.mono_set (fun t ht => ⟨ht.1,ht.2.trans_le hr1⟩)
      rw [intervalIntegral.integral_of_le hr.le,integral_Ioc_eq_integral_Ioo]
      calc
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) r, 272*C/m^2 ∂volume := by
          apply integral_mono_ae hi' (integrable_const _); filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1,ht.2.trans_le hr1⟩
          have h1 : t ≤ 16/m := ht.2.le.trans hrm
          have h2 : t^2 ≤ (16/m)^2 := pow_le_pow_left₀ ht.1.le h1 2
          have h3 : t/m ≤ 16/m^2 := by
            rw [show 16/m^2=(16/m)/m by ring]
            exact div_le_div_of_nonneg_right h1 hm0.le
          have he : Real.exp (-d*t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) ht.1.le)
          calc
            _ ≤ C*(t^2+t/m)*Real.exp (-d*t) := hl t ht'
            _ ≤ C*((16/m)^2+16/m^2)*1 := by gcongr
            _ = _ := by ring
        _ = (272*C/m^2)*r := by simp [integral_const,Real.volume_Ioo,sub_zero,hr.le]; ring
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left hrm (by positivity : 0 ≤ 272*C/m^2)).trans ?_
          ring_nf; exact le_rfl
    have hright : (∫ t in r..(1 : ℝ), |F t|) ≤ C/m^3*Real.log m := by
      by_cases he : r=1
      · rw [he,intervalIntegral.integral_same]
        positivity
      have hr' : r=16/m := by
        dsimp [r]; rcases le_total 1 (16/m) with h | h
        · exact (he (min_eq_left h)).elim
        · exact min_eq_right h
      have hi' : IntervalIntegrable (fun t => |F t|) volume r 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr1).2 (hfAbs.mono_set (fun t ht => ⟨hr.trans ht.1,ht.2⟩))
      have hcont : ContinuousOn (fun t : ℝ => C/(m^3*t)) (Set.Icc r 1) :=
        continuous_const.continuousOn.div (by fun_prop) (fun t ht => mul_ne_zero (by positivity) (ne_of_gt (hr.trans_le ht.1)))
      have hineq : (∫ t in r..(1 : ℝ), |F t|) ≤ ∫ t in r..(1 : ℝ), C/(m^3*t) := by
        rw [intervalIntegral.integral_of_le hr1,intervalIntegral.integral_of_le hr1,
          integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
        apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr1).1 hi')
          (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.trans ht.1,ht.2⟩
        have hmt : 16 ≤ m*t := by
          have h := (div_le_iff₀ hm0).1 (show 16/m ≤ t by rw [← hr']; exact ht.1.le)
          nlinarith
        exact hh t ht' hmt
      refine hineq.trans ?_
      rw [show (fun t : ℝ => C/(m^3*t)) = fun t => (C/m^3)*(1/t) from funext (fun t => by ring),
        intervalIntegral.integral_const_mul,integral_one_div_of_pos hr (by norm_num)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (by positivity)
      rw [hr']; field_simp
      nlinarith
    have hsum : (∫ t in (0 : ℝ)..1, |F t|) ≤ 4352*C/m^3+C/m^3*Real.log m := by
      have hL : IntervalIntegrable (fun t => |F t|) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).2 (hfAbs.mono_set (fun t ht => ⟨ht.1,ht.2.trans_le hr1⟩))
      have hR : IntervalIntegrable (fun t => |F t|) volume r 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr1).2 (hfAbs.mono_set (fun t ht => ⟨hr.trans ht.1,ht.2⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hL hR]; exact add_le_add hleft hright
    calc
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |F t| ∂volume := abs_integral_le_integral_abs
      _ ≤ 4352*C/m^3+C/m^3*Real.log m := by
        rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hsum
      _ ≤ 4353*C*(1+Real.log m)/m^3 := by
        rw [show 4352*C/m^3+C/m^3*Real.log m=(C/m^3)*(4352+Real.log m) by ring,
          show 4353*C*(1+Real.log m)/m^3=(C/m^3)*(4353*(1+Real.log m)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        have hpow : (m+d)^2 ≤ 4*m^2 := by nlinarith
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4353*C*(1+Real.log m)*m by positivity)
        nlinarith [mul_nonneg (show 0 ≤ C*(1+Real.log m) by positivity) (show 0 ≤ m^3 by positivity)]
private theorem xuPositive_resolvent_shift_general (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (C K : ℝ) (hC : 0 < C) (hK : 1 ≤ K)
    (hdiag : ∀ t n, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x/(Real.cosh t-x) ∂volume) ≤ C/t)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, |a n-1/2| ≤ K/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ K/((n : ℝ)+1)^2)
    (had : ∀ n, |a (n+1)-a n| ≤ 2*K/((n : ℝ)+1)^3)
    (hbd : ∀ n, |b (n+1)-b n| ≤ 2*K/((n : ℝ)+1)^3)
    (i j : ℕ) (hij : i ≤ j) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    let R := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t-x) ∂volume
    |R (i+1) (j+1)-R i j| ≤ 200*K*C*(t+1/((i : ℝ)+1))/t*Real.exp (-t*((j : ℝ)-(i : ℝ))) ∧
    (16 ≤ ((i : ℝ)+1)*t → |R (i+1) (j+1)-R i j| ≤ 2000000*K^4*C/(((i : ℝ)+1)*t)^3) := by
  intro R
  obtain ⟨hsym,hRrec⟩ := xuResolvent_recurrence w hw S horth a b hrec (Real.cosh t) (Real.one_lt_cosh.mpr ht.ne')
  change ∀ i j, R i j = R j i at hsym
  have hR (i j : ℕ) : |R i j| ≤ 2*C/t*Real.exp (-t*|(i : ℝ)-(j : ℝ)|) := by
    rcases le_total i j with hij | hij
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),neg_sub]
      exact xuResolvent_offdiag w hw hw0 S hd hO t C ht hC.le (fun n => hdiag t n ht) i j hij
    · rw [hsym i j,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
      exact xuResolvent_offdiag w hw hw0 S hd hO t C ht hC.le (fun n => hdiag t n ht) j i hij
  have hz := (xuHyperbolic_bounds t ht.le ht1).2.1
  have hlocal := xuLocal_resolvent_shift_general R a b (Real.cosh t) t (2*C) K ht (by positivity) hK hz ha hb hR hsym hRrec i j hij
  refine ⟨by convert hlocal using 1 <;> ring,?_⟩
  intro htL
  let m := (i:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hK0 : 0 < K := by linarith
  by_cases hlarge : 16*K ≤ m*t
  · have hi : 2 ≤ i := by
      by_contra hh
      have hh' : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
      have h := mul_le_mul_of_nonneg_left ht1 hm.le
      dsimp [m] at hlarge h
      linarith
    have h := xuTail_resolvent_shift_general R a b t (2*C) K ht ht1 (by positivity) hK ha0 ha hb had hbd hR hsym hRrec i j hij hi hlarge
    apply h.trans
    change 1000000*K*(2*C)/(m*t)^3 ≤ 2000000*K^4*C/(m*t)^3
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hK4 : K ≤ K^4 := by
      conv_lhs => rw [← pow_one K]
      gcongr <;> norm_num
    nlinarith [mul_le_mul_of_nonneg_right hK4 hC.le]
  · have ht' : 1/m ≤ t := (div_le_iff₀ hm).2 (by dsimp [m] at *; nlinarith)
    have he : Real.exp (-t*((j:ℝ)-(i:ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sub_nonneg.mpr (by exact_mod_cast hij)))
    have hsmall : |R (i+1) (j+1)-R i j| ≤ 400*K*C := by
      refine hlocal.trans ?_
      change 100*K*(t+1/m)*(2*C/t*Real.exp (-t*((j:ℝ)-(i:ℝ)))) ≤ _
      calc
        _ ≤ 100*K*(2*t)*(2*C/t*1) := by gcongr <;> linarith
        _ = _ := by field_simp [ht.ne']; ring
    have hpow := pow_le_pow_left₀ (show 0 ≤ m*t by positivity) (le_of_not_ge hlarge) 3
    apply hsmall.trans
    change 400*K*C ≤ 2000000*K^4*C/(m*t)^3
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 400*K*C by positivity)
    nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 361600) (show 0 ≤ K^4*C by positivity)]
private theorem xuFinite_matrix_product_kernel {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x y D E : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hA : ∀ i j, |A i j| ≤ D/(x+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2)
    (hB : ∀ i j, |B i j| ≤ E/(y+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2)
    (i j : Fin n) :
    |(A*B) i j| ≤ (12*D*E*(1/x+1/y))/(x+y+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
  let d (l m : ℕ) := |(l : ℝ)-(m : ℝ)|
  let f (k : ℕ) := 1/((x+d i k)^2*(y+d j k)^2)
  obtain ⟨hf,hfb⟩ := xuNat_kernel_convolution x y hx hy i j; change Summable f at hf
  change (∑' k, f k) ≤ 12*(1/x+1/y)/(x+y+d j i)^2 at hfb; have hnon (k : ℕ) : 0 ≤ f k := by positivity
  calc
    _ ≤ ∑ k : Fin n, |A i k*B k j| := by
      rw [Matrix.mul_apply]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, (D*E)*f k := by
      apply Finset.sum_le_sum; intro k hk
      rw [abs_mul]
      calc
        _ ≤ (D/(x+d i k)^2)*(E/(y+d k j)^2) :=
          mul_le_mul (hA i k) (hB k j) (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [d,f]; rw [abs_sub_comm ((k : ℕ) : ℝ) ((j : ℕ) : ℝ)]
                    rw [div_mul_div_comm]; ring
    _ = D*E*(∑ k : Fin n, f k) := by rw [Finset.mul_sum]
    _ ≤ D*E*(∑' k : ℕ, f k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Fin.sum_univ_eq_sum_range]; exact hf.sum_le_tsum _ (fun k _ => hnon k)
    _ ≤ D*E*(12*(1/x+1/y)/(x+y+d j i)^2) := mul_le_mul_of_nonneg_left hfb (by positivity)
    _ = _ := by dsimp [d]; rw [abs_sub_comm ((j : ℕ) : ℝ) ((i : ℕ) : ℝ)]; ring

private theorem xuShifted_kernel_majorant (f D M d : ℝ) (hD : 0 < D) (hM : 0 < M) (hd : 0 ≤ d)
    (hf : |f| ≤ D/(1+d)^2) (hf' : |f| ≤ M) :
    |f| ≤ 4*D/(Real.sqrt (D/M)+1+d)^2 := by
  let s := Real.sqrt (D/M); have hs : 0 < s := Real.sqrt_pos.2 (div_pos hD hM)
  have hs2 : s^2 = D/M := Real.sq_sqrt (by positivity)
  have he : M = D/s^2 := by rw [hs2]; field_simp
  by_cases h : s ≤ 1+d
  · apply hf.trans
    have h₁ : s+1+d ≤ 2*(1+d) := by linarith
    calc
    _ = 4*D/(2*(1+d))^2 := by field_simp <;> ring
      _ ≤ _ := by gcongr
  · rw [he] at hf'
    apply hf'.trans; have h₁ : s+1+d ≤ 2*s := by linarith
    calc
      _ = 4*D/(2*s)^2 := by field_simp <;> ring
      _ ≤ _ := by gcongr

private theorem xuFinite_matrix_product_decay {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hA : ∀ i j, |A i j| ≤ D/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2)
    (hB : ∀ i j, |B i j| ≤ E/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2)
    (i j : Fin n) :
    |(A*B) i j| ≤ 24*D*E/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
  have h := xuFinite_matrix_product_kernel A B 1 1 D E (le_refl _) (le_refl _) hD hE hA hB i j
  rw [show 12*D*E*(1/(1 : ℝ)+1/1) = 24*D*E by ring] at h
  apply h.trans
  gcongr <;> norm_num

private theorem xuFinite_matrix_square_decay {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D M : ℝ) (hD : 0 < D) (hM : 0 < M)
    (hA : ∀ i j, |A i j| ≤ D/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2)
    (hA' : ∀ i j, |A i j| ≤ M) (i j : Fin n) :
    |(A*A) i j| ≤ 384*D*Real.sqrt (D*M)/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
  let s := Real.sqrt (D/M); let d := |((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hD hM); have hs1 : 1 ≤ s+1 := by linarith
  have hA'' (i j : Fin n) : |A i j| ≤ (4*D)/(s+1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 :=
    xuShifted_kernel_majorant _ D M _ hD hM (abs_nonneg _) (hA i j) (hA' i j)
  have h := xuFinite_matrix_product_kernel A A (s+1) (s+1) (4*D) (4*D)
    hs1 hs1 (by positivity) (by positivity) hA'' hA'' i j
  calc
    _ ≤ _ := h
    _ = (384*D^2/(s+1))/(s+1+(s+1)+d)^2 := by dsimp [d]; ring
    _ ≤ (384*D^2/s)/(1+d)^2 := by gcongr <;> linarith
    _ = _ := by
      have hs2 : s^2 = D/M := Real.sq_sqrt (by positivity)
      have he : D/s = Real.sqrt (D*M) := by
        symm
        apply (eq_div_iff hs.ne').2; dsimp [s]
        rw [← Real.sqrt_mul (mul_nonneg hD.le hM.le)]
        rw [show D*M*(D/M) = D^2 by field_simp <;> ring,Real.sqrt_sq hD.le]
      rw [show 384*D^2/s = 384*D*(D/s) by ring,he]

private theorem xuFinite_matrix_small_power (r D : ℝ) (hr : 0 < r) (hr1 : r < 1) (hD : 0 < D) :
    ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (E : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, |E i j| ≤ D/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2) →
      (∀ (k : ℕ) i j, |(E^k) i j| ≤ r^k) →
      ∀ i j, |(E^m) i j| ≤ (1/48)/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
  let a := 384^2*D/r+1; let p := fun k : ℕ => r^((2 : ℕ)^k)
  let b := fun k : ℕ => p k*Real.exp (a*(3/2 : ℝ)^k)/384^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hp (k : ℕ) : 0 < p k := by dsimp [p]; positivity
  have hb (k : ℕ) : 0 < b k := by dsimp [b]; positivity
  have hbase : D ≤ b 0 := by
    dsimp [b,p,a]; simp only [pow_zero,pow_one,mul_one]
    have h := Real.add_one_le_exp (384^2*D/r+1); apply (le_div_iff₀ (by norm_num : 0 < (384 : ℝ)^2)).2
    have h' := mul_le_mul_of_nonneg_left h hr.le
    have hd : r*(384^2*D/r+1+1) = 384^2*D+2*r := by field_simp; ring
    rw [hd] at h'; nlinarith
  have hstep (k : ℕ) : 384*b k*Real.sqrt (b k*p k) = b (k+1) := by
    let v := a*(3/2 : ℝ)^k; have hp' : p (k+1) = p k^2 := by simp [p,pow_succ,pow_mul]
    have hv : a*(3/2 : ℝ)^(k+1) = v+v/2 := by rw [pow_succ]; dsimp [v]; ring
    have hs : Real.sqrt (b k*p k) = p k*Real.exp (v/2)/384 := by
      have he : b k*p k = (p k*Real.exp (v/2)/384)^2 := by
        rw [div_pow,mul_pow,← Real.exp_nat_mul (v/2) 2]; norm_num
        rw [show (2 : ℝ)*(v/2)=v by ring]
        dsimp [b,v]; ring
      rw [he,Real.sqrt_sq (by positivity)]
    rw [hs]; dsimp only [b]
    rw [hp',hv,Real.exp_add]; ring
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have hlim : Filter.Tendsto (fun k : ℕ => a*(3/4 : ℝ)^k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ)) (by norm_num)).const_mul a
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hlog))
  have hk' : a*(3/4 : ℝ)^k < -Real.log r := hk k le_rfl
  have hsmall : b k ≤ 1/48 := by
    have hpk : p k = Real.exp ((2 : ℝ)^k*Real.log r) := by
      dsimp [p]
      calc
        _ = (Real.exp (Real.log r))^((2 : ℕ)^k) := by rw [Real.exp_log hr]
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
    have hv : a*(3/2 : ℝ)^k = (2 : ℝ)^k*(a*(3/4 : ℝ)^k) := by
      calc
        _ = a*((2 : ℝ)*(3/4))^k := by norm_num
        _ = _ := by rw [mul_pow]; ring
    rw [show b k = (p k*Real.exp (a*(3/2 : ℝ)^k))/384^2 by rfl,hpk,← Real.exp_add,hv]
    have hneg : (2 : ℝ)^k*Real.log r+(2 : ℝ)^k*(a*(3/4 : ℝ)^k) ≤ 0 := by
      rw [← mul_add]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    calc
      _ ≤ Real.exp 0/384^2 := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨2^k,by positivity,?_⟩
  intro n E hE hpow
  have hd (k : ℕ) (i j : Fin n) :
      |(E^((2 : ℕ)^k)) i j| ≤ b k/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
    induction k generalizing i j with
    | zero =>
      simpa only [pow_zero,pow_one] using (hE i j).trans (div_le_div_of_nonneg_right hbase (by positivity))
    | succ k ih =>
      rw [show (2 : ℕ)^(k+1) = 2^k*2 by rw [pow_succ],pow_mul,pow_two,← hstep]
      exact xuFinite_matrix_square_decay (E^((2 : ℕ)^k)) (b k) (p k) (hb k) (hp k) ih (hpow _) i j
  intro i j; exact (hd k i j).trans (div_le_div_of_nonneg_right hsmall (by positivity))

private theorem xuFinite_inverse_decay (r D : ℝ) (hr : 0 < r) (hr1 : r < 1) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (E B : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, |E i j| ≤ D/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2) →
      (∀ (k : ℕ) i j, |(E^k) i j| ≤ r^k) →
      (1-E)*B = 1 →
      ∀ i j, |B i j| ≤ C/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
  obtain ⟨m,hm,hsmall⟩ := xuFinite_matrix_small_power r D hr hr1 hD
  let a := max 1 (24*D); let S : ℝ := 1+∑ k ∈ Finset.range m, a^k
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨2*S,by positivity,?_⟩
  intro n E B hE hpow hB i j; let d (l k : Fin n) := 1+|((l : ℕ) : ℝ)-((k : ℕ) : ℝ)|
  have hd (l k : Fin n) : 0 < d l k := by dsimp [d]; positivity
  have hId (l k : Fin n) : |(1 : Matrix (Fin n) (Fin n) ℝ) l k| ≤ 1/(d l k)^2 := by
    by_cases h : l = k
    · subst k
      simp [d,Matrix.one_apply]
    · simp [Matrix.one_apply,h,sq_nonneg]
  have hpower (l : ℕ) (j k : Fin n) : |(E^l) j k| ≤ a^l/(d j k)^2 := by
    induction l generalizing j k with
    | zero => simpa using hId j k
    | succ l ih =>
      rw [pow_succ E,pow_succ a]
      apply (xuFinite_matrix_product_decay (E^l) E (a^l) D (by positivity) hD.le ih hE j k).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (24*D)) (show 0 ≤ a^l by positivity)
      calc
        _ = a^l*(24*D) := by ring
        _ ≤ _ := h
  have hB' : B = 1+E*B := by
    rw [sub_mul,one_mul,sub_eq_iff_eq_add] at hB; exact hB
  have hseries (k : ℕ) : B = (∑ l ∈ Finset.range k, E^l)+E^k*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = (∑ l ∈ Finset.range k, E^l)+E^k*(1+E*B) := by
          rw [← hB',← ih]
        _ = _ := by rw [mul_add,mul_one,← mul_assoc,← pow_succ,Finset.sum_range_succ,add_assoc]
  let X := sSup (Set.range (fun k : Fin n × Fin n => d k.1 k.2^2*|B k.1 k.2|))
  have hXne : (Set.range (fun k : Fin n × Fin n => d k.1 k.2^2*|B k.1 k.2|)).Nonempty :=
    ⟨d i j^2*|B i j|,⟨(i,j),rfl⟩⟩
  have hXbdd : BddAbove (Set.range (fun k : Fin n × Fin n => d k.1 k.2^2*|B k.1 k.2|)) :=
    (Set.finite_range _).bddAbove
  have hXb (l k : Fin n) : d l k^2*|B l k| ≤ X := le_csSup hXbdd ⟨(l,k),rfl⟩
  have hX0 : 0 ≤ X := (by positivity : 0 ≤ d i j^2*|B i j|).trans (hXb i j)
  have hBdec (l k : Fin n) : |B l k| ≤ X/(d l k)^2 :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hXb l k)
  have hSm (l k : Fin n) : |(∑ p ∈ Finset.range m, E^p) l k| ≤ S/(d l k)^2 := by
    rw [Matrix.sum_apply]
    calc
      _ ≤ ∑ p ∈ Finset.range m, |(E^p) l k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Finset.range m, a^p/(d l k)^2 := Finset.sum_le_sum (fun p _ => hpower p l k)
      _ = (∑ p ∈ Finset.range m, a^p)/(d l k)^2 := by rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [S]; linarith) (by positivity)
  have hEm (l k : Fin n) : |(E^m*B) l k| ≤ (X/2)/(d l k)^2 := by
    apply (xuFinite_matrix_product_decay (E^m) B (1/48) X (by norm_num) hX0
      (hsmall n E hE hpow) hBdec l k).trans
    change 24*(1/48)*X/(d l k)^2 ≤ (X/2)/(d l k)^2; ring_nf
    exact le_rfl
  have hXnew : X ≤ S+X/2 := by
    apply csSup_le hXne
    rintro z ⟨⟨l,k⟩,rfl⟩
    have hbnd : |B l k| ≤ (S+X/2)/(d l k)^2 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M l k) (hseries m); simp only [Matrix.add_apply] at h
      rw [h]
      calc
        _ ≤ |(∑ p ∈ Finset.range m, E^p) l k|+|(E^m*B) l k| := abs_add_le _ _
        _ ≤ S/(d l k)^2+(X/2)/(d l k)^2 := add_le_add (hSm l k) (hEm l k)
        _ = _ := by ring
    have h := (le_div_iff₀ (show 0 < (d l k)^2 by positivity)).1 hbnd
    simpa only [mul_comm] using h
  exact (hBdec i j).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem xuMatrix_entry_le_l2_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j (1 : ℝ)
  have h := A.l2_opNorm_mulVec e; have he : ‖e‖ = 1 := by simp [e,PiLp.norm_single]
  rw [he,mul_one] at h
  have h' := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec A e)) i).trans h
  simpa [e,Matrix.mulVec_single_one,Real.norm_eq_abs] using h'
open Polynomial in
open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem xuMatrix_psd_power_bound {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (hr : 0 ≤ r) (hE : E.PosSemidef) (hR : (r • (1 : Matrix (Fin n) (Fin n) ℝ)-E).PosSemidef)
    (k : ℕ) (i j : Fin n) : |(E^k) i j| ≤ r^k := by
  letI : Nonempty (Fin n) := ⟨i⟩
  let h := hE.isHermitian
  have hLam (l : Fin n) : h.eigenvalues l ≤ r := by
    let v := h.eigenvectorBasis l
    have hs : dotProduct (star (⇑v : Fin n → ℝ)) (⇑v : Fin n → ℝ) = 1 := by
      rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K]
      simp [v,h.eigenvectorBasis.orthonormal.1 l]
    have hv : dotProduct (star (⇑v : Fin n → ℝ)) (Matrix.mulVec E (⇑v : Fin n → ℝ)) = h.eigenvalues l := by
      simpa [v] using (h.eigenvalues_eq l).symm
    have hp := hR.dotProduct_mulVec_nonneg (⇑v : Fin n → ℝ)
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,hs,hv] at hp
    simpa using hp
  have hnorm : ‖E‖ ≤ r := by
    conv_lhs => rw [h.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hr).2; intro l
    simpa [Real.norm_eq_abs,abs_of_nonneg (hE.eigenvalues_nonneg l)] using hLam l
  exact (xuMatrix_entry_le_l2_norm (E^k) i j).trans ((norm_pow_le E k).trans
    (pow_le_pow_left₀ (norm_nonneg _) hnorm k))

private theorem xuGram_inverse_decay (L U D : ℝ) (hL : 0 < L) (hU : L < U) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G B : Matrix (Fin n) (Fin n) ℝ),
      (G-L • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef →
      (U • (1 : Matrix (Fin n) (Fin n) ℝ)-G).PosSemidef →
      (∀ i j, |G i j| ≤ D/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2) →
      G*B = 1 →
      ∀ i j, |B i j| ≤ C/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
  let r := 1-L/U; have hU0 : 0 < U := hL.trans hU
  have hr : 0 < r := by dsimp [r]; linarith [(div_lt_one hU0).2 hU]
  have hr1 : r < 1 := by dsimp [r]; linarith [div_pos hL hU0]
  have hD' : 0 < 1+D/U := by positivity
  obtain ⟨C,hC,hInv⟩ := xuFinite_inverse_decay r (1+D/U) hr hr1 hD'
  refine ⟨C/U,by positivity,?_⟩
  intro n G B hG hG' hdec hGB; let E : Matrix (Fin n) (Fin n) ℝ := 1-U⁻¹ • G
  have hEdec (i j : Fin n) : |E i j| ≤ (1+D/U)/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := by
    let d := 1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|
    have hId : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1/d^2 := by
      by_cases h : i=j
      · subst j; simp [d]
      · simp [Matrix.one_apply,h,sq_nonneg]
    calc
      _ ≤ |(1 : Matrix (Fin n) (Fin n) ℝ) i j|+|U⁻¹*G i j| := abs_sub _ _
      _ ≤ 1/d^2+U⁻¹*(D/d^2) := by
        rw [abs_mul,abs_of_pos (inv_pos.mpr hU0)]
        exact add_le_add hId (mul_le_mul_of_nonneg_left (hdec i j) (by positivity))
      _ = _ := by dsimp [d]; ring
  have he : E = U⁻¹ • (U • (1 : Matrix (Fin n) (Fin n) ℝ)-G) := by
    ext i j; simp only [E,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp
  have her : r • (1 : Matrix (Fin n) (Fin n) ℝ)-E = U⁻¹ • (G-L • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext i j; simp only [E,r,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp; ring
  have hE : E.PosSemidef := by rw [he]; exact hG'.smul (inv_nonneg.2 hU0.le)
  have hR : (r • (1 : Matrix (Fin n) (Fin n) ℝ)-E).PosSemidef := by
    rw [her]; exact hG.smul (inv_nonneg.2 hU0.le)
  have hEB : (1-E)*(U • B) = 1 := by
    rw [show 1-E = U⁻¹ • G by dsimp [E]; abel,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hU0.ne',one_smul,hGB]
  have hb := hInv n E (U • B) hEdec (xuMatrix_psd_power_bound E r hr.le hE hR) hEB; intro i j
  have h := hb i j; rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hU0] at h
  apply (le_div_iff₀ (by positivity : 0 < (1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2)).2
  apply (le_div_iff₀ hU0).2
  have h' := (le_div_iff₀ (by positivity : 0 < (1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2)).1 h
  convert h' using 1 <;> ring
private theorem xuFinite_nat_convolution (n i j : ℕ) :
    (∑ k : Fin n, 1/((1+|(i : ℝ)-((k : ℕ) : ℝ)|)^2*
      (1+|(j : ℝ)-((k : ℕ) : ℝ)|)^2)) ≤ 24/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
  obtain ⟨hs,hb⟩ := xuNat_kernel_convolution 1 1 (le_refl _) (le_refl _) i j
  let f (k : ℕ) := 1/((1+|(i : ℝ)-(k : ℝ)|)^2*(1+|(j : ℝ)-(k : ℝ)|)^2); change (∑ k : Fin n, f k) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑' k : ℕ, 1/((1+|(i : ℝ)-(k : ℝ)|)^2*(1+|(j : ℝ)-(k : ℝ)|)^2) :=
      hs.sum_le_tsum _ (fun k _ => by positivity)
    _ ≤ _ := hb
    _ ≤ _ := by
      rw [abs_sub_comm (j : ℝ) (i : ℝ)]; norm_num
      gcongr <;> norm_num


private theorem xuGram_quadratic (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (P : ℕ → Polynomial ℝ)
    (n : ℕ) (c : Fin n → ℝ) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume
    dotProduct c (Matrix.mulVec G c) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, (∑ i : Fin n, c i*(P i).eval x)^2*w x ∂volume := by
  intro G; simp only [dotProduct,Matrix.mulVec]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ∫ x in Set.Ioo (-1 : ℝ) 1, (c i*(P i).eval x)*(c j*(P j).eval x)*w x ∂volume := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      change c i*((∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume)*c j) = _
      rw [← integral_mul_const,← integral_const_mul]; apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ => by ring)
    _ = ∑ i : Fin n, ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ j : Fin n,
        (c i*(P i).eval x)*(c j*(P j).eval x)*w x ∂volume := by
      apply Finset.sum_congr rfl; intro i hi
      rw [integral_finsetSum _ (fun j _ => xuIntegrable_weighted (by fun_prop) hw)]
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin n, ∑ j : Fin n,
        (c i*(P i).eval x)*(c j*(P j).eval x)*w x ∂volume := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => xuIntegrable_weighted (by fun_prop) hw))]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm])

open Polynomial in
private theorem xuGram_psd_bounds (w₀ w₁ : ℝ → ℝ) (hw₀ : IntegrableOn w₀ (Set.Ioo (-1 : ℝ) 1) volume) (hw₁ : IntegrableOn w₁ (Set.Ioo (-1 : ℝ) 1) volume)
    (P : ℕ → Polynomial ℝ)
    (horth : ∀ i j : ℕ,
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₀ x ∂volume) = if i = j then 1 else 0)
    (L U : ℝ) (hL : 0 < L)
    (hcomp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, L*w₀ x ≤ w₁ x ∧ w₁ x ≤ U*w₀ x)
    (n : ℕ) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₁ x ∂volume
    (G-L • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    (U • (1 : Matrix (Fin n) (Fin n) ℝ)-G).PosSemidef ∧ G.PosDef := by
  intro G
  have hG : G.IsHermitian := by
    change Matrix.conjTranspose G = G; ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    change (∫ x in Set.Ioo (-1 : ℝ) 1, (P j).eval x*(P i).eval x*w₁ x ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₁ x ∂volume
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun _ => by ring)
  have hquad (c : Fin n → ℝ) : L*dotProduct c c ≤ dotProduct c (Matrix.mulVec G c) ∧
      dotProduct c (Matrix.mulVec G c) ≤ U*dotProduct c c := by
    let G₀ : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₀ x ∂volume
    have hG₀ : G₀ = 1 := by
      ext i j; change (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₀ x ∂volume) = _
      rw [horth,Matrix.one_apply]; simp only [Fin.val_inj]
    have h₀ := xuGram_quadratic w₀ hw₀ P n c; change dotProduct c (Matrix.mulVec G₀ c) = _ at h₀
    rw [hG₀,Matrix.one_mulVec] at h₀; have h₁ := xuGram_quadratic w₁ hw₁ P n c
    change dotProduct c (Matrix.mulVec G c) = _ at h₁; rw [h₀,h₁,← integral_const_mul,← integral_const_mul]
    have hi : IntegrableOn (fun x => (∑ i : Fin n, c i*(P i).eval x)^2*w₀ x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted (by fun_prop) hw₀
    have hj : IntegrableOn (fun x => (∑ i : Fin n, c i*(P i).eval x)^2*w₁ x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted (by fun_prop) hw₁
    constructor
    · apply integral_mono_ae (hi.const_mul L) hj
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h := (hcomp x hx).1
      calc
        _ = (∑ i : Fin n, c i*(P i).eval x)^2*(L*w₀ x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    · apply integral_mono_ae hj (hi.const_mul U)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h := (hcomp x hx).2
      calc
        _ ≤ (∑ i : Fin n, c i*(P i).eval x)^2*(U*w₀ x) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
  have hGl : (G-L • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact hG.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all L))
    · intro c
      rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      linarith [(hquad c).1]
  have hGu : (U • (1 : Matrix (Fin n) (Fin n) ℝ)-G).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all U)).sub hG
    · intro c
      rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      linarith [(hquad c).2]
  refine ⟨hGl,hGu,?_⟩
  have hLi : (L • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hL
  have he : G = L • (1 : Matrix (Fin n) (Fin n) ℝ)+(G-L • (1 : Matrix (Fin n) (Fin n) ℝ)) := by abel
  rw [he]; exact hLi.add_posSemidef hGl

open Polynomial in
private theorem xuBasis_change_decay (w₀ : ℝ → ℝ) (hw₀ : IntegrableOn w₀ (Set.Ioo (-1 : ℝ) 1) volume)
    (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, (P n).natDegree = n ∧ P n ≠ 0)
    (horth : ∀ i j : ℕ,
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₀ x ∂volume) = if i=j then 1 else 0)
    (L U D : ℝ) (hL : 0 < L) (hU : L < U) (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w₁ : ℝ → ℝ),
    IntegrableOn w₁ (Set.Ioo (-1 : ℝ) 1) volume →
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w₁ x) →
    ∀ (R : ℕ → Polynomial ℝ),
    (∀ n, (R n).natDegree = n) →
    (∀ n, (∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x^2*w₁ x ∂volume) = 1) →
    (∀ (n : ℕ) (S : Polynomial ℝ), S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x*S.eval x*w₁ x ∂volume = 0) →
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, L*w₀ x ≤ w₁ x ∧ w₁ x ≤ U*w₀ x) →
    (∀ i j : ℕ,
      |∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₁ x ∂volume| ≤
        D/(1+|(i : ℝ)-(j : ℝ)|)^2) →
    ∀ n, ∃ c : Fin (n+1) → ℝ,
      R n = ∑ k : Fin (n+1), C (c k)*P k ∧
      ∀ k, |c k| ≤ K/(1+|(n : ℝ)-((k : ℕ) : ℝ)|)^2 := by
  obtain ⟨A,hA,hInv⟩ := xuGram_inverse_decay L U D hL hU hD
  refine ⟨A*(1+D)/2,by positivity,?_⟩
  intro w₁ hw₁ hw₁0 R hR hRn hRo hcomp hdec n
  obtain ⟨c,hc⟩ := xuFinite_polynomial_expansion P hP n (R n) (by rw [hR])
  let G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₁ x ∂volume
  obtain ⟨hGl,hGu,hG⟩ := xuGram_psd_bounds w₀ w₁ hw₀ hw₁ P horth L U hL hcomp (n+1); change G.PosDef at hG
  have hGunit := (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit
  have hGinv := Matrix.mul_nonsing_inv G hGunit
  have hGinv' := Matrix.nonsing_inv_mul G hGunit
  have hGdec (i j : Fin (n+1)) : |G i j| ≤ D/(1+|((i : ℕ) : ℝ)-((j : ℕ) : ℝ)|)^2 := hdec i j
  have hbound := hInv (n+1) G G⁻¹ hGl hGu hGdec hGinv
  let τ := ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*(R n).eval x*w₁ x ∂volume
  have hτ : |τ| ≤ (1+D)/2 := by
    have hii := hdec n n; simp only [sub_self,abs_zero,add_zero,one_pow,div_one] at hii
    have hpp : (∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w₁ x ∂volume) ≤ D := by
      simp only [pow_two]; exact (le_abs_self _).trans hii
    calc
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, |(P n).eval x*(R n).eval x*w₁ x| ∂volume :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, ((P n).eval x^2+(R n).eval x^2)/2*w₁ x ∂volume := by
        apply integral_mono_ae ((xuIntegrable_weighted (f := fun x => (P n).eval x*(R n).eval x) (by fun_prop) hw₁).abs) (xuIntegrable_weighted (by fun_prop) hw₁)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; rw [abs_mul,abs_of_nonneg (hw₁0 x hx)]
        apply mul_le_mul_of_nonneg_right _ (hw₁0 x hx); rw [abs_mul]
        nlinarith [sq_nonneg (|(P n).eval x|-|(R n).eval x|),sq_abs ((P n).eval x),sq_abs ((R n).eval x)]
      _ ≤ _ := by
        rw [show (fun x => ((P n).eval x^2+(R n).eval x^2)/2*w₁ x) =
          fun x => ((P n).eval x^2*w₁ x+(R n).eval x^2*w₁ x)/2 from funext (fun x => by ring),
          integral_div,integral_add (xuIntegrable_weighted (f := fun x => (P n).eval x^2) (by fun_prop) hw₁) (xuIntegrable_weighted (f := fun x => (R n).eval x^2) (by fun_prop) hw₁),
          hRn n]
        linarith
  have hvec : Matrix.mulVec G c = Pi.single (Fin.last n) τ := by
    ext k
    have hs : (Matrix.mulVec G c) k = ∫ x in Set.Ioo (-1 : ℝ) 1,
        (P k).eval x*(R n).eval x*w₁ x ∂volume := by
      change ∑ j : Fin (n+1), (∫ x in Set.Ioo (-1 : ℝ) 1, (P k).eval x*(P j).eval x*w₁ x ∂volume)*c j = _
      rw [hc]; simp only [eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,Finset.sum_mul]
      rw [integral_finsetSum _ (fun j _ => xuIntegrable_weighted (by fun_prop) hw₁)]
      apply Finset.sum_congr rfl; intro j hj
      rw [← integral_mul_const]; apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    rw [hs]
    by_cases hk : k = Fin.last n
    · subst k
      simp [τ]
    · rw [Pi.single_eq_of_ne hk]
      have hlt : (k : ℕ) < n := by
        have hkn : (k : ℕ) ≠ n := by
          intro he; apply hk
          apply Fin.ext; exact he
        omega
      have hzero := hRo n (P k) (by rw [(hP k).1]; exact hlt)
      simpa only [mul_comm ((R n).eval _)] using hzero
  have hc' : c = Matrix.mulVec G⁻¹ (Pi.single (Fin.last n) τ) := by
    rw [← hvec,Matrix.mulVec_mulVec,hGinv',Matrix.one_mulVec]
  refine ⟨c,hc,?_⟩; intro k
  have h := congrArg (fun v : Fin (n+1) → ℝ => v k) hc'; rw [Matrix.mulVec_single] at h
  change c k = (G⁻¹) k (Fin.last n)*τ at h; rw [h,abs_mul]
  calc
    _ ≤ A/(1+|((k : ℕ) : ℝ)-(n : ℝ)|)^2*((1+D)/2) :=
      mul_le_mul (hbound k (Fin.last n)) hτ (abs_nonneg _) (by positivity)
    _ = _ := by rw [abs_sub_comm]; ring
open Polynomial in
private theorem xuTransformed_entry_decay (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (P R : ℕ → Polynomial ℝ) (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hdec : ∀ i j : ℕ, |∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume| ≤
        D/(1+|(i : ℝ)-(j : ℝ)|)^2)
    (i j : ℕ) (c : Fin (i+1) → ℝ) (e : Fin (j+1) → ℝ)
    (hc : R i = ∑ k : Fin (i+1), C (c k)*P k)
    (he : R j = ∑ l : Fin (j+1), C (e l)*P l)
    (hcD : ∀ k, |c k| ≤ A/(1+|(i : ℝ)-((k : ℕ) : ℝ)|)^2)
    (heD : ∀ l, |e l| ≤ A/(1+|(j : ℝ)-((l : ℕ) : ℝ)|)^2) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, (R i).eval x*(R j).eval x*w x ∂volume| ≤
      576*A^2*D/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
  let K := fun k l : ℕ => ∫ x in Set.Ioo (-1 : ℝ) 1, (P k).eval x*(P l).eval x*w x ∂volume
  have hKsym (k l : ℕ) : K k l = K l k := by
    dsimp [K]; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  have hsum : (∫ x in Set.Ioo (-1 : ℝ) 1, (R i).eval x*(R j).eval x*w x ∂volume) =
      ∑ k : Fin (i+1), ∑ l : Fin (j+1), c k*e l*K k l := by
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ k : Fin (i+1), ∑ l : Fin (j+1),
          (c k*(P k).eval x)*(e l*(P l).eval x)*w x ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          rw [hc,he]; simp only [eval_finsetSum,eval_mul,eval_C,Finset.sum_mul,Finset.mul_sum]
          rw [Finset.sum_comm])
      _ = ∑ k : Fin (i+1), ∑ l : Fin (j+1),
          ∫ x in Set.Ioo (-1 : ℝ) 1, (c k*(P k).eval x)*(e l*(P l).eval x)*w x ∂volume := by
        rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => xuIntegrable_weighted (by fun_prop) hw))]
        apply Finset.sum_congr rfl; intro k hk
        rw [integral_finsetSum _ (fun l _ => xuIntegrable_weighted (by fun_prop) hw)]
      _ = _ := by
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro l hl
        dsimp only [K]; rw [← integral_const_mul]
        apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  have hinner (k : Fin (i+1)) :
      (∑ l : Fin (j+1), |e l| * |K k l|) ≤ 24*A*D/(1+|(j : ℝ)-((k : ℕ) : ℝ)|)^2 := by
    calc
      _ ≤ ∑ l : Fin (j+1), (A*D)*(1/((1+|(j : ℝ)-((l : ℕ) : ℝ)|)^2*
        (1+|((k : ℕ) : ℝ)-((l : ℕ) : ℝ)|)^2)) := by
        apply Finset.sum_le_sum; intro l hl
        calc
          _ ≤ (A/(1+|(j : ℝ)-((l : ℕ) : ℝ)|)^2)*(D/(1+|((k : ℕ) : ℝ)-((l : ℕ) : ℝ)|)^2) :=
            mul_le_mul (heD l) (hdec k l) (abs_nonneg _) (by positivity)
          _ = _ := by rw [div_mul_div_comm]; ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        convert mul_le_mul_of_nonneg_left (xuFinite_nat_convolution (j+1) j k) (show 0 ≤ A*D by positivity)
          using 1 <;> ring
  rw [hsum]
  calc
    _ ≤ ∑ k : Fin (i+1), |∑ l : Fin (j+1), c k*e l*K k l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (i+1), |c k| *(∑ l : Fin (j+1), |e l| * |K k l|) := by
      apply Finset.sum_le_sum; intro k hk
      calc
        _ ≤ ∑ l : Fin (j+1), |c k*e l*K k l| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp_rw [abs_mul, mul_assoc,← Finset.mul_sum]
    _ ≤ ∑ k : Fin (i+1), (24*A^2*D)*(1/((1+|(i : ℝ)-((k : ℕ) : ℝ)|)^2*
        (1+|(j : ℝ)-((k : ℕ) : ℝ)|)^2)) := by
      apply Finset.sum_le_sum; intro k hk
      calc
        _ ≤ (A/(1+|(i : ℝ)-((k : ℕ) : ℝ)|)^2)*(24*A*D/(1+|(j : ℝ)-((k : ℕ) : ℝ)|)^2) :=
          mul_le_mul (hcD k) (hinner k) (Finset.sum_nonneg (fun l _ => by positivity)) (by positivity)
        _ = _ := by rw [div_mul_div_comm]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      convert mul_le_mul_of_nonneg_left (xuFinite_nat_convolution (i+1) i j) (show 0 ≤ 24*A^2*D by positivity)
        using 1 <;> ring
open Polynomial in
open Polynomial in
private theorem xuNormalized_product (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ i j, i ≠ j → (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume) = 0)
    (hN : ∀ n, 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (i j : ℕ) :
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let S := fun n => C (1/Real.sqrt (h n))*P n
    let M := fun (F : ℝ → ℝ) i j => ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(S i).eval x*(S j).eval x*w x ∂volume
    HasSum (fun k => M f i k*M g j k) (M (fun x => f x*g x) i j) := by
  intro h S M; let s := fun n => Real.sqrt (h n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.2 (hN n)
  have hs2 (n : ℕ) : s n^2 = h n := Real.sq_sqrt (hN n).le
  have hS (n : ℕ) (x : ℝ) : (S n).eval x = (P n).eval x/s n := by
    simp [S,s,div_eq_mul_inv,mul_comm]
  let c := fun (F : ℝ → ℝ) i j => ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(P i).eval x*(P j).eval x*w x ∂volume
  have hM (F : ℝ → ℝ) (i j : ℕ) : M F i j = c F i j/(s i*s j) := by
    dsimp [M,c]; rw [← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [hS]; ring)
  have hpar := xuWeighted_cross_parseval w (fun x => f x*(P i).eval x) (fun x => g x*(P j).eval x)
    hw (hf.mul (P i).continuous) (hg.mul (P j).continuous) hw0 P hP hO hN
  change HasSum (fun k => c f i k*c g j k/h k)
    (∫ x in Set.Ioo (-1 : ℝ) 1, (f x*(P i).eval x)*(g x*(P j).eval x)*w x ∂volume) at hpar
  have he : (∫ x in Set.Ioo (-1 : ℝ) 1, (f x*(P i).eval x)*(g x*(P j).eval x)*w x ∂volume) =
      c (fun x => f x*g x) i j := by
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  rw [he] at hpar; rw [hM]
  convert hpar.div_const (s i*s j) using 1
  ext k; rw [hM,hM,← hs2 k]
  field_simp [(hs i).ne',(hs j).ne',(hs k).ne']

private theorem xuMatrix_decay_product (A B : ℕ → ℕ → ℝ) (v : ℝ)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ∀ i j, |A i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2)
    (hB : ∀ i j, |B i j| ≤ D/(1+|(i : ℝ)-(j : ℝ)|)^2)
    (i j : ℕ) (h : HasSum (fun k => A i k*B j k) v) :
    |v| ≤ 24*C*D/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
  obtain ⟨hs,hb⟩ := xuNat_kernel_convolution 1 1 (le_refl _) (le_refl _) i j
  let a := fun k => A i k*B j k
  let b := fun k : ℕ => C*D * (1/((1+|(i : ℝ)-(k : ℝ)|)^2*(1+|(j : ℝ)-(k : ℝ)|)^2))
  have hsb : Summable b := hs.mul_left _
  have hab (k : ℕ) : |a k| ≤ b k := by
    dsimp [a,b]; rw [abs_mul]
    calc
      _ ≤ (C/(1+|(i : ℝ)-(k : ℝ)|)^2)*(D/(1+|(j : ℝ)-(k : ℝ)|)^2) :=
        mul_le_mul (hA i k) (hB j k) (abs_nonneg _) (by positivity)
      _ = _ := by rw [div_mul_div_comm]; ring
  have hsa : Summable (fun k => |a k|) :=
    Summable.of_norm_bounded hsb (fun k => by simpa only [Real.norm_eq_abs,abs_abs] using hab k)
  rw [← h.tsum_eq]
  calc
    _ ≤ ∑' k, |a k| := by
      simpa [a,Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := a) hsa
    _ ≤ ∑' k, b k := hsa.tsum_le_tsum hab hsb
    _ ≤ _ := by
      dsimp [b]; rw [tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*D)).trans ?_
      norm_num; rw [abs_sub_comm (j : ℝ) (i : ℝ)]
      calc
        _ ≤ (C*D)*(24/(1+|(i : ℝ)-(j : ℝ)|)^2) := by gcongr <;> linarith
        _ = _ := by ring
open Polynomial in
private theorem xuFrozen_exp_decay (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ i j, i ≠ j → (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume) = 0)
    (hN : ∀ n, 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume)
    (V : ℝ → ℝ) (hV : Continuous V) (q₀ : ℝ) (hq₀ : 0 ≤ q₀) :
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let S := fun n => C (1/Real.sqrt (h n))*P n
    let M := fun (F : ℝ → ℝ) i j => ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(S i).eval x*(S j).eval x*w x ∂volume
    (∃ C : ℝ, 0 < C ∧ ∀ i j, |M V i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2) →
    ∃ D : ℝ, 0 < D ∧
      (∀ q i j, |q| ≤ q₀ → |M (fun x => Real.exp (q*V x)) i j| ≤ D/(1+|(i : ℝ)-(j : ℝ)|)^2) ∧
      (∀ q i j, |q| ≤ q₀ → |M (fun x => V x*Real.exp (q*V x)) i j| ≤ D/(1+|(i : ℝ)-(j : ℝ)|)^2) := by
  intro h S M hdec; obtain ⟨C,hC,hdec⟩ := hdec
  let K := 24*C+1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hs (n : ℕ) : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hN n)
  have hS (n : ℕ) (x : ℝ) : (S n).eval x = (P n).eval x/Real.sqrt (h n) := by
    simp only [S,eval_mul,eval_C,one_div,div_eq_mul_inv]; ring
  have hN' (i : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x ∂volume) = 1 := by
    have hs2 : Real.sqrt (h i)^2 = h i := Real.sq_sqrt (hN i).le; simp_rw [hS,div_pow,hs2]
    rw [show (fun x => (P i).eval x^2/h i*w x) = fun x => (P i).eval x^2*w x/h i from funext (fun x => by ring),
      integral_div]
    exact div_self (hN i).ne'
  have hO' (i j : ℕ) (hij : i ≠ j) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) = 0 := by
    simp_rw [hS]
    rw [show (fun x => (P i).eval x/Real.sqrt (h i)*((P j).eval x/Real.sqrt (h j))*w x) =
      fun x => (P i).eval x*(P j).eval x*w x/(Real.sqrt (h i)*Real.sqrt (h j)) from funext (fun x => by ring),
      integral_div,hO i j hij,zero_div]
  have hp (n i j : ℕ) : |M (fun x => V x^n) i j| ≤ K^n/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
    induction n generalizing i j with
    | zero =>
      dsimp [M]; simp only [pow_zero,one_mul]
      by_cases he : i = j
      · subst j
        rw [show (fun x => (S i).eval x*(S i).eval x*w x) = fun x => (S i).eval x^2*w x from funext (fun x => by ring),hN']
        norm_num
      · rw [hO' i j he,abs_zero]
        positivity
    | succ n ih =>
      have h := xuNormalized_product w hw hw0 P hP hO hN (fun x => V x^n) V (hV.pow n) hV i j
      change HasSum (fun k => M (fun x => V x^n) i k*M V j k) (M (fun x => V x^n*V x) i j) at h
      have he : M (fun x => V x^n*V x) i j = M (fun x => V x^(n+1)) i j := rfl; rw [he] at h
      refine (xuMatrix_decay_product _ _ _ (K^n) C (by positivity) hC.le ih hdec i j h).trans ?_
      rw [show K^(n+1) = K^n*K from pow_succ K n]; apply div_le_div_of_nonneg_right _ (by positivity)
      have hK' : 24*C ≤ K := by dsimp [K]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hK' (show 0 ≤ K^n by positivity)]
  have hVc : ContinuousOn V (Set.Icc (-1 : ℝ) 1) := hV.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hVc.norm
  have hB' (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : |V x| ≤ B := by
    rw [← Real.norm_eq_abs]; exact hB (Set.mem_image_of_mem _ (Set.Ioo_subset_Icc_self hx))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0 (by norm_num))
  let E := (1+K)*Real.exp (q₀*K)
  refine ⟨E,by dsimp [E]; positivity,?_⟩
  have hseries (q : ℝ) (i j r : ℕ) (hq : |q| ≤ q₀) (hr : r ≤ 1) :
      |M (fun x => V x^r*Real.exp (q*V x)) i j| ≤ E/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
    let g := fun x => (S i).eval x*(S j).eval x*w x
    have hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuIntegrable_weighted (by fun_prop) hw
    let a := fun n : ℕ => q^n/(n.factorial : ℝ)
    let b := fun n : ℕ => (q₀*B)^n/(n.factorial : ℝ)
    have hb : Summable b := by
      exact (NormedSpace.expSeries_div_hasSum_exp (q₀*B)).summable
    have hsm : HasSum (fun n => a n*M (fun x => V x^(n+r)) i j)
        (M (fun x => V x^r*Real.exp (q*V x)) i j) := by
      have h := MeasureTheory.hasSum_integral_of_dominated_convergence
        (F := fun n x => a n*(V x^(n+r)*g x))
        (f := fun x => V x^r*Real.exp (q*V x)*g x)
        (fun n x => b n*(B^r*|g x|))
        (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        (fun n => ((xuIntegrable_weighted (f := fun x => V x^(n+r)) (hV.pow _) hg).const_mul (a n)).aestronglyMeasurable)
        (fun n => by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow]
          have ha : |a n| ≤ q₀^n/(n.factorial : ℝ) := by
            dsimp [a]; rw [abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
            gcongr
          calc
            _ ≤ (q₀^n/(n.factorial : ℝ))*(B^(n+r)*|g x|) := by gcongr; exact hB' x hx
            _ = _ := by dsimp [b]; rw [mul_pow,pow_add]; ring)
        (Filter.Eventually.of_forall (fun x => hb.mul_right _))
        (by
          have heq : (fun x => ∑' n, b n*(B^r*|g x|)) = (fun x => (∑' n, b n)*(B^r*|g x|)) :=
            funext (fun x => tsum_mul_right)
          rw [heq]
          exact hg.abs.const_mul (B^r) |>.const_mul _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have h := (NormedSpace.expSeries_div_hasSum_exp (q*V x)).mul_right (V x^r*g x)
          rw [← Real.exp_eq_exp_ℝ] at h
          convert h using 1
          · ext n
            dsimp [a]; rw [mul_pow,pow_add]
            ring
          · ring)
      have he (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, a n*(V x^(n+r)*g x) ∂volume) =
          a n*M (fun x => V x^(n+r)) i j := by
        rw [integral_const_mul]; congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by dsimp [g,M]; ring)
      rw [show (fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, a n*(V x^(n+r)*g x) ∂volume) =
        fun n => a n*M (fun x => V x^(n+r)) i j from funext he] at h
      convert h using 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by dsimp [M,g]; ring)
    let d := (1+|(i : ℝ)-(j : ℝ)|)^2
    let c := fun n : ℕ => (q₀*K)^n/(n.factorial : ℝ)*(K^r/d)
    have hc : HasSum c (Real.exp (q₀*K)*(K^r/d)) := by
      simpa only [c,← Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (q₀*K)).mul_right (K^r/d)
    have hbound (n : ℕ) : |a n*M (fun x => V x^(n+r)) i j| ≤ c n := by
      rw [abs_mul]
      have ha : |a n| ≤ q₀^n/(n.factorial : ℝ) := by
        dsimp [a]; rw [abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
        gcongr
      calc
        _ ≤ (q₀^n/(n.factorial : ℝ))*(K^(n+r)/d) := mul_le_mul ha (hp _ _ _) (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [c]; rw [pow_add,mul_pow]; ring
    have hsa : Summable (fun n => |a n*M (fun x => V x^(n+r)) i j|) :=
      Summable.of_norm_bounded hc.summable (fun n => by simpa only [Real.norm_eq_abs,abs_abs] using hbound n)
    rw [← hsm.tsum_eq]
    calc
      _ ≤ ∑' n, |a n*M (fun x => V x^(n+r)) i j| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n => a n*M (fun x => V x^(n+r)) i j) hsa
      _ ≤ _ := hsa.tsum_le_tsum hbound hc.summable
      _ = _ := hc.tsum_eq
      _ ≤ _ := by
        have hKr : K^r ≤ 1+K := by
          have hr' : r=0 ∨ r=1 := by omega
          rcases hr' with rfl | rfl <;> norm_num <;> linarith
        dsimp [E]; change Real.exp (q₀*K)*(K^r/d) ≤ (1+K)*Real.exp (q₀*K)/d
        rw [← mul_div_assoc, mul_comm (Real.exp _) (K^r)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKr (Real.exp_pos _).le) (by positivity)
  refine ⟨?_,?_⟩
  · intro q i j hq
    simpa only [pow_zero,one_mul] using hseries q i j 0 hq (by omega)
  · intro q i j hq
    simpa only [pow_one] using hseries q i j 1 hq (by omega)


open Polynomial in
open Polynomial in
private theorem xuPerturbed_decay_of_frozen_profiles {U₀ : ℝ → ℝ} [Fact (XuAnalytic U₀)] (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (hgc : ContinuousOn g (Set.Ioo (-1 : ℝ) 1))
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < g x)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(g x*evenAngularWeight U₀ q x) ∂volume = 0)
    (q₀ : ℝ) (hq₀ : 0 < q₀) :
    let w := fun q x => g x*evenAngularWeight U₀ q x; let V := fun x => Real.log (evenAngularWeight U₀ 1 x)
    let h := fun q n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*w q x ∂volume
    let S := fun q n => C (1/Real.sqrt (h q n))*P q n
    (∃ D : ℝ, 0 < D ∧
      (∀ q i j, |q| ≤ q₀ →
        |∫ x in Set.Ioo (-1 : ℝ) 1, (S 0 i).eval x*(S 0 j).eval x*w q x ∂volume| ≤
          D/(1+|(i : ℝ)-(j : ℝ)|)^2) ∧
      (∀ q i j, |q| ≤ q₀ →
        |∫ x in Set.Ioo (-1 : ℝ) 1, (S 0 i).eval x*(S 0 j).eval x*(V x*w q x) ∂volume| ≤
          D/(1+|(i : ℝ)-(j : ℝ)|)^2)) →
    ∃ K : ℝ, 0 < K ∧ ∀ q i j, |q| ≤ q₀ →
      |(∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P q i).eval x*(P q j).eval x*w q x ∂volume)/
        Real.sqrt (h q i*h q j)| ≤ K/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
  intro w V h S hFrozen; obtain ⟨D,hD,hGdec,hKdec⟩ := hFrozen
  have hw (q : ℝ) : IntegrableOn (w q) (Set.Ioo (-1 : ℝ) 1) volume := xuPerturbed_weight_integrable hg q
  have hwc (q : ℝ) : ContinuousOn (w q) (Set.Ioo (-1 : ℝ) 1) :=
    hgc.mul (xuWeight_continuous (U₀ := U₀) q).continuousOn
  have hV : Continuous V :=
    ((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne')
  have hwp (q : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < w q x := mul_pos (hp x hx) ((xuWeight_pos (U₀ := U₀)) q x)
  have hh (q : ℝ) (n : ℕ) : 0 < h q n :=
    xuMonic_norm_pos (hw q) (hwc q) (hwp q) (P q n) (hP q n).monic.ne_zero
  have hs (q : ℝ) (n : ℕ) : 0 < Real.sqrt (h q n) := Real.sqrt_pos.2 (hh q n)
  have hS (q : ℝ) (n : ℕ) : (S q n).natDegree = n ∧ S q n ≠ 0 := by
    dsimp [S]; refine ⟨?_,mul_ne_zero (C_ne_zero.mpr (one_div_ne_zero (hs q n).ne')) (hP q n).monic.ne_zero⟩
    rw [natDegree_C_mul (one_div_ne_zero (hs q n).ne'),(hP q n).natDegree_eq]
  have heS (q : ℝ) (n : ℕ) (x : ℝ) : (S q n).eval x = (P q n).eval x/Real.sqrt (h q n) := by
    simp only [S,eval_mul,eval_C,one_div,div_eq_mul_inv]; ring
  have hSn (q : ℝ) (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S q n).eval x^2*w q x ∂volume) = 1 := by
    simp_rw [heS,div_pow,Real.sq_sqrt (hh q n).le]
    rw [show (fun x => (P q n).eval x^2/h q n*w q x) = fun x => (P q n).eval x^2*w q x/h q n from funext (fun x => by ring),
      integral_div]
    exact div_self (hh q n).ne'
  have hSo (q : ℝ) (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S q n).eval x*R.eval x*w q x ∂volume) = 0 := by
    simp_rw [heS]
    rw [show (fun x => (P q n).eval x/Real.sqrt (h q n)*R.eval x*w q x) =
      fun x => (P q n).eval x*R.eval x*(g x*evenAngularWeight U₀ q x)/Real.sqrt (h q n) from funext (fun x => by dsimp [w]; ring),
      integral_div,hO q n R hR,zero_div]
  have horth (i j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S 0 i).eval x*(S 0 j).eval x*w 0 x ∂volume) =
      if i=j then 1 else 0 := by
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [if_neg (ne_of_lt hij)]
      have h := hSo 0 j (S 0 i) (by rw [(hS 0 i).1]; exact hij)
      simpa only [mul_comm ((S 0 j).eval _)] using h
    · subst j
      rw [if_pos rfl]; simpa only [pow_two] using hSn 0 i
    · rw [if_neg (ne_of_gt hij)]
      exact hSo 0 i (S 0 j) (by rw [(hS 0 j).1]; exact hij)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).bddAbove_image hV.abs.continuousOn
  let L := Real.exp (-q₀*(|M|+1)); let U := Real.exp (q₀*(|M|+1))
  have hL : 0 < L := Real.exp_pos _
  have hU : L < U := Real.exp_lt_exp.2 (by
    change -q₀*(|M|+1) < q₀*(|M|+1)
    linarith [mul_pos hq₀ (show 0 < |M|+1 by positivity)])
  have hwcomp (q : ℝ) (hq : |q| ≤ q₀) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
      L*w 0 x ≤ w q x ∧ w q x ≤ U*w 0 x := by
    have hVM : |V x| ≤ |M|+1 := by
      have hm := hM ⟨x,Set.Ioo_subset_Icc_self hx,rfl⟩; linarith [le_abs_self M]
    have hqV : |q*V x| ≤ q₀*(|M|+1) := by rw [abs_mul]; exact mul_le_mul hq hVM (abs_nonneg _) hq₀.le
    have hqV' := abs_le.mp hqV
    have he : evenAngularWeight U₀ q x = Real.exp (q*V x) := by
      dsimp [V]
      simp [evenAngularWeight,Real.log_exp]
    dsimp [w,L,U]; rw [show evenAngularWeight U₀ 0 x = 1 by simp [evenAngularWeight],mul_one,he]
    constructor
    · rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hqV'.1])) (hp x hx).le
    · rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hqV'.2) (hp x hx).le
  obtain ⟨A,hA,hcoef⟩ := xuBasis_change_decay (w 0) (hw 0) (S 0) (hS 0) horth L U D hL hU hD
  refine ⟨576*A^2*D,by positivity,?_⟩
  intro q i j hq
  obtain ⟨c,hc,hcD⟩ := hcoef (w q) (hw q) (fun x hx => (hwp q x hx).le) (S q)
    (fun n => (hS q n).1) (hSn q) (hSo q) (hwcomp q hq) (fun i j => hGdec q i j hq) i
  obtain ⟨e,he,heD⟩ := hcoef (w q) (hw q) (fun x hx => (hwp q x hx).le) (S q)
    (fun n => (hS q n).1) (hSn q) (hSo q) (hwcomp q hq) (fun i j => hGdec q i j hq) j
  have htrans := xuTransformed_entry_decay (fun x => V x*w q x) (xuIntegrable_weighted hV (hw q)) (S 0) (S q) A D hA.le hD.le
    (fun i j => hKdec q i j hq) i j c e hc he hcD heD
  have heq : (∫ x in Set.Ioo (-1 : ℝ) 1, (S q i).eval x*(S q j).eval x*(V x*w q x) ∂volume) =
      (∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P q i).eval x*(P q j).eval x*w q x ∂volume)/
        Real.sqrt (h q i*h q j) := by
    simp_rw [heS]; rw [Real.sqrt_mul (hh q i).le,← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      dsimp only
      rw [div_mul_div_comm]
      ring)
  rwa [heq] at htrans


private theorem xuResolvent_plus_integrable {f w : ℝ → ℝ} (hf : Continuous f)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (z : ℝ) (hz : 1 < z) :
    IntegrableOn (fun x => f x*w x/(z+x)) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hc : ContinuousOn (fun x : ℝ => z+x) (Set.Icc (-1) 1) := by fun_prop
  have hw' : IntegrableOn w (Set.Icc (-1 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hw
  have h := xuIntegrable_mul_on measurableSet_Icc isCompact_Icc
    (hf.continuousOn.div hc (fun x hx => by linarith [hx.1])) hw'
  have h' := h.mono_set Set.Ioo_subset_Icc_self
  convert h' using 1
  ext x
  change f x*w x/(z+x) = f x/(z+x)*w x
  ring

private theorem xuSqrt_kernel_bound (a t : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (ht : 0 ≤ t) :
    0 ≤ a*Real.cosh t/(a+Real.sinh t^2) ∧
    a*Real.cosh t/(a+Real.sinh t^2) ≤ 2*Real.exp (-t) := by
  have hc := Real.cosh_pos t; have hden : 0 < a+Real.sinh t^2 := by positivity
  have hcs := Real.cosh_sq_sub_sinh_sq t; refine ⟨by positivity,?_⟩
  calc
    _ ≤ 1/Real.cosh t := by
      apply (div_le_div_iff₀ hden hc).2; nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg (Real.sinh t))]
    _ ≤ _ := by
      apply (div_le_iff₀ hc).2; rw [Real.cosh_eq]
      have h := Real.exp_add (-t) t; rw [neg_add_cancel,Real.exp_zero] at h
      nlinarith [Real.exp_pos (-t), sq_nonneg (Real.exp (-t))]

private theorem xuTruncated_sqrt_integral (a : ℝ) (ha : 0 < a) :
    (∫ t in Set.Ioo (0 : ℝ) 1, a*Real.cosh t/(a+Real.sinh t^2) ∂volume) =
      Real.sqrt a*(Real.pi/2-Real.arctan (Real.sqrt a/Real.sinh 1)) := by
  let s := Real.sqrt a; have hs : 0 < s := Real.sqrt_pos.2 ha
  have hs2 : s^2 = a := Real.sq_sqrt ha.le
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => s*Real.arctan (Real.sinh u/s))
      (a*Real.cosh t/(a+Real.sinh t^2)) t := by
    have h := ((Real.hasDerivAt_arctan (Real.sinh t/s)).comp t
      ((Real.hasDerivAt_sinh t).div_const s)).const_mul s
    convert h using 1
    · rfl
    · rw [← hs2]
      field_simp [hs.ne', (show s^2+Real.sinh t^2 ≠ 0 by positivity)]
  have hc : Continuous (fun t => a*Real.cosh t/(a+Real.sinh t^2)) :=
    (continuous_const.mul Real.continuous_cosh).div
      (continuous_const.add (Real.continuous_sinh.pow 2)) (fun t => by positivity)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp only [Real.sinh_zero,zero_div,Real.arctan_zero,mul_zero,sub_zero]
  have ht : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 (by norm_num)
  have h := Real.arctan_inv_of_pos (show 0 < Real.sinh 1/s by positivity)
  have he : (Real.sinh 1/s)⁻¹ = s/Real.sinh 1 := by field_simp
  rw [he] at h; change s*Real.arctan (Real.sinh 1/s) = s*(Real.pi/2-Real.arctan (s/Real.sinh 1))
  linarith [congrArg (fun x : ℝ => s*x) h]

private theorem xuTruncated_sqrt_matrix (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume) (hgm : Measurable g)
    (hg0 : (∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume) = 0) :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
      g x*(Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))) ∂volume) =
    ∫ t in Set.Ioo (0 : ℝ) 1, -(Real.sinh t^2/2)*
      ((∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t-x) ∂volume)+
       (∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t+x) ∂volume)) ∂volume := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  let ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let f : ℝ → ℝ → ℝ := fun x t => g x*((1-x^2)*Real.cosh t/(1-x^2+Real.sinh t^2))
  have hgi : Integrable g μ := hg
  have hei : Integrable (fun t : ℝ => 2*Real.exp (-t)) ν :=
    ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl)
  have hfi : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (hgi.norm.mul_prod hei).mono'
    · exact (show Measurable (Function.uncurry f) by dsimp [Function.uncurry,f]; fun_prop).aestronglyMeasurable
    · rw [Measure.ae_prod_iff_ae_ae (by dsimp [Function.uncurry,f]; measurability)]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have ha : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)]
      have ha1 : 1-x^2 ≤ 1 := by nlinarith
      have h := xuSqrt_kernel_bound (1-x^2) t ha ha1 ht.1.le
      change ‖g x*((1-x^2)*Real.cosh t/(1-x^2+Real.sinh t^2))‖ ≤ ‖g x‖*(2*Real.exp (-t))
      rw [norm_mul,Real.norm_eq_abs ((1-x^2)*Real.cosh t/(1-x^2+Real.sinh t^2)),abs_of_nonneg h.1]
      exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)
  have hrep : (∫ t, ∫ x, f x t ∂μ ∂ν) =
      ∫ x, g x*(Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))) ∂μ := by
    rw [← integral_integral_swap hfi]; apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have ha : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)]
    dsimp [f,ν]; rw [integral_const_mul,xuTruncated_sqrt_integral _ ha]
  rw [← hrep]; apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  let z := Real.cosh t; let s := Real.sinh t
  have hz : 1 < z := Real.one_lt_cosh.mpr ht.1.ne'
  have hcs : z^2-s^2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hplus : Integrable (fun x => g x/(z+x)) μ := by
    change IntegrableOn (fun x => g x/(z+x)) (Set.Ioo (-1 : ℝ) 1) volume
    simpa only [one_mul] using xuResolvent_plus_integrable (f := fun _ => 1) continuous_const hg z hz
  have hminus : Integrable (fun x => g x/(z-x)) μ := by
    change IntegrableOn (fun x => g x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume
    simpa only [one_mul] using xuResolvent_weighted_integrable (f := fun _ => 1) continuous_const hg z hz
  change (∫ x, f x t ∂μ) = -(s^2/2)*((∫ x, g x/(z-x) ∂μ)+(∫ x, g x/(z+x) ∂μ))
  rw [← integral_add hminus hplus,← integral_const_mul]
  have hgzero : (∫ x, z*g x ∂μ) = 0 := by rw [integral_const_mul,hg0,mul_zero]
  have hsumint : Integrable (fun x => -(s^2/2)*(g x/(z-x)+g x/(z+x))) μ := (hminus.add hplus).const_mul _
  rw [← zero_add (∫ x, -(s^2/2)*(g x/(z-x)+g x/(z+x)) ∂μ),← hgzero,← integral_add (hgi.const_mul z) hsumint]
  apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  have h1 : 0 < z-x := by linarith [hx.2]
  have h2 : 0 < z+x := by linarith [hx.1]
  have h3 : 1-x^2+s^2 = (z-x)*(z+x) := by nlinarith
  change g x*((1-x^2)*z/(1-x^2+s^2)) = z*g x+ -(s^2/2)*(g x/(z-x)+g x/(z+x)); rw [h3]
  field_simp [h1.ne',h2.ne']; ring_nf
  nlinarith only [congrArg (fun v : ℝ => g x*z*v) hcs]


open Polynomial in
private theorem xuReflected_normalized_general (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (C : ℝ) (hdiag : ∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x/(Real.cosh t+x) ∂volume) ≤ C/t)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x) :
    let w' := fun x : ℝ => w (-x); let T := fun n => Polynomial.C ((-1 : ℝ)^n)*(S n).comp (-X)
    IntegrableOn w' (Set.Ioo (-1 : ℝ) 1) volume ∧ (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w' x) ∧
    (∀ n, (T n).natDegree = n) ∧
    (∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (T n).eval x*R.eval x*w' x ∂volume = 0) ∧
    (∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x*(T j).eval x*w' x ∂volume) =
      if i=j then 1 else 0) ∧
    (∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x^2*w' x/(Real.cosh t-x) ∂volume) ≤ C/t) ∧
    (∀ n x, x*(T (n+1)).eval x =
      a n*(T n).eval x+(-b n)*(T (n+1)).eval x+a (n+1)*(T (n+2)).eval x) ∧
    (∀ t i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x*(T j).eval x*w' x/(Real.cosh t-x) ∂volume) =
      (-1 : ℝ)^(i+j)*(∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t+x) ∂volume)) := by
  intro w' T
  have hw' : IntegrableOn w' (Set.Ioo (-1 : ℝ) 1) volume := by
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr hw
    have h' := (h.comp_sub_left 0).symm
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    simpa [w'] using h'
  have hmem (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : -x ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hw0' (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 ≤ w' x := hw0 _ (hmem x hx)
  have hT (n : ℕ) (x : ℝ) : (T n).eval x = (-1 : ℝ)^n*(S n).eval (-x) := by simp [T]
  have hs (n : ℕ) : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num
  refine ⟨hw',hw0',?_,?_,?_,?_,?_,?_⟩
  · intro n
    dsimp [T]; rw [natDegree_C_mul (show (-1 : ℝ)^n ≠ 0 by positivity),natDegree_comp,hd]
    simp
  · intro n R hR
    simp_rw [hT,w']
    rw [show (fun x => (-1 : ℝ)^n*(S n).eval (-x)*R.eval x*w (-x)) =
      fun x => (-1 : ℝ)^n*((S n).eval (-x)*R.eval x*w (-x)) from funext (fun x => by ring),
      integral_const_mul]
    have he := xuIntegral_reflect (fun x => (S n).eval x*(R.comp (-X)).eval x*w x)
    simp only [eval_comp,eval_neg,eval_X,neg_neg] at he
    rw [he,show (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval (-x)*w x ∂volume) = 0 by
      simpa only [eval_comp,eval_neg,eval_X] using hO n (R.comp (-X)) (by simpa [natDegree_comp] using hR),mul_zero]
  · intro i j
    simp_rw [hT,w']
    rw [show (fun x => (-1 : ℝ)^i*(S i).eval (-x)*((-1 : ℝ)^j*(S j).eval (-x))*w (-x)) =
      fun x => ((-1 : ℝ)^i*(-1 : ℝ)^j)*((S i).eval (-x)*(S j).eval (-x)*w (-x)) from funext (fun x => by ring),
      integral_const_mul,xuIntegral_reflect (fun x => (S i).eval x*(S j).eval x*w x),horth]
    by_cases h : i=j
    · subst j
      norm_num [← pow_two,hs]
    · simp [h]
  · intro t i ht
    simp_rw [hT,mul_pow,hs,one_mul,w']
    have h := xuIntegral_reflect (fun x => (S i).eval x^2*w x/(Real.cosh t+x))
    simp only [← sub_eq_add_neg] at h
    rw [h]
    exact hdiag t i ht
  · intro n x
    have h := hrec n (-x); simp_rw [hT,pow_succ]
    ring_nf; simp only [Nat.add_comm 1 n,Nat.add_comm 2 n]
    linear_combination ((-1 : ℝ)^n)*h
  · intro t i j
    simp_rw [hT,w']
    rw [pow_add,show (fun x => (-1 : ℝ)^i*(S i).eval (-x)*((-1 : ℝ)^j*(S j).eval (-x))*w (-x)/(Real.cosh t-x)) =
      fun x => ((-1 : ℝ)^i*(-1 : ℝ)^j)*((S i).eval (-x)*(S j).eval (-x)*w (-x)/(Real.cosh t-x)) from funext (fun x => by ring),
      integral_const_mul]
    congr 1; have h := xuIntegral_reflect (fun x => (S i).eval x*(S j).eval x*w x/(Real.cosh t+x))
    simpa only [← sub_eq_add_neg] using h


open Polynomial in
private theorem xuChebyshev_forced (x : ℝ) (e r : ℕ → ℝ)
    (h0 : e 0 = 0) (h1 : e 1 = r 0)
    (hrec : ∀ n : ℕ, e (n+2) = 2*x*e (n+1)-e n+r (n+1)) (m : ℕ) :
    e m = ∑ k ∈ Finset.range m, (Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k := by
  induction m using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more n ih₀ ih₁ =>
      rw [hrec,ih₀,ih₁,Finset.sum_range_succ _ (n+1)]
      have hsum : (∑ k ∈ Finset.range n, (Chebyshev.U ℝ ((n : ℤ)-1-k)).eval x*r k) =
          ∑ k ∈ Finset.range (n+1), (Chebyshev.U ℝ ((n : ℤ)-1-k)).eval x*r k := by
        rw [Finset.sum_range_succ]
        simp only [show (n : ℤ)-1-n = -1 by ring,Chebyshev.U_neg_one,eval_zero,zero_mul,add_zero]
      rw [hsum,Finset.mul_sum,← Finset.sum_sub_distrib]; push_cast
      have ht : ((n : ℤ)+2-1-((n : ℤ)+1)) = 0 := by ring
      rw [ht,Chebyshev.U_zero,eval_one,one_mul]; congr 1
      apply Finset.sum_congr rfl; intro k hk
      have h := congrArg (eval x) (Chebyshev.U_add_two ℝ ((n : ℤ)-1-k))
      simp only [eval_sub,eval_mul,eval_ofNat,eval_X] at h
      rw [show (n : ℤ)+1-1-k = (n : ℤ)-1-k+1 by ring,
        show (n : ℤ)+2-1-k = (n : ℤ)-1-k+2 by ring,h]
      ring

private theorem xuSin_nat_mul_bound (m : ℕ) (θ : ℝ) :
    |Real.sin ((m : ℝ)*θ)| ≤ (m : ℝ)*|Real.sin θ| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      _ ≤ |Real.sin ((m : ℝ)*θ)*Real.cos θ|+
        |Real.cos ((m : ℝ)*θ)*Real.sin θ| := abs_add_le _ _
      _ ≤ (m : ℝ)*|Real.sin θ|+|Real.sin θ| := by
        rw [abs_mul,abs_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
      _ = _ := by ring

open Polynomial in
private theorem xuChebyshev_U_bound (m : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) :
    |(Chebyshev.U ℝ (m : ℤ)).eval x| ≤ (m : ℝ)+1 := by
  let θ := Real.arccos x; have hθ : 0 < θ := Real.arccos_pos.mpr hx.2
  have hθ' : θ < Real.pi := Real.arccos_lt_pi.mpr hx.1
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have he := Chebyshev.U_real_cos θ (m : ℤ); rw [Real.cos_arccos hx.1.le hx.2.le] at he
  have h := xuSin_nat_mul_bound (m+1) θ; push_cast at he h
  rw [← he,abs_mul,abs_of_pos hs] at h; exact (mul_le_mul_iff_of_pos_right hs).mp h
private theorem xuCross_abs_norm (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (hU : (∫ x in Set.Ioo (-1 : ℝ) 1, u x^2*w x ∂volume) = 1)
    (hV : (∫ x in Set.Ioo (-1 : ℝ) 1, v x^2*w x ∂volume) = 1) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, |u x*v x*w x| ∂volume) ≤ 1 := by
  calc
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, (u x^2*w x+v x^2*w x)/2 ∂volume := by
      apply integral_mono_ae (xuIntegrable_weighted (f := fun x => u x*v x) (hu.mul hv) hw).abs
        (((xuIntegrable_weighted (f := fun x => u x^2) (hu.pow 2) hw).add (xuIntegrable_weighted (f := fun x => v x^2) (hv.pow 2) hw)).div_const 2)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h := sq_nonneg (|u x|-|v x|)
      have he : |u x| * |v x| ≤ (u x^2+v x^2)/2 := by
        nlinarith [sq_abs (u x),sq_abs (v x)]
      change |u x*v x*w x| ≤ _; rw [abs_mul,abs_mul,abs_of_nonneg (hw0 x hx)]
      calc
        _ ≤ (u x^2+v x^2)/2*w x := mul_le_mul_of_nonneg_right he (hw0 x hx)
        _ = _ := by simp only [Pi.add_apply]; ring
    _ = _ := by rw [integral_div,integral_add (xuIntegrable_weighted (by fun_prop) hw)
      (xuIntegrable_weighted (by fun_prop) hw),hU,hV]; norm_num
open Polynomial in
private theorem xuBounded_cross_entry (g F : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume) (hF : Continuous F)
    (M : ℝ) (hM : 0 ≤ M) (hF' : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, |F x| ≤ M)
    (hg' : (∫ x in Set.Ioo (-1 : ℝ) 1, |g x| ∂volume) ≤ 1) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, F x*g x ∂volume| ≤ M := by
  calc
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, |F x*g x| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, M*|g x| ∂volume := by
      apply integral_mono_ae (xuIntegrable_weighted hF hg).abs
        (hg.abs.const_mul M)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; change |F x*g x| ≤ M*|g x|
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF' x hx) (abs_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; nlinarith

open Polynomial in
private theorem xuChebyshev_band (w : ℝ → ℝ)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (k i j : ℕ) (hij : i+k < j ∨ j+k < i) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, (Chebyshev.T ℝ (k : ℤ)).eval x*(S i).eval x*(S j).eval x*w x ∂volume) = 0 := by
  let T := Chebyshev.T ℝ (k : ℤ)
  have hT : T.natDegree = k := by simp [T,Chebyshev.natDegree_T]
  rcases hij with hij | hij
  · have h := hO j (T*S i) (by apply natDegree_mul_le.trans_lt; rw [hT,hd]; omega)
    rw [← h]; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [eval_mul]; ring)
  · have h := hO i (T*S j) (by apply natDegree_mul_le.trans_lt; rw [hT,hd]; omega)
    rw [← h]; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [eval_mul]; ring)

open Polynomial in
private theorem xuPolynomial_shift_exists (S : ℕ → Polynomial ℝ)
    (hd : ∀ n, (S n).natDegree = n ∧ S n ≠ 0) :
    ∃ U : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ, ∀ n, U (S n) = S (n+1) := by
  let seq : Polynomial.Sequence ℝ := ⟨S,fun n => (degree_eq_natDegree (hd n).2).trans (by rw [(hd n).1])⟩
  let basis := seq.basis (fun n => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hd n).2))
  let U := basis.constr ℝ (fun n => S (n+1)); refine ⟨U,?_⟩
  intro n; have he : basis n = S n := seq.basis_eq_self _ n
  rw [← he]; exact Module.Basis.constr_basis _ _ _ _

open Polynomial in
private theorem xuShift_cross_residual (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hN : ∀ n, (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x ∂volume) = 1)
    (U : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) (hU : ∀ n, U (S n) = S (n+1))
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (s : Finset ℕ) (c : ℕ → ℝ) (P : Polynomial ℝ)
    (hP : P = ∑ l ∈ s, C (c l)*S l)
    (D : ℝ) (hD : 0 ≤ D) (hc : ∀ l ∈ s, |c l| ≤ 1)
    (hpos : ∀ l ∈ s, 1 ≤ l)
    (ha : ∀ l ∈ s, |a l-a (l-1)| ≤ D ∧ |a (l+1)-a l| ≤ D)
    (hb : ∀ l ∈ s, |b l-b (l-1)| ≤ D)
    (j : ℕ) (F : Polynomial ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, |F.eval x| ≤ K) :
    |∫ x in Set.Ioo (-1 : ℝ) 1,
      (S j).eval x*F.eval x*(X*U P-U (X*P)).eval x*w x ∂volume| ≤ 3*D*K*(s.card : ℝ) := by
  have hrec' (n : ℕ) : X*S (n+1) = C (a n)*S n+C (b n)*S (n+1)+C (a (n+1))*S (n+2) := by
    apply Polynomial.funext; intro x
    simpa only [eval_mul,eval_add,eval_C,eval_X] using hrec n x
  have hshift (l : ℕ) (hl : 1 ≤ l) :
      X*U (S l)-U (X*S l) =
        C (a l-a (l-1))*S l+C (b l-b (l-1))*S (l+1)+C (a (l+1)-a l)*S (l+2) := by
    have h := hrec' (l-1); rw [show l-1+1=l by omega,show l-1+2=l+1 by omega] at h
    rw [hU,hrec',h]
    have hUC (c : ℝ) (n : ℕ) : U (C c*S n) = C c*S (n+1) := by
      rw [← smul_eq_C_mul,map_smul,hU,smul_eq_C_mul]
    simp only [map_add,hUC,show l-1+1=l by omega]
    simp only [map_sub]; ring
  have he : X*U P-U (X*P) = ∑ l ∈ s, C (c l)*(X*U (S l)-U (X*S l)) := by
    rw [hP]; simp only [map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l hl
    rw [show X*(C (c l)*S l) = C (c l)*(X*S l) by ring,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul]
    simp only [smul_eq_C_mul]; ring
  rw [he]; simp only [eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum _ (fun l _ => xuIntegrable_weighted (by fun_prop) hw)]
  calc
    _ ≤ ∑ l ∈ s, |∫ x in Set.Ioo (-1 : ℝ) 1, (S j).eval x*F.eval x*(c l*(X*U (S l)-U (X*S l)).eval x)*w x ∂volume| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ s, 3*D*K := by
      apply Finset.sum_le_sum; intro l hl
      rw [hshift l (hpos l hl)]; simp only [eval_add,eval_mul,eval_C]
      let g := fun n x => (S j).eval x*(S n).eval x*w x
      have hg (n : ℕ) : IntegrableOn (g n) (Set.Ioo (-1 : ℝ) 1) volume := xuIntegrable_weighted (by fun_prop) hw
      have hgN (n : ℕ) := xuCross_abs_norm (S j).eval (S n).eval w (S j).continuous (S n).continuous hw hw0 (hN j) (hN n)
      have hI (n : ℕ) : |∫ x in Set.Ioo (-1 : ℝ) 1, F.eval x*g n x ∂volume| ≤ K :=
        xuBounded_cross_entry (g n) F.eval (hg n) F.continuous K hK hF (hgN n)
      have he : (∫ x in Set.Ioo (-1 : ℝ) 1, (S j).eval x*F.eval x*(c l*((a l-a (l-1))*(S l).eval x+
          (b l-b (l-1))*(S (l+1)).eval x+(a (l+1)-a l)*(S (l+2)).eval x))*w x ∂volume) =
          c l*((a l-a (l-1))*(∫ x in Set.Ioo (-1 : ℝ) 1, F.eval x*g l x ∂volume)+
          (b l-b (l-1))*(∫ x in Set.Ioo (-1 : ℝ) 1, F.eval x*g (l+1) x ∂volume)+
          (a (l+1)-a l)*(∫ x in Set.Ioo (-1 : ℝ) 1, F.eval x*g (l+2) x ∂volume)) := by
        rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
        have h1 : IntegrableOn (fun x => (a l-a (l-1))*(F.eval x*g l x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          (xuIntegrable_weighted F.continuous (hg l)).const_mul _
        have h2 : IntegrableOn (fun x => (b l-b (l-1))*(F.eval x*g (l+1) x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          (xuIntegrable_weighted F.continuous (hg (l+1))).const_mul _
        have h3 : IntegrableOn (fun x => (a (l+1)-a l)*(F.eval x*g (l+2) x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          (xuIntegrable_weighted F.continuous (hg (l+2))).const_mul _
        have h12 : IntegrableOn (fun x => (a l-a (l-1))*(F.eval x*g l x)+(b l-b (l-1))*(F.eval x*g (l+1) x)) (Set.Ioo (-1 : ℝ) 1) volume := h1.add h2
        rw [← integral_add h1 h2,← integral_add h12 h3,← integral_const_mul]; apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by dsimp [g,Pi.add_apply,Pi.mul_apply]; ring)
      rw [he,abs_mul]
      apply (mul_le_mul_of_nonneg_left ?_ (abs_nonneg (c l))).trans
        (mul_le_of_le_one_left (by positivity : 0 ≤ 3*D*K) (hc l hl))
      calc
        _ ≤ |(a l-a (l-1))*(∫ x in Set.Ioo (-1 : ℝ) 1, F.eval x*g l x ∂volume)|+
            |(b l-b (l-1))*(∫ x in Set.Ioo (-1 : ℝ) 1, F.eval x*g (l+1) x ∂volume)|+
            |(a (l+1)-a l)*(∫ x in Set.Ioo (-1 : ℝ) 1, F.eval x*g (l+2) x ∂volume)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ D*K+D*K+D*K := by
          simp_rw [abs_mul]
          exact add_le_add (add_le_add (mul_le_mul (ha l hl).1 (hI l) (abs_nonneg _) hD)
            (mul_le_mul (hb l hl) (hI (l+1)) (abs_nonneg _) hD))
            (mul_le_mul (ha l hl).2 (hI (l+2)) (abs_nonneg _) hD)
        _ = _ := by ring
    _ = _ := by simp [nsmul_eq_mul]; ring
open Polynomial in
private theorem xuChebyshev_shift_bound_general (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (K : ℝ) (hK : 1 ≤ K)
    (ha : ∀ n, |a (n+1)-a n| ≤ 2*K/((n : ℝ)+1)^3)
    (hb : ∀ n, |b (n+1)-b n| ≤ 2*K/((n : ℝ)+1)^3)
    (i j m : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) (hm : 1 ≤ m) (hmi : 2*m ≤ i) :
    let M := fun (k i j : ℕ) => ∫ x in Set.Ioo (-1 : ℝ) 1,
      (Chebyshev.T ℝ (k : ℤ)).eval x*(S i).eval x*(S j).eval x*w x ∂volume
    |M m (i+1) (j+1)-M m i j| ≤ 288*K*(m : ℝ)^3/(i : ℝ)^3 := by
  intro M; obtain ⟨U,hU⟩ := xuPolynomial_shift_exists S hd
  let T := fun k : ℕ => Chebyshev.T ℝ (k : ℤ); let P := fun k => T k*S i
  let c := fun (k l : ℕ) => M k i l; let s := fun k => Finset.Icc (i-k) (i+k)
  let D := 16*K/(i : ℝ)^3
  have hD : 0 < D := by dsimp [D]; positivity
  have hN (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x ∂volume) = 1 := by
    simpa [pow_two] using horth n n
  have hc (k l : ℕ) : |c k l| ≤ 1 := by
    have h := xuBounded_cross_entry (fun x => (S i).eval x*(S l).eval x*w x) (T k).eval
      (xuIntegrable_weighted (by fun_prop) hw) (T k).continuous 1 (by norm_num)
      (fun x hx => Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hx.1.le,hx.2.le⟩))
      (xuCross_abs_norm _ _ _ (S i).continuous (S l).continuous hw hw0 (hN i) (hN l))
    convert h using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp [c,M,T]; ring)
  have hc0 (k l : ℕ) (hl : i+k < l ∨ l+k < i) : c k l = 0 :=
    xuChebyshev_band w S (fun n => (hd n).1) hO k i l hl
  have hP (k : ℕ) : P k = ∑ l ∈ s k, C (c k l)*S l := by
    have hdP : (P k).natDegree ≤ i+k := by
      refine natDegree_mul_le.trans ?_; dsimp [P,T]
      rw [Chebyshev.natDegree_T,(hd i).1]; omega
    have h := xuOrthogonal_expansion w hw S hd horth (P k) (i+k) hdP
    have he (l : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (P k).eval x*(S l).eval x*w x ∂volume) = c k l := by
      simp [P,T,c,M]
    simp_rw [he] at h; rw [h]
    symm
    apply Finset.sum_subset
    · intro l hl
      have h := Finset.mem_Icc.mp hl; exact Finset.mem_range.mpr (by omega)
    · intro l hl hl'
      have hh : l < i-k := by
        have h := Finset.mem_range.mp hl
        by_contra hn
        exact hl' (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [hc0 k l (Or.inr (by omega)),C_0,zero_mul]
  have hsmall (k : ℕ) (hk : k ≤ m) (l : ℕ) (hl : l ∈ s k) :
      1 ≤ l ∧ |a l-a (l-1)| ≤ D ∧ |a (l+1)-a l| ≤ D ∧ |b l-b (l-1)| ≤ D := by
    have hl₁ := (Finset.mem_Icc.mp hl).1; have hl0 : 1 ≤ l := by omega
    have hli : i ≤ 2*l := by omega
    have hlr : (i : ℝ) ≤ 2*(l : ℝ) := by exact_mod_cast hli
    have hpow : (i : ℝ)^3 ≤ 8*(l : ℝ)^3 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (i : ℝ)) hlr 3
      nlinarith
    have hD' : 2*K/(l : ℝ)^3 ≤ D := by
      dsimp [D]; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ K by linarith)]
    have hl' : ((l-1 : ℕ) : ℝ)+1 = l := by rw [Nat.cast_sub hl0]; norm_num
    have h1 := ha (l-1); have h3 := hb (l-1)
    rw [show l-1+1=l by omega,hl'] at h1 h3
    have h2 := ha l
    have hh : 2*K/((l : ℝ)+1)^3 ≤ 2*K/(l : ℝ)^3 := by gcongr <;> linarith
    exact ⟨hl0,h1.trans hD',(h2.trans hh).trans hD',h3.trans hD'⟩
  let e := fun k x => (T k).eval x*(S (i+1)).eval x-(U (P k)).eval x
  let r := fun k x => if k=0 then (X*U (P k)-U (X*P k)).eval x else
      2*(X*U (P k)-U (X*P k)).eval x
  have hP0 : P 0 = S i := by simp [P,T,Chebyshev.T_zero]
  have hP1 : P 1 = X*S i := by simp [P,T,Chebyshev.T_one]
  have hPstep (k : ℕ) : P (k+2)=2*X*P (k+1)-P k := by
    dsimp [P,T]; push_cast
    rw [Chebyshev.T_add_two]; ring
  have he (x : ℝ) : e m x = ∑ k ∈ Finset.range m, (Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x := by
    apply xuChebyshev_forced x (fun k => e k x) (fun k => r k x)
    · simp [e,hP0,hU,T,Chebyshev.T_zero]
    · simp [e,r,hP0,hP1,hU,T,Chebyshev.T_one]
    · intro k
      dsimp [e,r]; rw [hPstep]
      simp only [map_sub,Nat.succ_ne_zero,ite_false,show (2 : Polynomial ℝ)=C 2 from (Polynomial.C_ofNat 2).symm]
      rw [show C 2*X*P (k+1) = C 2*(X*P (k+1)) by ring,← smul_eq_C_mul,map_smul,smul_eq_C_mul]
      dsimp [T]; push_cast
      rw [Chebyshev.T_add_two]; simp only [eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_ofNat]
      ring
  by_cases hj : j ≤ i+m
  · have hjm : j ∈ s m := Finset.mem_Icc.mpr ⟨by omega,hj⟩
    have hv : (∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*(U (P m)).eval x*w x ∂volume) = c m j := by
      rw [hP]; simp only [map_sum]
      have hUC (d : ℝ) (n : ℕ) : U (C d*S n) = C d*S (n+1) := by
        rw [← smul_eq_C_mul,map_smul,hU,smul_eq_C_mul]
      simp_rw [hUC]; simp only [eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,Finset.sum_mul]
      rw [integral_finsetSum _ (fun l _ => xuIntegrable_weighted (by fun_prop) hw)]
      have h (l : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*(c m l*(S (l+1)).eval x)*w x ∂volume) =
          c m l*(if j=l then 1 else 0) := by
        rw [show (fun x => (S (j+1)).eval x*(c m l*(S (l+1)).eval x)*w x) =
          fun x => c m l*((S (j+1)).eval x*(S (l+1)).eval x*w x) from funext (fun x => by ring),
          integral_const_mul,horth]
        simp
      simp_rw [h]; rw [Finset.sum_eq_single_of_mem j hjm]
      · simp
      · intro k hk hkj
        simp [Ne.symm hkj]
    have hI : M m (i+1) (j+1)-M m i j =
        ∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*e m x*w x ∂volume := by
      change M m (i+1) (j+1)-c m j = _; rw [← hv]
      dsimp [M,e]
      rw [show (fun x => (S (j+1)).eval x*((T m).eval x*(S (i+1)).eval x-(U (P m)).eval x)*w x) =
        fun x => (Chebyshev.T ℝ (m : ℤ)).eval x*(S (i+1)).eval x*(S (j+1)).eval x*w x-
          (S (j+1)).eval x*(U (P m)).eval x*w x from funext (fun x => by dsimp [T]; ring),
        integral_sub (xuIntegrable_weighted (by fun_prop) hw) (xuIntegrable_weighted (by fun_prop) hw)]
    rw [hI]; simp_rw [he,Finset.mul_sum,Finset.sum_mul]
    have hr (k : ℕ) : Continuous (r k) := by dsimp [r]; split <;> fun_prop
    have hInt (k : ℕ) : IntegrableOn (fun x => (S (j+1)).eval x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x)*w x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegrable_weighted ((S (j+1)).continuous.mul ((Polynomial.continuous _).mul (hr k))) hw
    rw [integral_finsetSum _ (fun k _ => hInt k)]
    calc
      _ ≤ ∑ k ∈ Finset.range m, |∫ x in Set.Ioo (-1 : ℝ) 1,
        (S (j+1)).eval x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x)*w x ∂volume| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, 6*D*(m : ℝ)*(2*(m : ℝ)+1) := by
        apply Finset.sum_le_sum; intro k hk
        have hk' := Finset.mem_range.mp hk; let F := Chebyshev.U ℝ ((m : ℤ)-1-k)
        have hF (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : |F.eval x| ≤ (m : ℝ) := by
          have h := xuChebyshev_U_bound (m-1-k) x hx; rw [show ((m-1-k : ℕ) : ℤ) = (m : ℤ)-1-k by omega] at h
          dsimp [F]; refine h.trans ?_
          rw [Nat.cast_sub (by omega : k ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hh := xuShift_cross_residual w hw hw0 S hN U hU a b hrec (s k) (c k) (P k)
          (hP k) D hD.le (fun l _ => hc k l) (fun l hl => (hsmall k hk'.le l hl).1)
          (fun l hl => ⟨(hsmall k hk'.le l hl).2.1,(hsmall k hk'.le l hl).2.2.1⟩)
          (fun l hl => (hsmall k hk'.le l hl).2.2.2) (j+1) F m (by positivity) hF
        have hcard : ((s k).card : ℝ) ≤ 2*(m : ℝ)+1 := by
          have h : (s k).card ≤ 2*m+1 := by dsimp [s]; rw [Nat.card_Icc]; omega
          exact_mod_cast h
        by_cases hk0 : k=0
        · subst k
          simp only [r,ite_true]
          change |∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*(F.eval x*(X*U (P 0)-U (X*P 0)).eval x)*w x ∂volume| ≤ 6*D*(m : ℝ)*(2*(m : ℝ)+1)
          have hh' : |∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*(F.eval x*(X*U (P 0)-U (X*P 0)).eval x)*w x ∂volume| ≤
              3*D*(m : ℝ)*((s 0).card : ℝ) := by
            convert hh using 1
            congr 1; apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun x => by ring)
          refine hh'.trans ?_
          have h := mul_le_mul_of_nonneg_left hcard (show 0 ≤ 3*D*(m : ℝ) by positivity)
          have h' : 0 ≤ 3*D*(m : ℝ)*(2*(m : ℝ)+1) := by positivity
          linarith only [h,h']
        · simp only [r,if_neg hk0]
          have he : (∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*(F.eval x*(2*(X*U (P k)-U (X*P k)).eval x))*w x ∂volume) =
              2*(∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*F.eval x*(X*U (P k)-U (X*P k)).eval x*w x ∂volume) := by
            rw [← integral_const_mul]; apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun x => by ring)
          change |∫ x in Set.Ioo (-1 : ℝ) 1, (S (j+1)).eval x*(F.eval x*(2*(X*U (P k)-U (X*P k)).eval x))*w x ∂volume| ≤ _
          rw [he,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
          refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans ?_
          nlinarith [mul_le_mul_of_nonneg_left hcard (show 0 ≤ 6*D*(m : ℝ) by positivity)]
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; dsimp [D]
        have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
        field_simp; nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ K by linarith) (sq_nonneg (m : ℝ))) (show 0 ≤ (m : ℝ)-1 by linarith)]
  · have h₁ := xuChebyshev_band w S (fun n => (hd n).1) hO m i j (Or.inl (by omega))
    have h₂ := xuChebyshev_band w S (fun n => (hd n).1) hO m (i+1) (j+1) (Or.inl (by omega))
    dsimp [M]; rw [h₁,h₂,sub_zero,abs_zero]
    positivity

open Polynomial in
private theorem xuCos_half_integral (k : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi/2, Real.cos (2*(k : ℝ)*θ)) =
      if k = 0 then Real.pi/2 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, intervalIntegral.integral_comp_mul_left _
      (show 2*(k : ℝ) ≠ 0 by exact mul_ne_zero (by norm_num) (by exact_mod_cast hk)),
      integral_cos]
    rw [show 2*(k : ℝ)*(Real.pi/2) = (k : ℝ)*Real.pi by ring, Real.sin_int_mul_pi]
    simp

private theorem xuCos_half_product (n j l : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi/2,
      Real.cos (((n : ℝ)-2*j)*θ)*Real.cos (((n : ℝ)-2*l)*θ)) =
      (Real.pi/4)*((if j = l then 1 else 0)+(if j+l = n then 1 else 0)) := by
  have he (θ : ℝ) :
      Real.cos (((n : ℝ)-2*j)*θ)*Real.cos (((n : ℝ)-2*l)*θ) =
        (1/2)*(Real.cos (2*((l : ℝ)-j)*θ)+Real.cos (2*((n : ℝ)-j-l)*θ)) := by
    rw [show 2*((l : ℝ)-j)*θ = ((n : ℝ)-2*j)*θ-((n : ℝ)-2*l)*θ by ring,
        show 2*((n : ℝ)-j-l)*θ = ((n : ℝ)-2*j)*θ+((n : ℝ)-2*l)*θ by ring,
        Real.cos_sub, Real.cos_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h₁ := xuCos_half_integral ((l : ℤ)-j)
  have h₂ := xuCos_half_integral ((n : ℤ)-j-l); push_cast at h₁ h₂
  rw [h₁,h₂]; have h₃ : (l : ℤ)-j = 0 ↔ j = l := by omega
  have h₄ : (n : ℤ)-j-l = 0 ↔ j+l = n := by omega
  simp only [h₃,h₄]
  split <;> split <;> simp_all <;> ring

private theorem xuSummable_quadratic_error (d : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hd : ∀ j, |d j| ≤ C/((j : ℝ)+1)^2) :
    Summable d ∧ ∀ n : ℕ, 1 ≤ n →
      |(∑' j, d j) - ∑ j ∈ Finset.range n, d j| ≤ C/(n : ℝ) := by
  have hs : Summable (fun j : ℕ => C/((j : ℝ)+1)^2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    have h' := (summable_nat_add_iff (f := fun j : ℕ => ((j : ℝ)^2)⁻¹) 1).mpr h
    simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] using h'.mul_left C
  have hd' : Summable d := Summable.of_norm_bounded hs (fun j => by simpa [Real.norm_eq_abs] using hd j)
  refine ⟨hd',?_⟩; intro n hn
  have hnpos : 0 < (n : ℝ) := by positivity
  have htail : Summable (fun j => d (j+n)) := (summable_nat_add_iff n).mpr hd'
  rw [← hd'.sum_add_tsum_nat_add n,add_sub_cancel_left]
  have ht : Filter.Tendsto (fun k : ℕ => |∑ j ∈ Finset.range k, d (j+n)|)
      Filter.atTop (nhds |∑' j, d (j+n)|) :=
    (continuous_abs.continuousAt.tendsto).comp htail.hasSum.tendsto_sum_nat
  apply le_of_tendsto ht; filter_upwards [] with k
  calc
    _ ≤ ∑ j ∈ Finset.range k, |d (j+n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, (C/((j : ℝ)+n)-C/((j : ℝ)+n+1)) := by
      apply Finset.sum_le_sum; intro j hj
      have h := hd (j+n); push_cast at h
      refine h.trans ?_; let x : ℝ := (j : ℝ)+n
      have hx : 0 < x := by dsimp [x]; positivity
      change C/(x+1)^2 ≤ C/x-C/(x+1)
      rw [show C/x-C/(x+1) = C/(x*(x+1)) by field_simp; ring]
      apply div_le_div_of_nonneg_left hC (by positivity)
      nlinarith
    _ = C/(n : ℝ)-C/((k : ℝ)+n) := by
      have h := Finset.sum_range_sub' (fun j : ℕ => C/((j : ℝ)+n)) k; push_cast at h
      simpa [add_assoc,add_comm,add_left_comm] using h
    _ ≤ _ := sub_le_self _ (by positivity)
private theorem xuCosine_coefficient_decay (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
      |∫ θ in (0 : ℝ)..Real.pi/2, f θ*Real.cos (2*(j : ℝ)*θ)| ≤ C/(j : ℝ)^2 := by
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hd := hf.deriv; have hd2 := hd.deriv
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hd2.continuousOn.norm
  have hM' (x : ℝ) (hx : x ∈ Set.Icc 0 b) : |deriv (deriv f) x| ≤ M := by
    rw [← Real.norm_eq_abs]; exact hM (Set.mem_image_of_mem _ hx)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨le_rfl,hb.le⟩)
  let C := |deriv f b|+|deriv f 0|+M*b+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro j hj; let k : ℝ := 2*j
  have hk : 0 < k := by dsimp [k]; positivity
  have hU : Set.uIcc (0 : ℝ) b = Set.Icc 0 b := Set.uIcc_of_le hb.le
  have hs (x : ℝ) : HasDerivAt (fun θ : ℝ => Real.sin (k*θ)) (k*Real.cos (k*x)) x := by
    convert (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;> first | rfl | ring
  have hc (x : ℝ) : HasDerivAt (fun θ : ℝ => Real.cos (k*θ)) (-k*Real.sin (k*x)) x := by
    convert (Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;> first | rfl | ring
  have hsin : Real.sin (k*b) = 0 := by
    dsimp [k,b]; rw [show 2*(j : ℝ)*(Real.pi/2) = (j : ℝ)*Real.pi by ring]
    exact Real.sin_nat_mul_pi j
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := b) (u := f) (v := fun θ => Real.sin (k*θ))
      (u' := deriv f) (v' := fun θ => k*Real.cos (k*θ))
      (by rw [hU]; exact hf.continuousOn) (by fun_prop)
      (fun θ hθ => (hf θ (by
        exact Set.Ioo_subset_Icc_self (by simpa [min_eq_left hb.le,max_eq_right hb.le] using hθ))).differentiableAt.hasDerivAt)
      (fun θ _ => hs θ)
      (by apply ContinuousOn.intervalIntegrable; rw [hU]; exact hd.continuousOn)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [hsin,mul_zero,Real.sin_zero,zero_sub] at hp
  rw [show (fun θ : ℝ => f θ*(k*Real.cos (k*θ))) = fun θ => k*(f θ*Real.cos (k*θ))
    from funext (fun θ => by ring),intervalIntegral.integral_const_mul] at hp
  have hp' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := b) (u := deriv f) (v := fun θ => Real.cos (k*θ))
      (u' := deriv (deriv f)) (v' := fun θ => -k*Real.sin (k*θ))
      (by rw [hU]; exact hd.continuousOn) (by fun_prop)
      (fun θ hθ => (hd θ (by
        exact Set.Ioo_subset_Icc_self (by simpa [min_eq_left hb.le,max_eq_right hb.le] using hθ))).differentiableAt.hasDerivAt)
      (fun θ _ => hc θ)
      (by apply ContinuousOn.intervalIntegrable; rw [hU]; exact hd2.continuousOn)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [show (fun θ : ℝ => deriv f θ*(-k*Real.sin (k*θ))) =
    fun θ => -k*(deriv f θ*Real.sin (k*θ)) from funext (fun θ => by ring),
    intervalIntegral.integral_const_mul,mul_zero,Real.cos_zero,mul_one] at hp'
  have he : k^2*(∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)) =
      deriv f b*Real.cos (k*b)-deriv f 0 -
        ∫ θ in (0 : ℝ)..b, deriv (deriv f) θ*Real.cos (k*θ) := by
    linear_combination k*hp+hp'
  have hi : |∫ θ in (0 : ℝ)..b, deriv (deriv f) θ*Real.cos (k*θ)| ≤ M*b := by
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun θ =>
      deriv (deriv f) θ*Real.cos (k*θ)) (a := 0) (b := b) (C := M)
      (fun θ hθ => by
        rw [Real.norm_eq_abs,abs_mul]
        calc
          _ ≤ M*1 := mul_le_mul (hM' θ (by rw [← hU]; exact Set.uIoc_subset_uIcc hθ))
            (Real.abs_cos_le_one _) (abs_nonneg _) hM0
          _ = _ := mul_one _)
    simpa [abs_of_pos hb] using h
  have hbound :
      k^2*|∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)| ≤ C := by
    rw [← abs_of_pos (show 0 < k^2 by positivity),← abs_mul,he]
    calc
      _ ≤ |deriv f b*Real.cos (k*b)-deriv f 0|+
          |∫ θ in (0 : ℝ)..b, deriv (deriv f) θ*Real.cos (k*θ)| := abs_sub _ _
      _ ≤ |deriv f b*Real.cos (k*b)|+|deriv f 0|+M*b := by
        exact add_le_add (abs_sub _ _) hi
      _ ≤ C := by
        rw [abs_mul]; have h := mul_le_of_le_one_right (abs_nonneg (deriv f b)) (Real.abs_cos_le_one (k*b))
        dsimp [C]; linarith
  change |∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)| ≤ C/(j : ℝ)^2; apply (le_div_iff₀ (by positivity)).mpr
  have hk' : (j : ℝ)^2 ≤ k^2 := by dsimp [k]; nlinarith
  calc
    _ ≤ k^2*|∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
    _ ≤ C := hbound
open Polynomial in
private theorem xuCosine_complete (h : ℝ → ℝ)
    (hh : ContinuousOn h (Set.Icc 0 (Real.pi/2)))
    (hh0 : ∀ j : ℕ, (∫ θ in (0 : ℝ)..Real.pi/2, h θ*Real.cos (2*j*θ)) = 0) :
    ∀ θ ∈ Set.Icc 0 (Real.pi/2), h θ = 0 := by
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  let S : Polynomial.Sequence ℝ := ⟨fun j => Chebyshev.T ℝ j,
    fun j => by rw [Chebyshev.degree_T]; simp⟩
  have hSpan : Submodule.span ℝ (Set.range S) = ⊤ :=
    S.span (fun j => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero j)))
  have hi (p : Polynomial ℝ) : IntervalIntegrable (fun θ : ℝ => h θ*p.eval (Real.cos (2*θ))) volume 0 b :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hb.le]; exact hh.mul (by fun_prop))
  let A : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∫ θ in (0 : ℝ)..b, h θ*p.eval (Real.cos (2*θ))
      map_add' := by
        intro p q; simp only [eval_add,mul_add]
        exact intervalIntegral.integral_add (hi p) (hi q)
      map_smul' := by
        intro c p; simp only [smul_eq_C_mul,eval_mul,eval_C,RingHom.id_apply,smul_eq_mul]
        rw [show (fun θ : ℝ => h θ*(c*p.eval (Real.cos (2*θ)))) =
          (fun θ => c*(h θ*p.eval (Real.cos (2*θ)))) from funext (fun θ => by ring),
          intervalIntegral.integral_const_mul] }
  have hker : ∀ j : ℕ, S j ∈ LinearMap.ker A := by
    intro j; rw [LinearMap.mem_ker]
    change (∫ θ in (0 : ℝ)..b, h θ*(Chebyshev.T ℝ (j : ℤ)).eval (Real.cos (2*θ))) = 0
    simp_rw [Chebyshev.T_real_cos,Int.cast_natCast]; simpa [b,mul_assoc,mul_left_comm,mul_comm] using hh0 j
  have ha (p : Polynomial ℝ) : (∫ θ in (0 : ℝ)..b, h θ*p.eval (Real.cos (2*θ))) = 0 := by
    have hle : Submodule.span ℝ (Set.range S) ≤ LinearMap.ker A :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hker j)
    rw [hSpan] at hle
    exact LinearMap.mem_ker.mp (hle (Submodule.mem_top : p ∈ (⊤ : Submodule ℝ (Polynomial ℝ))))
  let g : ℝ → ℝ := fun x => h (Real.arccos x/2)
  have hg : ContinuousOn g (Set.Icc (-1) 1) := by
    apply hh.comp (by fun_prop)
    intro x hx; exact ⟨by linarith [Real.arccos_nonneg x],by linarith [Real.arccos_le_pi x]⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hh.norm
  have hm (θ : ℝ) (hθ : θ ∈ Set.Icc 0 b) : |h θ| ≤ M := by
    rw [← Real.norm_eq_abs]; exact hM (Set.mem_image_of_mem _ hθ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hm 0 ⟨le_rfl,hb.le⟩)
  let I := ∫ θ in (0 : ℝ)..b, h θ^2
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hb.le (fun x hx => sq_nonneg _)
  have hI : I = 0 := by
    by_contra hne
    have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hne); let e := I/(2*(M*b+1))
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg e he
    have hp' (θ : ℝ) (hθ : θ ∈ Set.Icc 0 b) : |p.eval (Real.cos (2*θ))-h θ| < e := by
      have ht := hp (Real.cos (2*θ)) ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩; dsimp [g] at ht
      rw [Real.arccos_cos (by linarith [hθ.1]) (by dsimp [b] at hθ; linarith [hθ.2]),
        show 2*θ/2 = θ by ring] at ht
      exact ht
    have hcont : ContinuousOn (fun θ : ℝ => h θ^2) (Set.uIcc 0 b) := by
      rw [Set.uIcc_of_le hb.le]; exact hh.pow 2
    have heq : I = ∫ θ in (0 : ℝ)..b, h θ*(h θ-p.eval (Real.cos (2*θ))) := by
      rw [show (fun θ : ℝ => h θ*(h θ-p.eval (Real.cos (2*θ)))) =
        fun θ => h θ^2 - h θ*p.eval (Real.cos (2*θ)) from funext (fun θ => by ring),
        intervalIntegral.integral_sub hcont.intervalIntegrable (hi p),ha,sub_zero]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := b) (C := M*e)
      (f := fun θ : ℝ => h θ*(h θ-p.eval (Real.cos (2*θ)))) (fun θ hθ => by
        have hθ' : θ ∈ Set.Icc 0 b := by
          rw [← Set.uIcc_of_le hb.le]; exact Set.uIoc_subset_uIcc hθ
        rw [Real.norm_eq_abs,abs_mul,abs_sub_comm (h θ)]
        exact mul_le_mul (hm θ hθ') (hp' θ hθ').le (abs_nonneg _) hM0)
    rw [← heq,Real.norm_eq_abs,abs_of_pos hIpos,sub_zero,abs_of_pos hb] at H
    have hle : M*e*b ≤ I/2 := by
      dsimp [e]; apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hB : 0 < M*b+1 := by positivity
      field_simp [hB.ne']; nlinarith
    linarith
  have hsq : (∫ θ in Set.Icc 0 b, h θ^2 ∂volume) = 0 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb.le]; exact hI
  have hpos : 0 ≤ fun θ => h θ^2 := fun θ => sq_nonneg _
  have hInt : IntegrableOn (fun θ : ℝ => h θ^2) (Set.Icc 0 b) volume :=
    (hh.pow 2).integrableOn_compact isCompact_Icc
  have hae := (integral_eq_zero_iff_of_nonneg hpos hInt).mp hsq
  have hae' : h =ᵐ[volume.restrict (Set.Icc 0 b)] 0 := by
    filter_upwards [hae] with θ hθ; change h θ^2 = 0 at hθ
    change h θ = 0; exact mul_self_eq_zero.mp (by simpa [pow_two] using hθ)
  exact Measure.eqOn_Icc_of_ae_eq volume hb.ne hae' hh continuousOn_const
private theorem xuCosine_expansion (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2))) :
    ∃ (a : ℕ → ℝ) (C : ℝ), 0 < C ∧
      a 0 = (2/Real.pi)*(∫ θ in (0 : ℝ)..Real.pi/2, f θ) ∧
      (∀ j, |a j| ≤ C/((j : ℝ)+1)^2) ∧
      Summable (fun j => |a j|) ∧
      (∀ θ ∈ Set.Icc 0 (Real.pi/2), f θ = ∑' j : ℕ, a j*Real.cos (2*(j : ℝ)*θ)) := by
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  let a := fun j : ℕ => if j = 0 then (2/Real.pi)*(∫ θ in (0 : ℝ)..b, f θ)
    else (4/Real.pi)*(∫ θ in (0 : ℝ)..b, f θ*Real.cos (2*(j : ℝ)*θ))
  obtain ⟨C₀,hC₀,hdecay⟩ := xuCosine_coefficient_decay f hf
  let C := 4*(4/Real.pi)*C₀+|a 0|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have ha₀ : a 0 = (2/Real.pi)*(∫ θ in (0 : ℝ)..b, f θ) := by simp [a]
  have hab (j : ℕ) : |a j| ≤ C/((j : ℝ)+1)^2 := by
    by_cases hj : j = 0
    · subst j
      simp only [Nat.cast_zero,zero_add,one_pow,div_one,C]; linarith [show 0 ≤ 4*(4/Real.pi)*C₀ by positivity]
    · have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
      have hjr : 1 ≤ (j : ℝ) := by exact_mod_cast hj'
      rw [show a j = (4/Real.pi)*(∫ θ in (0 : ℝ)..b, f θ*Real.cos (2*(j : ℝ)*θ)) by simp [a,hj],
        abs_mul,abs_of_pos (by positivity : 0 < 4/Real.pi)]
      calc
        _ ≤ (4/Real.pi)*(C₀/(j : ℝ)^2) :=
          mul_le_mul_of_nonneg_left (hdecay j hj') (by positivity)
        _ ≤ 4*(4/Real.pi)*C₀/((j : ℝ)+1)^2 := by
          have hpos : 0 < (j : ℝ) := by positivity
          field_simp
          nlinarith [mul_nonneg (show 0 ≤ (4/Real.pi)*C₀ by positivity)
            (show 0 ≤ 4*(j : ℝ)^2-((j : ℝ)+1)^2 by nlinarith)]
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp [C]; linarith [abs_nonneg (a 0)]
  have hs : Summable (fun j => |a j|) :=
    (xuSummable_quadratic_error (fun j => |a j|) C hC.le (by simpa only [abs_abs] using hab)).1
  refine ⟨a,C,hC,ha₀,hab,hs,?_⟩
  let G := fun θ : ℝ => ∑' j : ℕ, a j*Real.cos (2*(j : ℝ)*θ)
  have hnorm (j : ℕ) (θ : ℝ) : ‖a j*Real.cos (2*(j : ℝ)*θ)‖ ≤ |a j| := by
    rw [Real.norm_eq_abs,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hGc : Continuous G := continuous_tsum (fun j => by fun_prop) hs hnorm
  have hGs (θ : ℝ) : Summable (fun j => a j*Real.cos (2*(j : ℝ)*θ)) :=
    Summable.of_norm_bounded hs (fun j => hnorm j θ)
  have horth (j l : ℕ) :
      (∫ θ in (0 : ℝ)..b, Real.cos (2*(j : ℝ)*θ)*Real.cos (2*(l : ℝ)*θ)) =
      (Real.pi/4)*((if j = l then 1 else 0)+(if j+l = 0 then 1 else 0)) := by
    have h := xuCos_half_product 0 j l; simpa [b,neg_mul,Real.cos_neg] using h
  have hmoment (l : ℕ) :
      (∫ θ in (0 : ℝ)..b, G θ*Real.cos (2*(l : ℝ)*θ)) =
      ∫ θ in (0 : ℝ)..b, f θ*Real.cos (2*(l : ℝ)*θ) := by
    have hsm : HasSum (fun j : ℕ => ∫ θ in (0 : ℝ)..b,
        (a j*Real.cos (2*(j : ℝ)*θ))*Real.cos (2*(l : ℝ)*θ))
        (∫ θ in (0 : ℝ)..b, G θ*Real.cos (2*(l : ℝ)*θ)) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => |a j|)
      · intro j
        exact (show Continuous (fun θ : ℝ => (a j*Real.cos (2*(j : ℝ)*θ))*Real.cos (2*(l : ℝ)*θ)) by fun_prop).aestronglyMeasurable
      · intro j
        filter_upwards [] with θ _; rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hnorm j θ)
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (2*(l : ℝ)*θ)
      · exact Filter.Eventually.of_forall (fun θ _ => hs)
      · exact intervalIntegrable_const
      · filter_upwards [] with θ _
        exact (hGs θ).hasSum.mul_right _
    rw [← hsm.tsum_eq]
    have he (j : ℕ) :
        (∫ θ in (0 : ℝ)..b, (a j*Real.cos (2*(j : ℝ)*θ))*Real.cos (2*(l : ℝ)*θ)) =
        a j*((Real.pi/4)*((if j = l then 1 else 0)+(if j+l = 0 then 1 else 0))) := by
      rw [show (fun θ : ℝ => a j*Real.cos (2*(j : ℝ)*θ)*Real.cos (2*(l : ℝ)*θ)) =
        fun θ => a j*(Real.cos (2*(j : ℝ)*θ)*Real.cos (2*(l : ℝ)*θ)) from funext (fun θ => mul_assoc _ _ _),
        intervalIntegral.integral_const_mul,horth]
    simp_rw [he]; rw [tsum_eq_single l]
    · by_cases hl : l = 0
      · subst l
        simp [ha₀]
        field_simp <;> ring
      · simp only [ite_eq_left rfl,show l+l ≠ 0 by omega,ite_false,add_zero,mul_one]
        rw [show a l = (4/Real.pi)*(∫ θ in (0 : ℝ)..b, f θ*Real.cos (2*(l : ℝ)*θ)) by simp [a,hl]]
        simp; field_simp
    · intro j hj
      simp only [ite_eq_right hj,ite_eq_right (show j+l ≠ 0 by omega),add_zero,mul_zero]
  have hzero : ∀ θ ∈ Set.Icc 0 b, f θ-G θ = 0 := by
    apply xuCosine_complete (fun θ => f θ-G θ) (hf.continuousOn.sub hGc.continuousOn); intro j
    change (∫ θ in (0 : ℝ)..b, (f θ-G θ)*Real.cos (2*(j : ℝ)*θ)) = 0; simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hb.le]; exact hf.continuousOn.mul (by fun_prop)))
      (Continuous.intervalIntegrable (by fun_prop) _ _),hmoment,sub_self]
  intro θ hθ; exact sub_eq_zero.mp (hzero θ hθ)
private theorem xuQuartic_tail (d : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ k, |d k| ≤ C/((k : ℝ)+1)^4) (J : ℕ) (hJ : 1 ≤ J) :
    Summable d ∧ |(∑' k, d k)-∑ k ∈ Finset.range J, d k| ≤ C/(J : ℝ)^3 := by
  have hJ0 : 0 < (J : ℝ) := by positivity
  have hs : Summable d := (xuSummable_quadratic_error d C hC (fun k => (hd k).trans (by
    apply div_le_div_of_nonneg_left hC (by positivity)
    have hk : 1 ≤ (k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ)+1)) (show 0 ≤ ((k : ℝ)+1)^2-1 by nlinarith)]))).1
  refine ⟨hs,?_⟩; let e := fun k : ℕ => if J ≤ k then d k else 0
  let K := C/(J : ℝ)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he (k : ℕ) : |e k| ≤ K/((k : ℝ)+1)^2 := by
    dsimp [e,K]
    split
    · rename_i hk
      refine (hd k).trans ?_; rw [div_div]
      apply div_le_div_of_nonneg_left hC (by positivity)
      have hk' : (J : ℝ) ≤ (k : ℝ)+1 := by
        linarith [show (J : ℝ) ≤ k by exact_mod_cast hk]
      calc
        _ ≤ ((k : ℝ)+1)^2*((k : ℝ)+1)^2 := by gcongr
        _ = _ := by ring
    · simp only [abs_zero]
      positivity
  obtain ⟨hs',ht⟩ := xuSummable_quadratic_error e K hK he; have h := ht J hJ
  have hz : ∑ k ∈ Finset.range J, e k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    simp [e,show ¬J ≤ k from not_le.mpr (Finset.mem_range.mp hk)]
  rw [hz,sub_zero] at h
  have htail : (∑' k, e k) = (∑' k, d k)-∑ k ∈ Finset.range J, d k := by
    rw [← hs'.sum_add_tsum_nat_add J,hz,zero_add,← hs.sum_add_tsum_nat_add J,add_sub_cancel_left]; apply tsum_congr
    intro k; simp [e,show J ≤ k+J by omega]
  rw [htail] at h
  calc
    _ ≤ K/(J : ℝ) := h
    _ = _ := by dsimp [K]; ring
private theorem xuCosine_smooth_coefficient_fourth (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)))
    (h0 : deriv f 0 = 0) (h1 : deriv f (Real.pi/2) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
      |∫ θ in (0 : ℝ)..Real.pi/2, f θ*Real.cos (2*(j : ℝ)*θ)| ≤ C/(j : ℝ)^4 := by
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hU : Set.uIcc (0 : ℝ) b = Set.Icc 0 b := Set.uIcc_of_le hb.le
  have hd := hf.deriv; have hd2 := hd.deriv
  obtain ⟨B,hB,hB'⟩ := xuCosine_coefficient_decay (deriv (deriv f)) hd2
  refine ⟨B, hB, ?_⟩; intro j hj
  let k : ℝ := 2*j
  have hk : 0 < k := by dsimp [k]; positivity
  have hs (x : ℝ) : HasDerivAt (fun θ : ℝ => Real.sin (k*θ)) (k*Real.cos (k*x)) x := by
    convert (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;> first | rfl | ring
  have hc (x : ℝ) : HasDerivAt (fun θ : ℝ => Real.cos (k*θ)) (-k*Real.sin (k*x)) x := by
    convert (Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;> first | rfl | ring
  have hsin : Real.sin (k*b) = 0 := by
    dsimp [k,b]; rw [show 2*(j : ℝ)*(Real.pi/2) = (j : ℝ)*Real.pi by ring]
    exact Real.sin_nat_mul_pi j
  have hinc (θ : ℝ) (hθ : θ ∈ Set.Ioo (min 0 b) (max 0 b)) : θ ∈ Set.Icc 0 b :=
    Set.Ioo_subset_Icc_self (by simpa [min_eq_left hb.le,max_eq_right hb.le] using hθ)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := b) (u := f) (v := fun θ => Real.sin (k*θ))
      (u' := deriv f) (v' := fun θ => k*Real.cos (k*θ))
      (by rw [hU]; exact hf.continuousOn) (by fun_prop)
      (fun θ hθ => (hf θ (hinc θ hθ)).differentiableAt.hasDerivAt)
      (fun θ _ => hs θ)
      (by apply ContinuousOn.intervalIntegrable; rw [hU]; exact hd.continuousOn)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [hsin,mul_zero,Real.sin_zero,zero_sub] at hp
  rw [show (fun θ : ℝ => f θ*(k*Real.cos (k*θ))) = fun θ => k*(f θ*Real.cos (k*θ))
    from funext (fun θ => by ring),intervalIntegral.integral_const_mul] at hp
  have hp' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := b) (u := deriv f) (v := fun θ => Real.cos (k*θ))
      (u' := deriv (deriv f)) (v' := fun θ => -k*Real.sin (k*θ))
      (by rw [hU]; exact hd.continuousOn) (by fun_prop)
      (fun θ hθ => (hd θ (hinc θ hθ)).differentiableAt.hasDerivAt)
      (fun θ _ => hc θ)
      (by apply ContinuousOn.intervalIntegrable; rw [hU]; exact hd2.continuousOn)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h1' : deriv f b = 0 := h1
  rw [show (fun θ : ℝ => deriv f θ*(-k*Real.sin (k*θ))) =
    fun θ => -k*(deriv f θ*Real.sin (k*θ)) from funext (fun θ => by ring),
    intervalIntegral.integral_const_mul,h0,h1'] at hp'
  simp only [zero_mul,sub_zero] at hp'
  have he : k^2*(∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)) =
      -(∫ θ in (0 : ℝ)..b, deriv (deriv f) θ*Real.cos (k*θ)) := by
    linear_combination k*hp+hp'
  have hbound : k^2*|∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)| ≤ B/(j : ℝ)^2 := by
    rw [← abs_of_pos (show 0 < k^2 by positivity),← abs_mul,he,abs_neg]
    exact hB' j hj
  have hk' : (j : ℝ)^2 ≤ k^2 := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hbound' : (j : ℝ)^2*|∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)| ≤ B/(j : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)).trans hbound
  have hpow : 0 < (j : ℝ)^2 := by positivity
  have h := (le_div_iff₀ hpow).1 hbound'; apply (le_div_iff₀ (by positivity)).2
  nlinarith only [h]
private theorem xuCosine_smooth_expansion_fourth (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)))
    (h0 : deriv f 0 = 0) (h1 : deriv f (Real.pi/2) = 0) :
    ∃ (a : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ j, |a j| ≤ C/((j : ℝ)+1)^4) ∧ Summable (fun j => |a j|) ∧
      (∀ θ ∈ Set.Icc 0 (Real.pi/2), f θ = ∑' j : ℕ, a j*Real.cos (2*(j : ℝ)*θ)) := by
  obtain ⟨a,C₀,hC₀,ha₀,ha,hs,hexp⟩ := xuCosine_expansion f hf
  obtain ⟨B,hB,hdec⟩ := xuCosine_smooth_coefficient_fourth f hf h0 h1
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  let C := 16*(4/Real.pi)*B+|a 0|+1
  refine ⟨a,C,by dsimp [C]; positivity,?_,hs,hexp⟩
  intro l
  by_cases hl : l=0
  · subst l
    simp only [Nat.cast_zero,zero_add,one_pow,div_one,C]; linarith [show 0 ≤ 16*(4/Real.pi)*B by positivity]
  have hl' : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
  have hlr : 1 ≤ (l : ℝ) := by exact_mod_cast hl'
  let c := fun j θ => Real.cos (2*(j : ℝ)*θ)
  have hsm : HasSum (fun j : ℕ => ∫ θ in (0 : ℝ)..b, (a j*c j θ)*c l θ)
      (∫ θ in (0 : ℝ)..b, f θ*c l θ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => |a j|)
    · intro j
      exact (show Continuous (fun θ => (a j*c j θ)*c l θ) by dsimp [c]; fun_prop).aestronglyMeasurable
    · intro j
      filter_upwards [] with θ _; simp only [Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ |a j| * 1 * 1 := by dsimp [c]; gcongr <;> apply Real.abs_cos_le_one
        _ = _ := by ring
    · exact Filter.Eventually.of_forall (fun θ _ => hs)
    · exact intervalIntegrable_const
    · filter_upwards [] with θ hθ
      have hθ' : θ ∈ Set.Icc 0 b := by
        rw [← Set.uIcc_of_le hb.le]; exact Set.uIoc_subset_uIcc hθ
      have hsum : Summable (fun j => a j*c j θ) := Summable.of_norm_bounded hs (fun j => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      have hh : HasSum (fun j => a j*c j θ) (f θ) := by
        rw [hexp θ hθ']; exact hsum.hasSum
      exact hh.mul_right (c l θ)
  have he (j : ℕ) : (∫ θ in (0 : ℝ)..b, (a j*c j θ)*c l θ) =
      a j*((Real.pi/4)*((if j=l then 1 else 0)+(if j+l=0 then 1 else 0))) := by
    dsimp [c]
    rw [show (fun θ : ℝ => a j*Real.cos (2*(j : ℝ)*θ)*Real.cos (2*(l : ℝ)*θ)) =
      fun θ => a j*(Real.cos (2*(j : ℝ)*θ)*Real.cos (2*(l : ℝ)*θ)) from funext (fun θ => mul_assoc _ _ _),
      intervalIntegral.integral_const_mul]
    have h := xuCos_half_product 0 j l
    rw [show (∫ θ in (0 : ℝ)..b, Real.cos (2*(j : ℝ)*θ)*Real.cos (2*(l : ℝ)*θ)) =
      _ by simpa only [b,Nat.cast_zero,zero_sub,neg_mul,Real.cos_neg] using h]
  simp_rw [he,show ∀ j : ℕ, j+l ≠ 0 from fun j => by omega,ite_false,add_zero] at hsm
  have hm := hsm.tsum_eq; rw [tsum_eq_single l] at hm
  · simp only [ite_true,mul_one] at hm
    have heq : a l = (4/Real.pi)*(∫ θ in (0 : ℝ)..b, f θ*c l θ) := by
      rw [← hm]; field_simp
    rw [heq,abs_mul,abs_of_pos (by positivity : 0 < 4/Real.pi)]
    have hdec' := hdec l hl'; change |∫ θ in (0 : ℝ)..b, f θ*c l θ| ≤ _ at hdec'
    calc
      _ ≤ (4/Real.pi)*(B/(l : ℝ)^4) := mul_le_mul_of_nonneg_left hdec' (by positivity)
      _ ≤ 16*(4/Real.pi)*B/((l : ℝ)+1)^4 := by
        have hpos : 0 < (l : ℝ) := by positivity
        have hpow : ((l : ℝ)+1)^4 ≤ 16*(l : ℝ)^4 := by
          calc
            _ ≤ (2*(l : ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
            _ = _ := by ring
        field_simp; nlinarith [mul_nonneg (show 0 ≤ (4/Real.pi)*B by positivity) (sub_nonneg.mpr hpow)]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [C]; linarith [abs_nonneg (a 0)]
  · intro j hj
    simp [hj]
private theorem xuSmooth_shift_sum (a M : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ k, |a k| ≤ C/((k : ℝ)+1)^4)
    (hs : Summable (fun k => |a k|))
    (i j : ℕ) (hij : i ≤ j)
    (hM : ∀ k, |M k| ≤ 2)
    (hM0 : ∀ k, 2*k < j-i → M k = 0)
    (h00 : M 0 = 0)
    (hsmall : ∀ k : ℕ, 1 ≤ k → 4*k ≤ i →
      |M k| ≤ 2304*(k : ℝ)^3/(i : ℝ)^3) :
    let m := (i : ℝ)+1
    |∑' k, a k*M k| ≤ (100000*C+64*(∑' k, |a k|))*(1+Real.log m)/(m*((j : ℝ)+2)^2) := by
  intro m; let d := j-i
  let D := 100000*C+64*(∑' k, |a k|)
  have hD0 : 0 ≤ ∑' k, |a k| := tsum_nonneg (fun _ => abs_nonneg _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hm0 : 0 < m := by linarith
  have hl : 0 ≤ Real.log m := Real.log_nonneg hm
  have hJ : (j : ℝ)+2 = m+(d : ℝ)+1 := by
    dsimp [m,d]; rw [Nat.cast_sub hij]
    ring
  let f := fun k => a k*M k
  have hf (k : ℕ) : |f k| ≤ 2*C/((k : ℝ)+1)^4 := by
    dsimp [f]; rw [abs_mul]
    refine (mul_le_mul (ha k) (hM k) (abs_nonneg _) (by positivity)).trans ?_
    ring_nf; exact le_rfl
  have hbase : |∑' k, f k| ≤ 2*(∑' k, |a k|) := by
    have hsa : Summable (fun k => |f k|) := Summable.of_norm_bounded (hs.mul_left 2) (fun k => by
      rw [Real.norm_eq_abs,abs_abs]; dsimp [f]
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hM k) (abs_nonneg _))
    calc
      _ ≤ ∑' k, |f k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) hsa
      _ ≤ ∑' k, 2*|a k| := hsa.tsum_le_tsum (fun k => by
        dsimp [f]; rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hM k) (abs_nonneg _)) (hs.mul_left 2)
      _ = _ := by rw [tsum_mul_left]
  change |∑' k, f k| ≤ D*(1+Real.log m)/(m*((j : ℝ)+2)^2)
  by_cases hfar : i+1 ≤ d
  · let J := (d+1)/2
    have hJ0 : 1 ≤ J := by dsimp [J]; omega
    have hJd : (d : ℝ) ≤ 2*(J : ℝ) := by
      exact_mod_cast (show d ≤ 2*J by dsimp [J]; omega)
    have hdm : m ≤ (d : ℝ) := by dsimp [m]; exact_mod_cast hfar
    have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le hm0 hdm
    have hsum0 : (∑ k ∈ Finset.range J, f k) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      dsimp [f]
      rw [hM0 k (by have hh := Finset.mem_range.mp hk; dsimp [J] at hh; dsimp [d] at hh ⊢; omega),mul_zero]
    have htail := (xuQuartic_tail f (2*C) (by positivity) hf J hJ0).2
    rw [hsum0,sub_zero] at htail; refine htail.trans ?_
    have hpow : ((j : ℝ)+2)^2 ≤ 9*(d : ℝ)^2 := by rw [hJ]; nlinarith
    have hpow' : (d : ℝ)^3 ≤ 8*(J : ℝ)^3 := by
      have h := pow_le_pow_left₀ hd0.le hJd 3; nlinarith
    have h1 : 2*C/(J : ℝ)^3 ≤ 16*C/(d : ℝ)^3 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left hpow' hC.le]
    refine h1.trans ?_; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have h2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 16*C*m by positivity)
    have h3 := mul_le_mul_of_nonneg_right hdm (show 0 ≤ 144*C*(d : ℝ)^2 by positivity)
    have hD' : 144*C ≤ D*(1+Real.log m) := by
      dsimp [D]; nlinarith [mul_nonneg hC.le hl,mul_nonneg hD0 hl]
    calc
      _ ≤ 144*C*m*(d : ℝ)^2 := by nlinarith only [h2]
      _ ≤ 144*C*(d : ℝ)^3 := by nlinarith only [h3]
      _ ≤ _ := mul_le_mul_of_nonneg_right hD' (by positivity)
  · have hd' : d ≤ i := by omega
    have hJm : (j : ℝ)+2 ≤ 2*m := by
      rw [hJ]; have h : (d : ℝ) ≤ i := by exact_mod_cast hd'
      dsimp [m]; linarith
    by_cases hi : i ≤ 1
    · have hm' : m ≤ 2 := by
        dsimp [m]; have h : (i : ℝ) ≤ 1 := by exact_mod_cast hi
        linarith
      have hpow : m*((j : ℝ)+2)^2 ≤ 32 := by nlinarith
      refine hbase.trans ?_; apply (le_div_iff₀ (by positivity)).2
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*(∑' k, |a k|) by positivity),
        mul_nonneg hD0 hl,mul_nonneg hC.le (show 0 ≤ 1+Real.log m by positivity)]
    · let J := i/4+1
      have hi' : 2 ≤ i := by omega
      have hi0 : 0 < (i : ℝ) := by positivity
      have hJ0 : 1 ≤ J := by dsimp [J]; omega
      have hJm' : m ≤ 4*(J : ℝ) := by dsimp [m]; exact_mod_cast (show i+1 ≤ 4*J by dsimp [J]; omega)
      have hJi : (J : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show J ≤ i+1 by dsimp [J]; omega)
      have hmi : m ≤ 2*(i : ℝ) := by
        dsimp [m]; have h : 2 ≤ (i : ℝ) := by exact_mod_cast hi'
        linarith
      have hpow : m^3 ≤ 8*(i : ℝ)^3 := by nlinarith [pow_le_pow_left₀ hm0.le hmi 3]
      have htail := (xuQuartic_tail f (2*C) (by positivity) hf J hJ0).2
      have hhead : |∑ k ∈ Finset.range J, f k| ≤ 18432*C*(1+Real.log m)/m^3 := by
        calc
          _ ≤ ∑ k ∈ Finset.range J, |f k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range J, (18432*C/m^3)*(1/((k : ℝ)+1)) := by
            apply Finset.sum_le_sum; intro k hk
            by_cases hk0 : k=0
            · subst k
              dsimp [f]; rw [h00,mul_zero,abs_zero]
              positivity
            · have hk' : 1 ≤ k := by omega
              have hk'' : 4*k ≤ i := by have h := Finset.mem_range.mp hk; dsimp [J] at h; omega
              dsimp [f]; rw [abs_mul]
              calc
                _ ≤ (C/((k : ℝ)+1)^4)*(2304*(k : ℝ)^3/(i : ℝ)^3) :=
                  mul_le_mul (ha k) (hsmall k hk' hk'') (abs_nonneg _) (by positivity)
                _ = (2304*C/(i : ℝ)^3)*((k : ℝ)^3/((k : ℝ)+1)^3)*(1/((k : ℝ)+1)) := by field_simp <;> ring
                _ ≤ (2304*C/(i : ℝ)^3)*1*(1/((k : ℝ)+1)) := by
                  have h : (k : ℝ)^3/((k : ℝ)+1)^3 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr; linarith)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
                _ ≤ _ := by
                  have hh : 2304*C/(i : ℝ)^3 ≤ 18432*C/m^3 := by
                    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
                    nlinarith [mul_le_mul_of_nonneg_left hpow hC.le]
                  rw [mul_one]; exact mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/((k : ℝ)+1))
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            have hsum : (∑ k ∈ Finset.range J, 1/((k : ℝ)+1)) ≤ 1+Real.log m := by
              change (∑ k ∈ Finset.range J, 1/((k : ℝ)+1)) ≤ _
              have hh : (∑ k ∈ Finset.range J, 1/((k : ℝ)+1)) = (harmonic J : ℝ) := by
                simp [harmonic]
              rw [hh]
              exact (harmonic_le_one_add_log J).trans (add_le_add_right (Real.log_le_log (by positivity) hJi) 1)
            convert mul_le_mul_of_nonneg_left hsum (show 0 ≤ 18432*C/m^3 by positivity) using 1 <;> ring
      have hpowJ : m^3 ≤ 64*(J : ℝ)^3 := by nlinarith [pow_le_pow_left₀ hm0.le hJm' 3]
      have ht : 2*C/(J : ℝ)^3 ≤ 128*C/m^3 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_left hpowJ hC.le]
      calc
        _ ≤ |(∑' k, f k)-∑ k ∈ Finset.range J, f k|+|∑ k ∈ Finset.range J, f k| := by
          simpa only [sub_add_cancel] using abs_add_le ((∑' k, f k)-∑ k ∈ Finset.range J, f k) (∑ k ∈ Finset.range J, f k)
        _ ≤ 128*C/m^3+18432*C*(1+Real.log m)/m^3 := add_le_add (htail.trans ht) hhead
        _ ≤ 18560*C*(1+Real.log m)/m^3 := by
          rw [show 18560*C*(1+Real.log m)/m^3=128*C/m^3+18432*C*(1+Real.log m)/m^3+128*(C/m^3)*Real.log m by ring]
          linarith [mul_nonneg (show 0 ≤ C/m^3 by positivity) hl]
        _ ≤ _ := by
          have hpow' : ((j : ℝ)+2)^2 ≤ 4*m^2 := by nlinarith
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          have h := mul_le_mul_of_nonneg_left hpow' (show 0 ≤ 18560*C*(1+Real.log m)*m by positivity)
          dsimp [D]
          nlinarith [mul_nonneg hD0 (show 0 ≤ (1+Real.log m)*m^3 by positivity),
            mul_nonneg hC.le (show 0 ≤ (1+Real.log m)*m^3 by positivity)]

open Polynomial in
private theorem xuTruncated_profile_shift_general (w : ℝ → ℝ) (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (hwm : Measurable w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (C K : ℝ) (hC : 0 < C) (hK : 1 ≤ K)
    (hdiag : ∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x/(Real.cosh t-x) ∂volume) ≤ C/t)
    (hdiag' : ∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x/(Real.cosh t+x) ∂volume) ≤ C/t)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, |a n-1/2| ≤ K/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ K/((n : ℝ)+1)^2)
    (had : ∀ n, |a (n+1)-a n| ≤ 2*K/((n : ℝ)+1)^3)
    (hbd : ∀ n, |b (n+1)-b n| ≤ 2*K/((n : ℝ)+1)^3) :
    let F := fun x : ℝ => Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))
    let M := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(S i).eval x*(S j).eval x*w x ∂volume
    ∃ D : ℝ, 0 < D ∧ ∀ i j : ℕ, i ≤ j →
      |M (i+1) (j+1)-M i j| ≤ D*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+2)^2) := by
  intro F M
  obtain ⟨hw',hw0',hd',hO',horth',hdiagT,hrec',href⟩ := xuReflected_normalized_general w hw hw0 S hd hO horth C hdiag' a b hrec
  let w' := fun x : ℝ => w (-x); let T := fun n => Polynomial.C ((-1 : ℝ)^n)*(S n).comp (-X)
  let K' : ℝ := 18000000*K^4*C+1
  have hK0 : 0 < K := by linarith
  have hK' : 0 < K' := by dsimp [K']; positivity
  refine ⟨80000*K',by positivity,?_⟩
  intro i j hij; let m := (i : ℝ)+1
  let d := (j : ℝ)-(i : ℝ)
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hm0 : 0 < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm
  have hd0 : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hij)
  let g := fun x => ((S (i+1)).eval x*(S (j+1)).eval x-(S i).eval x*(S j).eval x)*w x
  have hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuIntegrable_weighted (by fun_prop) hw
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hg0 : (∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume) = 0 := by
    dsimp [g]; simp_rw [sub_mul]
    rw [integral_sub (xuIntegrable_weighted (by fun_prop) hw) (xuIntegrable_weighted (by fun_prop) hw),horth,horth]
    simp
  let B := fun t => -(Real.sinh t^2/2)*
    ((∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t-x) ∂volume)+
     (∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t+x) ∂volume))
  have hmeas : Measurable B := by
    have h1 : StronglyMeasurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1-p.2)) :=
      (show Measurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1-p.2)) by fun_prop).stronglyMeasurable
    have h2 : StronglyMeasurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1+p.2)) :=
      (show Measurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1+p.2)) by fun_prop).stronglyMeasurable
    have h1' := (h1.integral_prod_right' (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))).measurable
    have h2' := (h2.integral_prod_right' (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))).measurable; dsimp [B]
    fun_prop
  have hB (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      |B t| ≤ K'*(t^2+t/m)*Real.exp (-d*t) ∧ (16 ≤ m*t → |B t| ≤ K'/(m^3*t)) := by
    let R := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t-x) ∂volume
    let R' := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t+x) ∂volume
    let R'' := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x*(T j).eval x*w' x/(Real.cosh t-x) ∂volume
    have hz : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht.ne'
    obtain ⟨hL,hT⟩ := xuPositive_resolvent_shift_general w hw hw0 S hd hO horth C K hC hK hdiag a b hrec ha0 ha hb had hbd i j hij t ht ht1
    obtain ⟨hL',hT'⟩ := xuPositive_resolvent_shift_general w' hw' hw0' T hd' hO' horth' C K hC hK hdiagT a (fun n => -b n) hrec' ha0 ha
      (fun n => by simpa only [abs_neg] using hb n) had (fun n => by rw [show -b (n+1)- -b n = -(b (n+1)-b n) by ring,abs_neg]; exact hbd n) i j hij t ht ht1
    have hreflect : |R'' (i+1) (j+1)-R'' i j| = |R' (i+1) (j+1)-R' i j| := by
      have h1 : R'' (i+1) (j+1) = (-1 : ℝ)^(i+1+(j+1))*R' (i+1) (j+1) := href t _ _
      have h2 : R'' i j = (-1 : ℝ)^(i+j)*R' i j := href t _ _; rw [h1,h2,show i+1+(j+1)=i+j+2 by omega,pow_add]
      norm_num; rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    change |R (i+1) (j+1)-R i j| ≤ _ at hL; change _ → |R (i+1) (j+1)-R i j| ≤ _ at hT
    change |R'' (i+1) (j+1)-R'' i j| ≤ _ at hL'; change _ → |R'' (i+1) (j+1)-R'' i j| ≤ _ at hT'
    rw [hreflect] at hL' hT'
    have hgminus : (∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t-x) ∂volume) = R (i+1) (j+1)-R i j := by
      dsimp [g,R]; simp_rw [sub_mul,sub_div]
      rw [integral_sub (xuResolvent_weighted_integrable (by fun_prop) hw _ hz) (xuResolvent_weighted_integrable (by fun_prop) hw _ hz)]
    have hgplus : (∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t+x) ∂volume) = R' (i+1) (j+1)-R' i j := by
      have hi (k l : ℕ) : IntegrableOn (fun x => (S k).eval x*(S l).eval x*w x/(Real.cosh t+x)) (Set.Ioo (-1 : ℝ) 1) volume :=
        xuResolvent_plus_integrable ((S k).continuous.mul (S l).continuous) hw _ hz
      dsimp [g,R']; simp_rw [sub_mul,sub_div]
      rw [integral_sub (hi _ _) (hi _ _)]
    have hsinh : Real.sinh t^2 ≤ 9*t^2 := by
      have h := xuSinh_bound t ht.le
      have hExp : Real.exp (2*t) ≤ 9 := by
        rw [show 2*t=t+t by ring,Real.exp_add]
        have he := (Real.exp_le_exp.mpr ht1).trans Real.exp_one_lt_three.le
        nlinarith [mul_le_mul he he (Real.exp_pos _).le (by norm_num : 0 ≤ (3 : ℝ))]
      nlinarith [mul_le_mul_of_nonneg_left hExp (sq_nonneg t)]
    dsimp [B]; rw [hgminus,hgplus,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ Real.sinh t^2/2)]
    have htriangle := abs_add_le (R (i+1) (j+1)-R i j) (R' (i+1) (j+1)-R' i j); constructor
    · calc
        _ ≤ (9*t^2/2)*(200*K*C*(t+1/m)/t*Real.exp (-t*d)+200*K*C*(t+1/m)/t*Real.exp (-t*d)) := by
          apply mul_le_mul (by linarith) (htriangle.trans (add_le_add hL hL')) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [show 9*t^2/2*(200*K*C*(t+1/m)/t*Real.exp (-t*d)+200*K*C*(t+1/m)/t*Real.exp (-t*d)) =
            1800*K*C*(t^2+t/m)*Real.exp (-d*t) by field_simp <;> ring]
          have hK4 : K ≤ K^4 := by
            calc
              K = K^1 := by ring
              _ ≤ K^4 := pow_le_pow_right₀ hK (by norm_num)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [K']
          nlinarith [mul_le_mul_of_nonneg_right hK4 hC.le, (show 0 ≤ K^4*C by positivity)]
    · intro htL
      calc
        _ ≤ (9*t^2/2)*(2000000*K^4*C/(m*t)^3+2000000*K^4*C/(m*t)^3) := by
          apply mul_le_mul (by linarith) (htriangle.trans (add_le_add (hT htL) (hT' htL))) (abs_nonneg _) (by positivity)
        _ = 18000000*K^4*C/(m^3*t) := by field_simp <;> ring
        _ ≤ _ := by dsimp [K']; gcongr <;> linarith
  have hBi : IntegrableOn B (Set.Ioo (0 : ℝ) 1) volume := by
    apply (show IntegrableOn (fun _ : ℝ => 2*K') (Set.Ioo 0 1) volume from integrable_const _).mono'
      hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; rw [Real.norm_eq_abs]
    have h1 := (hB t ht.1 ht.2.le).1
    have ht2 : t^2 ≤ 1 := by nlinarith [ht.1.le,ht.2.le]
    have ht3 : t/m ≤ 1 := (div_le_one hm0).2 (ht.2.le.trans hm)
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd0) ht.1.le)
    exact h1.trans (by calc
      _ ≤ K'*(1+1)*1 := by gcongr
      _ = _ := by ring)
  have hI := xuIntegrated_kernel_shift B hBi m d K' hm hd0 hK'.le
    (fun t ht => (hB t ht.1 ht.2.le).1) (fun t ht => (hB t ht.1 ht.2.le).2)
  have hrep : M (i+1) (j+1)-M i j = ∫ t in Set.Ioo (0 : ℝ) 1, B t ∂volume := by
    rw [← xuTruncated_sqrt_matrix g hg hgm hg0]; dsimp [M,g,F]
    rw [← integral_sub (xuIntegrable_weighted (by fun_prop) hw) (xuIntegrable_weighted (by fun_prop) hw)]
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  rw [hrep]; refine hI.trans ?_
  have hmd : m+d = (j : ℝ)+1 := by dsimp [m,d]; ring
  have hJ : (j : ℝ)+2 ≤ 2*(m+d) := by rw [hmd]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : ((j : ℝ)+2)^2 ≤ 4*(m+d)^2 := by nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 20000*K'*(1+Real.log m)*m by positivity)
  nlinarith


open Polynomial in
private theorem xuSmooth_profile_general_matrix (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) = if i=j then 1 else 0)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (K : ℝ) (hK : 1 ≤ K)
    (ha : ∀ n, |a (n+1)-a n| ≤ 2*K/((n:ℝ)+1)^3)
    (hb : ∀ n, |b (n+1)-b n| ≤ 2*K/((n:ℝ)+1)^3)
    (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f (Set.Icc 0 Real.pi))
    (h0 : deriv f 0 = 0) (h1 : deriv f Real.pi = 0) :
    let M (i j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, f (Real.arccos x)*(S i).eval x*(S j).eval x*w x ∂volume
    ∃ C : ℝ, 0 < C ∧
      (∀ i j, |M i j| ≤ C/(1+|(i:ℝ)-(j:ℝ)|)^2) ∧
      ∀ i j, i ≤ j → |M (i+1) (j+1)-M i j| ≤ C*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2) := by
  intro M
  have hK0 : 0 < K := by linarith
  let f₂ (x : ℝ) := f (2*x)
  have hf₂ : AnalyticOnNhd ℝ f₂ (Set.Icc 0 (Real.pi/2)) := by
    intro θ hθ
    exact (hf (2*θ) ⟨by linarith [hθ.1],by linarith [hθ.2]⟩).comp (analyticAt_const.mul analyticAt_id)
  have hder (x : ℝ) (hx : 2*x ∈ Set.Icc 0 Real.pi) : deriv f₂ x = deriv f (2*x)*2 := by
    simpa [f₂, Function.comp_def] using (((hf _ hx).differentiableAt.hasDerivAt).comp x ((hasDerivAt_id x).const_mul 2)).deriv
  have hf0 : deriv f₂ 0 = 0 := by rw [hder 0 (by simpa using Real.pi_pos.le)]; simp [h0]
  have hf1 : deriv f₂ (Real.pi/2) = 0 := by
    have hθ : 2*(Real.pi/2) ∈ Set.Icc 0 Real.pi := by
      rw [show 2*(Real.pi/2)=Real.pi by ring]
      exact ⟨Real.pi_pos.le,le_rfl⟩
    rw [hder _ hθ,show 2*(Real.pi/2)=Real.pi by ring,h1,zero_mul]
  obtain ⟨c,C,hC,hc,hs,hexp⟩ := xuCosine_smooth_expansion_fourth f₂ hf₂ hf0 hf1
  let T (k : ℕ) := Chebyshev.T ℝ (k : ℤ)
  let G (x : ℝ) := f (Real.arccos x)
  have hT (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : |(T k).eval x| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  have hExp (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : HasSum (fun k => c k*(T k).eval x) (G x) := by
    let θ := Real.arccos x
    have hθ : θ/2 ∈ Set.Icc 0 (Real.pi/2) := ⟨by dsimp [θ]; linarith [Real.arccos_nonneg x],by linarith [Real.arccos_le_pi x]⟩
    have hcos : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
    have he (k : ℕ) : (T k).eval x = Real.cos (2*(k:ℝ)*(θ/2)) := by
      rw [← hcos]
      dsimp [T]
      rw [Chebyshev.T_real_cos]; push_cast
      congr 1; ring
    have h := hexp (θ/2) hθ
    simp_rw [← he] at h
    dsimp [f₂] at h
    rw [show 2*(θ/2)=θ by ring] at h
    change HasSum (fun k => c k*(T k).eval x) (f θ)
    rw [h]
    exact (Summable.of_norm_bounded hs (fun k => by rw [Real.norm_eq_abs,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hT k x hx))).hasSum
  let L (k i j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (T k).eval x*(S i).eval x*(S j).eval x*w x ∂volume
  have hN (i : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x ∂volume) = 1 := by
    simpa [pow_two] using horth i i
  have hL (k i j : ℕ) : |L k i j| ≤ 1 := by
    have hg := xuCross_abs_norm (S i).eval (S j).eval w (S i).continuous (S j).continuous hw hw0 (hN i) (hN j)
    have h := xuBounded_cross_entry (fun x => (S i).eval x*(S j).eval x*w x) (T k).eval
      (xuIntegrable_weighted (by fun_prop) hw) (T k).continuous 1 (by norm_num) (hT k) hg
    convert h using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp [L]; ring)
  have hL0 (k i j : ℕ) (hk : i+k < j) : L k i j = 0 :=
    xuChebyshev_band w S (fun n => (hd n).1) hO k i j (Or.inl hk)
  have hseries (i j : ℕ) : HasSum (fun k => c k*L k i j) (M i j) := by
    let g := fun x => (S i).eval x*(S j).eval x*w x
    have hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuIntegrable_weighted (by fun_prop) hw
    have h := MeasureTheory.hasSum_integral_of_dominated_convergence
      (F := fun k x => c k*((T k).eval x*g x)) (f := fun x => G x*g x)
      (fun k x => |c k| * |g x|)
      (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (fun k => ((xuIntegrable_weighted (T k).continuous hg).const_mul (c k)).aestronglyMeasurable)
      (fun k => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; rw [Real.norm_eq_abs,abs_mul,abs_mul]
        have h := mul_le_mul_of_nonneg_right (hT k x hx) (abs_nonneg (g x))
        simpa only [one_mul] using mul_le_mul_of_nonneg_left h (abs_nonneg (c k)))
      (Filter.Eventually.of_forall (fun x => hs.mul_right _))
      (by simp_rw [tsum_mul_right]; exact hg.abs.const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          simpa only [mul_assoc] using (hExp x hx).mul_right (g x))
    have he (k : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, c k*((T k).eval x*g x) ∂volume) = c k*L k i j := by
      rw [integral_const_mul]; congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by dsimp [g,L]; ring)
    simp_rw [he] at h
    convert h using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp [M,G,g]; ring)
  let B := ∑' k, |c k|
  have hB : 0 ≤ B := tsum_nonneg (fun _ => abs_nonneg _)
  let E := 4*C+B+K*(100000*C+64*B)
  have hE : 0 < E := by dsimp [E]; positivity
  have hdec (i j : ℕ) (hij : i ≤ j) : |M i j| ≤ (4*C+B)/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
    rw [← (hseries i j).tsum_eq]
    by_cases h : i=j
    · subst j
      simp only [sub_self,abs_zero,add_zero,one_pow,div_one]
      have hsa : Summable (fun k => |c k*L k i i|) :=
        Summable.of_norm_bounded hs (fun k => by rw [Real.norm_eq_abs,abs_abs,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hL _ _ _))
      calc
        _ ≤ ∑' k, |c k*L k i i| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => c k*L k i i) hsa
        _ ≤ B := hsa.tsum_le_tsum (fun k => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hL _ _ _)) hs
        _ ≤ _ := by linarith
    · let d := j-i
      have hdn : 1 ≤ d := by dsimp [d]; omega
      have hz : (∑ k ∈ Finset.range d, c k*L k i j) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [hL0 k i j (by have hd := Finset.mem_range.mp hk; dsimp [d] at hd; omega),mul_zero]
      have ht := (xuQuartic_tail (fun k => c k*L k i j) C hC.le
        (fun k => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hL _ _ _)).trans (hc k)) d hdn).2
      rw [hz,sub_zero] at ht
      refine ht.trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),neg_sub,← Nat.cast_sub hij]
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast hdn
      have hpow : (1+(d:ℝ))^2 ≤ 4*(d:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (show 0 ≤ (d:ℝ)-1 by linarith)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left hpow hC.le,mul_nonneg hB (show 0 ≤ (d:ℝ)^3 by positivity)]
  refine ⟨E,hE,?_,?_⟩
  · intro i j
    have hsym : M i j = M j i := by dsimp [M]; apply integral_congr_ae; filter_upwards [] with x; ring
    have hh : |M i j| ≤ (4*C+B)/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
      rcases le_total i j with hij | hij
      · exact hdec i j hij
      · rw [hsym,abs_sub_comm]; exact hdec j i hij
    exact hh.trans (div_le_div_of_nonneg_right (by dsimp [E]; linarith [mul_nonneg hK0.le (show 0 ≤ 100000*C+64*B by positivity)]) (by positivity))
  · intro i j hij
    let Δ k := (L k (i+1) (j+1)-L k i j)/K
    have hs' := (hseries (i+1) (j+1)).sub (hseries i j)
    have hsum : HasSum (fun k => c k*Δ k) ((M (i+1) (j+1)-M i j)/K) := by
      convert hs'.div_const K using 1
      ext k; dsimp [Δ]; ring
    have hshift := xuSmooth_shift_sum c Δ C hC hc hs i j hij (fun k => by
      dsimp [Δ]; rw [abs_div,abs_of_pos hK0]
      apply (div_le_iff₀ hK0).2
      have hh := (abs_sub _ _).trans (add_le_add (hL k (i+1) (j+1)) (hL k i j))
      linarith) (fun k hk => by
      dsimp [Δ]; rw [hL0 k (i+1) (j+1) (by omega),hL0 k i j (by omega),sub_zero,zero_div])
      (by dsimp [Δ,L,T]; simp [Chebyshev.T_zero,horth])
      (fun k hk hki => by
        have h := xuChebyshev_shift_bound_general w hw hw0 S hd hO horth a b hrec K hK ha hb i j k
          (by omega) hij hk (by omega)
        change |L k (i+1) (j+1)-L k i j| ≤ _ at h
        dsimp [Δ]; rw [abs_div,abs_of_pos hK0]
        apply (div_le_iff₀ hK0).2
        apply h.trans
        calc
          _ = 288*((k:ℝ)^3/(i:ℝ)^3)*K := by ring
          _ ≤ 2304*((k:ℝ)^3/(i:ℝ)^3)*K := by gcongr <;> norm_num
          _ = _ := by ring)
    rw [hsum.tsum_eq,abs_div,abs_of_pos hK0] at hshift
    have hh := (div_le_iff₀ hK0).mp hshift
    apply hh.trans
    dsimp [E,B]
    have hcoeff : K*(100000*C+64*(∑' k, |c k|)) ≤ 4*C+(∑' k, |c k|)+K*(100000*C+64*(∑' k, |c k|)) := by linarith

    calc
      _ = (K*(100000*C+64*(∑' k, |c k|)))*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2) := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right hcoeff
        have hlog := Real.log_nonneg (show (1:ℝ) ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
        linarith

open Polynomial in
private theorem xuTruncated_profile_entry_general (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (hwm : Measurable w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) = if i=j then 1 else 0)
    (C : ℝ) (hC : 0 < C)
    (hdiag : ∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x/(Real.cosh t-x) ∂volume) ≤ C/t)
    (hdiag' : ∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x/(Real.cosh t+x) ∂volume) ≤ C/t)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x) :
    let F := fun x : ℝ => Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))
    let M (i j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(S i).eval x*(S j).eval x*w x ∂volume
    ∃ D : ℝ, 0 < D ∧ ∀ i j, |M i j| ≤ D/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
  intro F M
  obtain ⟨hw',hw0',hd',hO',horth',hdiagT,hrec',href⟩ := xuReflected_normalized_general w hw hw0 S hd hO horth C hdiag' a b hrec
  let w' := fun x : ℝ => w (-x)
  let T := fun n => Polynomial.C ((-1:ℝ)^n)*(S n).comp (-X)
  have hF : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨E,hE⟩ := isCompact_Icc.bddAbove_image hF.abs.continuousOn
  have hE' (x : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1) : |F x| ≤ E := hE ⟨x,Set.Ioo_subset_Icc_self hx,rfl⟩
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE' 0 (by norm_num))
  let D := E+360000*C
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  have hsym (i j : ℕ) : M i j = M j i := by
    dsimp [M]; apply integral_congr_ae; filter_upwards [] with x; ring
  have hN (i : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x ∂volume) = 1 := by
    simpa [pow_two] using horth i i
  have hbound (i j : ℕ) (hij : i ≤ j) : |M i j| ≤ D/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
    by_cases heq : i=j
    · subst j
      have h := xuBounded_cross_entry (fun x => (S i).eval x*(S i).eval x*w x) F
        (xuIntegrable_weighted (by fun_prop) hw) hF E hE0 hE'
        (xuCross_abs_norm _ _ _ (S i).continuous (S i).continuous hw hw0 (hN i) (hN i))
      simpa [M,sub_self,abs_zero,D,mul_assoc] using h.trans (by linarith : E ≤ D)
    · let g (x : ℝ) := (S i).eval x*(S j).eval x*w x
      have hg : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume := xuIntegrable_weighted (by fun_prop) hw
      have hgm : Measurable g := by dsimp [g]; fun_prop
      have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume) = 0 := by simpa [g,heq] using horth i j
      let B (t : ℝ) := -(Real.sinh t^2/2)*
        ((∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t-x) ∂volume)+
          (∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t+x) ∂volume))
      let d := (j:ℝ)-(i:ℝ)
      have hd0 : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hij)
      have hmeas : Measurable B := by
        have h₁ : StronglyMeasurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1-p.2)) :=
          (show Measurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1-p.2)) by fun_prop).stronglyMeasurable
        have h₂ : StronglyMeasurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1+p.2)) :=
          (show Measurable (fun p : ℝ×ℝ => g p.2/(Real.cosh p.1+p.2)) by fun_prop).stronglyMeasurable
        have h₁' := (h₁.integral_prod_right' (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))).measurable
        have h₂' := (h₂.integral_prod_right' (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))).measurable
        dsimp [B]; fun_prop
      have hB (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : |B t| ≤ 18*C*t*Real.exp (-d*t) := by
        have hR := xuResolvent_offdiag w hw hw0 S hd hO t C ht hC.le (fun n => hdiag t n ht) i j hij
        have hR' := xuResolvent_offdiag w' hw' hw0' T hd' hO' t C ht hC.le (fun n => hdiagT t n ht) i j hij
        rw [href t i j,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hR'
        have hsinh : Real.sinh t^2 ≤ 9*t^2 := by
          have h := xuSinh_bound t ht.le
          have hExp : Real.exp (2*t) ≤ 9 := by
            rw [show 2*t=t+t by ring,Real.exp_add]
            have he := (Real.exp_le_exp.mpr ht1).trans Real.exp_one_lt_three.le
            nlinarith [mul_le_mul he he (Real.exp_pos _).le (by norm_num : 0 ≤ (3 : ℝ))]
          nlinarith [mul_le_mul_of_nonneg_left hExp (sq_nonneg t)]
        dsimp [B]; rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ Real.sinh t^2/2)]
        calc
          _ ≤ (9*t^2/2)*(2*C/t*Real.exp (-t*d)+2*C/t*Real.exp (-t*d)) := by
            apply mul_le_mul (by linarith) ((abs_add_le _ _).trans (add_le_add hR hR')) (abs_nonneg _) (by positivity)
          _ = _ := by field_simp [ht.ne']; ring
      have hi : IntegrableOn B (Set.Ioo (0:ℝ) 1) volume := by
        apply (show IntegrableOn (fun _ : ℝ => 18*C) (Set.Ioo 0 1) volume from integrable_const _).mono' hmeas.aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs]
        have hExp : Real.exp (-d*t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd0) ht.1.le)
        exact (hB t ht.1 ht.2.le).trans (by calc
          _ ≤ 18*C*1*1 := by gcongr <;> exact ht.2.le
          _ = _ := by ring)
      have hI := xuIntegrated_kernel_shift B hi 1 d (18*C) (by norm_num) hd0 (by positivity)
        (fun t ht => (hB t ht.1 ht.2.le).trans (by gcongr <;> nlinarith [sq_nonneg t]))
        (fun t ht h => by exfalso; linarith [ht.2])
      have hrep : M i j = ∫ t in Set.Ioo (0:ℝ) 1, B t ∂volume := by
        rw [← xuTruncated_sqrt_matrix g hg hgm hz]
        dsimp [M,g,F]
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      rw [hrep,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),neg_sub]
      norm_num at hI
      apply hI.trans
      dsimp [d,D]
      gcongr <;> linarith
  intro i j
  rcases le_total i j with hij | hij
  · exact hbound i j hij
  · rw [hsym i j,abs_sub_comm]
    exact hbound j i hij

private theorem xuArctan_analytic (x : ℝ) : AnalyticAt ℝ Real.arctan x := by
  let y := Real.arctan x; have hc : Real.cos y ≠ 0 := (Real.cos_arctan_pos x).ne'
  have ht : AnalyticAt ℝ Real.tan y := by
    rw [show Real.tan = (fun t : ℝ => Real.sin t/Real.cos t) from funext Real.tan_eq_sin_div_cos]
    exact Real.analyticAt_sin.div Real.analyticAt_cos hc
  have hd : deriv Real.tan y ≠ 0 := by
    rw [(Real.hasDerivAt_tan hc).deriv]; positivity
  have he : (fun t : ℝ => t) =ᶠ[nhds y] Real.arctan ∘ Real.tan := by
    filter_upwards [Ioo_mem_nhds (Real.neg_pi_div_two_lt_arctan x) (Real.arctan_lt_pi_div_two x)] with t ht
    exact (Real.arctan_tan ht.1 ht.2).symm
  have h : AnalyticAt ℝ (Real.arctan ∘ Real.tan) y :=
    (show AnalyticAt ℝ (fun t : ℝ => t) y from analyticAt_id).congr he
  have h' := (analyticAt_comp_iff_of_deriv_ne_zero ht hd).1 h; rw [show Real.tan y=x from Real.tan_arctan x] at h'
  exact h'

private theorem xuAngular_correction_general (W : ℝ → ℝ) (hW : XuAnalytic W) :
    let A := (deriv W 0-deriv W Real.pi)/Real.pi
    let B := (deriv W 0+deriv W Real.pi)/Real.pi
    let G := fun θ : ℝ => Real.sin θ*(Real.pi/2-Real.arctan (Real.sin θ/Real.sinh 1))
    let f := fun θ : ℝ => W θ-A*G θ-B*(Real.cos θ*G θ)
    let F := fun x : ℝ => Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))
    AnalyticOnNhd ℝ f (Set.Icc 0 Real.pi) ∧ deriv f 0 = 0 ∧ deriv f Real.pi = 0 ∧
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, W (Real.arccos x) = f (Real.arccos x)+A*F x+B*(x*F x) := by
  intro A B G f F
  have hg (θ : ℝ) : AnalyticAt ℝ G θ :=
    Real.analyticAt_sin.mul (analyticAt_const.sub ((xuArctan_analytic _).comp
      (Real.analyticAt_sin.div analyticAt_const (Real.sinh_pos_iff.mpr (by norm_num)).ne')))
  have hd (θ : ℝ) : HasDerivAt G
      (Real.cos θ*(Real.pi/2-Real.arctan (Real.sin θ/Real.sinh 1)) +
        Real.sin θ*(0-(1/(1+(Real.sin θ/Real.sinh 1)^2)*(Real.cos θ/Real.sinh 1)))) θ := by
    convert (Real.hasDerivAt_sin θ).mul ((hasDerivAt_const θ (Real.pi/2)).sub
      ((Real.hasDerivAt_arctan _).comp θ ((Real.hasDerivAt_sin θ).div_const (Real.sinh 1)))) using 1 <;> rfl
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G Real.pi = 0 := by simp [G]
  have hD0 : deriv G 0 = Real.pi/2 := by rw [(hd 0).deriv]; simp
  have hD1 : deriv G Real.pi = -(Real.pi/2) := by rw [(hd Real.pi).deriv]; simp
  have hf' (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) : HasDerivAt f
      (deriv W θ-A*deriv G θ-B*((-Real.sin θ)*G θ+Real.cos θ*deriv G θ)) θ := by
    exact (((hW θ hθ).differentiableAt.hasDerivAt).sub ((hg θ).differentiableAt.hasDerivAt.const_mul A)).sub
      (((Real.hasDerivAt_cos θ).mul (hg θ).differentiableAt.hasDerivAt).const_mul B)
  refine ⟨fun θ hθ => ((hW θ hθ).sub (analyticAt_const.mul (hg θ))).sub
      (analyticAt_const.mul (Real.analyticAt_cos.mul (hg θ))),?_,?_,?_⟩
  · rw [(hf' 0 ⟨le_rfl,Real.pi_pos.le⟩).deriv,hD0,hG0]
    simp only [Real.sin_zero,Real.cos_zero,neg_zero,zero_mul,zero_add,one_mul]
    dsimp [A,B]; field_simp [Real.pi_ne_zero]; ring
  · rw [(hf' Real.pi ⟨Real.pi_pos.le,le_rfl⟩).deriv,hD1,hG1]
    simp only [Real.sin_pi,Real.cos_pi,neg_zero,zero_mul,zero_add]
    dsimp [A,B]; field_simp [Real.pi_ne_zero]; ring
  · intro x hx
    have hcos := Real.cos_arccos hx.1.le hx.2.le
    have hsin : Real.sin (Real.arccos x) = Real.sqrt (1-x^2) := by
      rw [Real.sin_eq_sqrt_one_sub_cos_sq (Real.arccos_nonneg x) (Real.arccos_le_pi x),hcos]
    dsimp [f,G,F]
    rw [hsin,hcos]
    ring

private theorem xuNeighbor_matrix_bounds (L N : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (hLsym : ∀ i j, L i j = L j i) (hNsym : ∀ i j, N i j = N j i)
    (C K : ℝ) (hC : 0 < C) (hK : 0 < K)
    (hdec : ∀ i j, |L i j| ≤ C/(1+|(i:ℝ)-(j:ℝ)|)^2)
    (hshift : ∀ i j, i ≤ j → |L (i+1) (j+1)-L i j| ≤
      C*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2))
    (ha : ∀ n, |a n| ≤ K) (hb : ∀ n, |b n| ≤ K)
    (had : ∀ n, |a (n+1)-a n| ≤ K/((n:ℝ)+1)^3)
    (hbd : ∀ n, |b (n+1)-b n| ≤ K/((n:ℝ)+1)^3)
    (hrec : ∀ i j, N i j = a j*L i (j-1)+b j*L i j+a (j+1)*L i (j+1)) :
    ∃ D : ℝ, 0 < D ∧ (∀ i j, |N i j| ≤ D/(1+|(i:ℝ)-(j:ℝ)|)^2) ∧
      ∀ i j, i ≤ j → |N (i+1) (j+1)-N i j| ≤
        D*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2) := by
  have hbase (i j : ℕ) : |L i j| ≤ C :=
    (hdec i j).trans (div_le_self hC.le (by nlinarith [abs_nonneg ((i:ℝ)-(j:ℝ))]))
  have hn (i j l : ℕ) (hj : j ≤ l+1) (hl : l ≤ j+1) :
      |L i l| ≤ 4*C/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
    have h1 : |(i:ℝ)-(j:ℝ)| ≤ |(i:ℝ)-(l:ℝ)|+1 := by
      have hj' : (j:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hj
      have hl' : (l:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hl
      have h2 : |(l:ℝ)-(j:ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      calc
        _ = |((i:ℝ)-(l:ℝ))+((l:ℝ)-(j:ℝ))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (le_refl _) h2)
    refine (hdec i l).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have h2 : (1+|(i:ℝ)-(j:ℝ)|)^2 ≤ 4*(1+|(i:ℝ)-(l:ℝ)|)^2 := by
      have h3 : 1+|(i:ℝ)-(j:ℝ)| ≤ 2*(1+|(i:ℝ)-(l:ℝ)|) := by linarith [abs_nonneg ((i:ℝ)-(l:ℝ))]
      nlinarith [pow_le_pow_left₀ (show 0 ≤ 1+|(i:ℝ)-(j:ℝ)| by positivity) h3 2]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have hNdec (i j : ℕ) : |N i j| ≤ 12*K*C/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
    rw [hrec]

    have h1 := mul_le_mul (ha j) (hn i j (j-1) (by omega) (by omega)) (abs_nonneg _) hK.le
    have h2 := mul_le_mul (hb j) (hn i j j (by omega) (by omega)) (abs_nonneg _) hK.le
    have h3 := mul_le_mul (ha (j+1)) (hn i j (j+1) (by omega) (by omega)) (abs_nonneg _) hK.le
    calc
      _ ≤ |a j*L i (j-1)|+|b j*L i j|+|a (j+1)*L i (j+1)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ K*(4*C/(1+|(i:ℝ)-(j:ℝ)|)^2)+K*(4*C/(1+|(i:ℝ)-(j:ℝ)|)^2)+K*(4*C/(1+|(i:ℝ)-(j:ℝ)|)^2) := by
        simp only [abs_mul]
        exact add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  let rate (i j : ℕ) := (1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2)
  have hrate (i j : ℕ) : 0 < rate i j := by
    dsimp [rate]
    have := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
    positivity
  have hsh (i j l : ℕ) (hij : i ≤ j) (hj : j ≤ l+1) (hl : l ≤ j+1) :
      |L (i+1) (l+1)-L i l| ≤ 8*C*rate i j := by
    let u := min i l
    let v := max i l
    have he : |L (i+1) (l+1)-L i l| = |L (u+1) (v+1)-L u v| := by
      rcases le_total i l with h | h
      · simp [u,v,min_eq_left h,max_eq_right h]
      · simp only [u,v,min_eq_right h,max_eq_left h]
        rw [hLsym (l+1) (i+1),hLsym l i]
    have hu : u ≤ i := min_le_left _ _
    have hu' : i+1 ≤ 2*(u+1) := by dsimp [u]; omega
    have hv : j+2 ≤ 2*(v+2) := by dsimp [v]; omega
    have huR : (u:ℝ)+1 ≤ (i:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hu 1
    have huR' : (i:ℝ)+1 ≤ 2*((u:ℝ)+1) := by exact_mod_cast hu'
    have hvR : (j:ℝ)+2 ≤ 2*((v:ℝ)+2) := by exact_mod_cast hv
    have hlog := Real.log_le_log (show 0 < (u:ℝ)+1 by positivity) huR
    have hlog0 := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
    rw [he]
    apply (hshift u v (min_le_max)).trans
    dsimp [rate]
    calc
      _ ≤ C*(1+Real.log ((i:ℝ)+1))/(((u:ℝ)+1)*((v:ℝ)+2)^2) := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul huR' (pow_le_pow_left₀ (show 0 ≤ (j:ℝ)+2 by positivity) hvR 2) (by positivity) (by positivity)
        rw [show 8*C*((1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2)) =
          (8*C*(1+Real.log ((i:ℝ)+1)))/(((i:ℝ)+1)*((j:ℝ)+2)^2) by ring]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        convert mul_le_mul_of_nonneg_left hh (show 0 ≤ C*(1+Real.log ((i:ℝ)+1)) by positivity) using 1 <;> ring
  have hprod (i j l : ℕ) (hij : i ≤ j) (hj : j ≤ l+1) (hl : l ≤ j+1)
      (s t : ℝ) (hs : |s| ≤ K) (hst : |s-t| ≤ K/((j:ℝ)+1)^3) :
      |s*L (i+1) (l+1)-t*L i l| ≤ 12*K*C*rate i j := by
    have hlog := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
    have hI : (i:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hJ : (j:ℝ)+2 ≤ 2*((j:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hsmall : K/((j:ℝ)+1)^3 ≤ 4*K*rate i j := by
      dsimp [rate]
      rw [show 4*K*((1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2)) =
        (4*K*(1+Real.log ((i:ℝ)+1)))/(((i:ℝ)+1)*((j:ℝ)+2)^2) by ring]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have h := mul_le_mul hI (pow_le_pow_left₀ (show 0 ≤ (j:ℝ)+2 by positivity) hJ 2) (by positivity) (by positivity)
      have h' : 4*K*((j:ℝ)+1)^3 ≤ 4*K*(1+Real.log ((i:ℝ)+1))*((j:ℝ)+1)^3 := by
        have hh : 1 ≤ 1+Real.log ((i:ℝ)+1) := by linarith
        calc
          _ = (4*K*((j:ℝ)+1)^3)*1 := by ring
          _ ≤ (4*K*((j:ℝ)+1)^3)*(1+Real.log ((i:ℝ)+1)) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by ring
      have hh : K*(((i:ℝ)+1)*((j:ℝ)+2)^2) ≤ 4*K*((j:ℝ)+1)^3 := by
        convert mul_le_mul_of_nonneg_left h hK.le using 1 <;> ring
      exact hh.trans h'
    calc
      _ = |s*(L (i+1) (l+1)-L i l)+(s-t)*L i l| := by congr 1; ring
      _ ≤ |s*(L (i+1) (l+1)-L i l)|+|(s-t)*L i l| := abs_add_le _ _
      _ ≤ K*(8*C*rate i j)+(4*K*rate i j)*C := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hs (hsh i j l hij hj hl) (abs_nonneg _) hK.le)
          (mul_le_mul (hst.trans hsmall) (hbase i l) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  refine ⟨200*K*C,by positivity,?_,?_⟩
  · intro i j
    exact (hNdec i j).trans (by gcongr <;> linarith)
  · intro i j hij
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      have h := (abs_sub _ _).trans (add_le_add (hNdec 1 1) (hNdec 0 0))
      norm_num [rate] at h ⊢
      nlinarith
    | succ j =>
      have h1 := hprod i (j+1) j hij (by omega) (by omega) (a (j+2)) (a (j+1)) (ha _) (had (j+1))
      have h2 := hprod i (j+1) (j+1) hij (by omega) (by omega) (b (j+2)) (b (j+1)) (hb _) (hbd (j+1))
      have h3 := hprod i (j+1) (j+2) hij (by omega) (by omega) (a (j+3)) (a (j+2)) (ha _) (by
        apply (had (j+2)).trans
        push_cast
        gcongr <;> linarith)
      rw [hrec (i+1) (j+1+1),hrec i (j+1)]
      simp only [Nat.add_sub_cancel]
      change |a (j+2)*L (i+1) (j+1)+b (j+2)*L (i+1) (j+2)+a (j+3)*L (i+1) (j+3)-
        (a (j+1)*L i j+b (j+1)*L i (j+1)+a (j+2)*L i (j+2))| ≤ _
      rw [show a (j+2)*L (i+1) (j+1)+b (j+2)*L (i+1) (j+2)+a (j+3)*L (i+1) (j+3)-
        (a (j+1)*L i j+b (j+1)*L i (j+1)+a (j+2)*L i (j+2)) =
        (a (j+2)*L (i+1) (j+1)-a (j+1)*L i j)+(b (j+2)*L (i+1) (j+2)-b (j+1)*L i (j+1))+
        (a (j+3)*L (i+1) (j+3)-a (j+2)*L i (j+2)) by ring]
      have h := (abs_add_le
        (a (j+2)*L (i+1) (j+1)-a (j+1)*L i j + (b (j+2)*L (i+1) (j+2)-b (j+1)*L i (j+1)))
        (a (j+3)*L (i+1) (j+3)-a (j+2)*L i (j+2))).trans
        (add_le_add (abs_add_le _ _) (le_refl _))
      have hr := hrate i (j+1)
      rw [mul_div_assoc]
      change _ ≤ 200*K*C*rate i (j+1)
      nlinarith [h,h1,h2,h3, mul_nonneg (show 0 ≤ K*C by positivity) hr.le]

open Polynomial in
private theorem xuAngular_matrix_general (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume) (hwm : Measurable w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) = if i=j then 1 else 0)
    (C K : ℝ) (hC : 0 < C) (hK : 1 ≤ K)
    (hdiag : ∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x/(Real.cosh t-x) ∂volume) ≤ C/t)
    (hdiag' : ∀ t i, 0 < t → (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x/(Real.cosh t+x) ∂volume) ≤ C/t)
    (a b : ℕ → ℝ) (ha0 : a 0 = 0)
    (hrec : ∀ n x, x*(S n).eval x = a n*(S (n-1)).eval x+b n*(S n).eval x+a (n+1)*(S (n+1)).eval x)
    (hap : ∀ n, 0 ≤ a n)
    (ha : ∀ n, |a (n+1)-1/2| ≤ K/((n:ℝ)+1)^2)
    (hb : ∀ n, |b (n+1)| ≤ K/((n:ℝ)+1)^2)
    (had : ∀ n, |a (n+2)-a (n+1)| ≤ 2*K/((n:ℝ)+1)^3)
    (hbd : ∀ n, |b (n+2)-b (n+1)| ≤ 2*K/((n:ℝ)+1)^3)
    (W : ℝ → ℝ) (hW : XuAnalytic W) :
    let M (i j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, W (Real.arccos x)*(S i).eval x*(S j).eval x*w x ∂volume
    ∃ D : ℝ, 0 < D ∧ (∀ i j, |M i j| ≤ D/(1+|(i:ℝ)-(j:ℝ)|)^2) ∧
      ∀ i j, i ≤ j → |M (i+1) (j+1)-M i j| ≤ D*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2) := by
  intro M
  let A := (deriv W 0-deriv W Real.pi)/Real.pi
  let B := (deriv W 0+deriv W Real.pi)/Real.pi
  let G (θ : ℝ) := Real.sin θ*(Real.pi/2-Real.arctan (Real.sin θ/Real.sinh 1))
  let f (θ : ℝ) := W θ-A*G θ-B*(Real.cos θ*G θ)
  let F (x : ℝ) := Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))
  let T (g : ℝ → ℝ) (i j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, g x*(S i).eval x*(S j).eval x*w x ∂volume
  let L := T F
  let N := T (fun x => x*F x)
  let R := T (fun x => f (Real.arccos x))
  have hK0 : 0 < K := by linarith
  have hF : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨hf,hf0,hf1,hrep⟩ := xuAngular_correction_general W hW
  change AnalyticOnNhd ℝ f (Set.Icc 0 Real.pi) at hf
  have hR : Continuous (fun x : ℝ => f (Real.arccos x)) :=
    hf.continuousOn.comp_continuous Real.continuous_arccos (fun x => ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩)
  have hO := xuOrthonormal_lower hw S hd horth
  have hrec' (n : ℕ) (x : ℝ) : x*(S (n+1)).eval x =
      a (n+1)*(S n).eval x+b (n+1)*(S (n+1)).eval x+a (n+2)*(S (n+2)).eval x := by
    simpa using hrec (n+1) x
  obtain ⟨D₁,hD₁,hdec₁⟩ := xuTruncated_profile_entry_general w hw hwm hw0 S (fun n => (hd n).1) hO horth C hC
    hdiag hdiag' (fun n => a (n+1)) (fun n => b (n+1)) hrec'
  obtain ⟨D₂,hD₂,hshift₂⟩ := xuTruncated_profile_shift_general w hw hwm hw0 S (fun n => (hd n).1) hO horth C K hC hK
    hdiag hdiag' (fun n => a (n+1)) (fun n => b (n+1)) hrec' (fun n => hap (n+1)) ha hb had hbd
  obtain ⟨D₃,hD₃,hdec₃,hshift₃⟩ := xuSmooth_profile_general_matrix w hw hw0 S hd hO horth
    (fun n => a (n+1)) (fun n => b (n+1)) hrec' K hK had hbd f hf hf0 hf1
  let E := D₁+D₂
  have hE : 0 < E := by dsimp [E]; linarith
  have hLdec (i j : ℕ) : |L i j| ≤ E/(1+|(i:ℝ)-(j:ℝ)|)^2 :=
    (hdec₁ i j).trans (by dsimp [E]; gcongr; linarith)
  have hLshift (i j : ℕ) (hij : i ≤ j) : |L (i+1) (j+1)-L i j| ≤
      E*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2) := by
    have hl := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
    exact (hshift₂ i j hij).trans (by dsimp [E]; gcongr; linarith)
  have hsym (g : ℝ → ℝ) (i j : ℕ) : T g i j = T g j i := by
    dsimp [T]; apply integral_congr_ae; filter_upwards [] with x; ring
  have hadd (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) (i j : ℕ) :
      T (fun x => g x+h x) i j = T g i j+T h i j := by
    dsimp [T]
    simp_rw [add_mul]
    rw [integral_add (xuIntegrable_weighted (by fun_prop) hw) (xuIntegrable_weighted (by fun_prop) hw)]
  have hmul (r : ℝ) (g : ℝ → ℝ) (i j : ℕ) :
      T (fun x => r*g x) i j = r*T g i j := by
    dsimp [T]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  have hNrec (i j : ℕ) : N i j = a j*L i (j-1)+b j*L i j+a (j+1)*L i (j+1) := by
    have hInt (k : ℕ) (v : ℝ) : IntegrableOn (fun x => v*(F x*(S i).eval x*(S k).eval x*w x)) (Set.Ioo (-1:ℝ) 1) volume :=
      (xuIntegrable_weighted (by fun_prop) hw).const_mul v
    calc
      N i j = ∫ x in Set.Ioo (-1:ℝ) 1,
        a j*(F x*(S i).eval x*(S (j-1)).eval x*w x)+
        b j*(F x*(S i).eval x*(S j).eval x*w x)+
        a (j+1)*(F x*(S i).eval x*(S (j+1)).eval x*w x) ∂volume := by
          dsimp [N,T]
          apply integral_congr_ae
          filter_upwards [] with x
          calc
            _ = F x*(S i).eval x*(x*(S j).eval x)*w x := by ring
            _ = _ := by rw [hrec]; ring
      _ = _ := by
        have h₁ : (∫ x in Set.Ioo (-1:ℝ) 1,
          a j*(F x*(S i).eval x*(S (j-1)).eval x*w x)+
          b j*(F x*(S i).eval x*(S j).eval x*w x)+
          a (j+1)*(F x*(S i).eval x*(S (j+1)).eval x*w x) ∂volume) =
          (∫ x in Set.Ioo (-1:ℝ) 1,
          a j*(F x*(S i).eval x*(S (j-1)).eval x*w x)+
          b j*(F x*(S i).eval x*(S j).eval x*w x) ∂volume)+
          (∫ x in Set.Ioo (-1:ℝ) 1, a (j+1)*(F x*(S i).eval x*(S (j+1)).eval x*w x) ∂volume) :=
          integral_add ((hInt (j-1) (a j)).add (hInt j (b j))) (hInt (j+1) (a (j+1)))
        have h₂ : (∫ x in Set.Ioo (-1:ℝ) 1,
          a j*(F x*(S i).eval x*(S (j-1)).eval x*w x)+
          b j*(F x*(S i).eval x*(S j).eval x*w x) ∂volume) =
          (∫ x in Set.Ioo (-1:ℝ) 1, a j*(F x*(S i).eval x*(S (j-1)).eval x*w x) ∂volume)+
          (∫ x in Set.Ioo (-1:ℝ) 1, b j*(F x*(S i).eval x*(S j).eval x*w x) ∂volume) :=
          integral_add (hInt (j-1) (a j)) (hInt j (b j))
        rw [h₁,h₂]
        simp only [integral_const_mul,L,T]
  let K' := 16*K+|a 1|+|b 0|+|b 1-b 0|+1
  have hK' : 0 < K' := by dsimp [K']; positivity
  have hK16 : 16*K ≤ K' := by dsimp [K']; linarith [abs_nonneg (a 1),abs_nonneg (b 0),abs_nonneg (b 1-b 0)]
  have hA' (n : ℕ) : |a n| ≤ K' := by
    cases n with
    | zero => rw [ha0,abs_zero]; exact hK'.le
    | succ n =>
      have hh := (abs_add_le (a (n+1)-1/2) (1/2)).trans (add_le_add (ha n) (le_refl _))
      rw [show a (n+1)-1/2+1/2=a (n+1) by ring] at hh
      norm_num at hh
      have h := div_le_self (show 0 ≤ K by linarith) (show 1 ≤ ((n:ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  have hB' (n : ℕ) : |b n| ≤ K' := by
    cases n with
    | zero => dsimp [K']; linarith [abs_nonneg (a 1),abs_nonneg (b 1-b 0)]
    | succ n =>
      have h := (hb n).trans (div_le_self (show 0 ≤ K by linarith) (show 1 ≤ ((n:ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
      linarith
  have hdA (n : ℕ) : |a (n+1)-a n| ≤ K'/((n:ℝ)+1)^3 := by
    cases n with
    | zero =>
      simp [ha0,K']; linarith [abs_nonneg (b 0),abs_nonneg (b 1-b 0)]
    | succ n =>
      refine (had n).trans ?_
      push_cast
      have h : ((n:ℝ)+1+1)^3 ≤ 8*((n:ℝ)+1)^3 := by
        have hh : (n:ℝ)+1+1 ≤ 2*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1+1 by positivity) hh 3]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*K by positivity),mul_le_mul_of_nonneg_right hK16 (show 0 ≤ ((n:ℝ)+1)^3 by positivity)]
  have hdB (n : ℕ) : |b (n+1)-b n| ≤ K'/((n:ℝ)+1)^3 := by
    cases n with
    | zero =>
      simp [K']; linarith [abs_nonneg (a 1),abs_nonneg (b 0)]
    | succ n =>
      refine (hbd n).trans ?_
      push_cast
      have h : ((n:ℝ)+1+1)^3 ≤ 8*((n:ℝ)+1)^3 := by
        have hh : (n:ℝ)+1+1 ≤ 2*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1+1 by positivity) hh 3]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*K by positivity),mul_le_mul_of_nonneg_right hK16 (show 0 ≤ ((n:ℝ)+1)^3 by positivity)]
  obtain ⟨D₄,hD₄,hdec₄,hshift₄⟩ := xuNeighbor_matrix_bounds L N a b (hsym F) (hsym _) E K' hE hK'
    hLdec hLshift hA' hB' hdA hdB hNrec
  have he (i j : ℕ) : M i j = R i j+A*L i j+B*N i j := by
    change M i j = T _ i j+A*T F i j+B*T _ i j
    rw [← hmul A F,← hmul B (fun x => x*F x),
      ← hadd (fun x => f (Real.arccos x)) (fun x => A*F x) hR (continuous_const.mul hF) i j,
      ← hadd (fun x => f (Real.arccos x)+A*F x) (fun x => B*(x*F x))
        (hR.add (continuous_const.mul hF)) (continuous_const.mul (continuous_id.mul hF)) i j]
    dsimp [M,T]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [hrep x hx]
  let D := D₃ + |A| * E + |B| * D₄
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_,?_⟩
  · intro i j
    rw [he]
    calc
      _ ≤ |R i j|+|A*L i j|+|B*N i j| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ D₃/(1+|(i:ℝ)-(j:ℝ)|)^2+|A| *(E/(1+|(i:ℝ)-(j:ℝ)|)^2)+|B| *(D₄/(1+|(i:ℝ)-(j:ℝ)|)^2) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (add_le_add (hdec₃ i j) (mul_le_mul_of_nonneg_left (hLdec i j) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (hdec₄ i j) (abs_nonneg _))
      _ = _ := by dsimp [D]; ring
  · intro i j hij
    rw [he,he,show R (i+1) (j+1)+A*L (i+1) (j+1)+B*N (i+1) (j+1)-
      (R i j+A*L i j+B*N i j) = (R (i+1) (j+1)-R i j)+A*(L (i+1) (j+1)-L i j)+B*(N (i+1) (j+1)-N i j) by ring]
    let r := (1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2)
    calc
      _ ≤ |R (i+1) (j+1)-R i j|+|A*(L (i+1) (j+1)-L i j)|+|B*(N (i+1) (j+1)-N i j)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ D₃*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2)+
        |A| *(E*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2))+
        |B| *(D₄*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2)) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (add_le_add (hshift₃ i j hij) (mul_le_mul_of_nonneg_left (hLshift i j hij) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (hshift₄ i j hij) (abs_nonneg _))
      _ = _ := by dsimp [D]; ring


private theorem xuJacobi_matrix_facts (α δ : ℝ) (W : ℝ → ℝ)
    (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ) (hW : XuAnalytic W) :
    ∃ p : ℝ → ℕ → Polynomial ℝ,
      jacobiAngularOrthonormal α δ W p ∧
      (∀ p', jacobiAngularOrthonormal α δ W p' → p' = p) ∧
      ∀ q₀ : ℝ, 0 < q₀ →
        ∃ C : ℝ, 0 < C ∧
          (∀ q i j, |q| ≤ q₀ →
            |jacobiAngularH α δ W p q i j| ≤ C/(1+|(i:ℝ)-(j:ℝ)|)^2) ∧
          (∀ q i j, |q| ≤ q₀ → i ≤ j →
            |jacobiAngularH α δ W p q (i+1) (j+1)-jacobiAngularH α δ W p q i j| ≤
              C*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+1)^2)) ∧
          (∀ q i j, let H := jacobiAngularH α δ W p
            Summable (fun k : ℕ => H q i k*H q j k) ∧
            HasDerivAt (fun t => H t i j)
              ((∑' k : ℕ, H q i k*H q j k) -
                (∑ k ∈ Finset.range i, H q i k*H q j k) -
                (∑ k ∈ Finset.range j, H q i k*H q j k) -
                (H q i i+H q j j)*H q i j/2) q) ∧
          (∀ q n, |q| ≤ q₀ → 2 ≤ n →
            |jacobiAngularA α δ W p q n - jacobiAngularA α δ W p 0 n| ≤ C * |q| * Real.log (n : ℝ) / (n : ℝ) ^ 3 ∧
            |jacobiAngularB α δ W p q n - jacobiAngularB α δ W p 0 n| ≤ C * |q| * Real.log (n : ℝ) / (n : ℝ) ^ 3) := by
  obtain ⟨P,hP,hh,hp⟩ := xuJacobi_monic_family α δ W (by linarith) (by linarith) hW
  let p (q : ℝ) (n : ℕ) := Polynomial.C (1/Real.sqrt (∫ x in Set.Ioo (-1 : ℝ) 1,
    (P q n).eval x^2*jacobiAngularWeight α δ W q x ∂volume))*P q n
  change jacobiAngularOrthonormal α δ W p ∧
    (∀ p', jacobiAngularOrthonormal α δ W p' → p' = p) at hp
  obtain ⟨hp,hu⟩ := hp
  obtain ⟨c,K,hc,hK,hclassical⟩ := xuJacobi_coefficients_classical α δ W ha hd hW p hp
  letI : Fact (XuAnalytic W) := ⟨hW⟩
  let g := jacobiAngularWeight α δ W 0
  have he (q x : ℝ) : g x * evenAngularWeight W q x = jacobiAngularWeight α δ W q x := by
    simp [g,jacobiAngularWeight,evenAngularWeight]
  have hg := xuJacobi_weight_integrable (W := W) α δ 0 (by linarith) (by linarith)
  have hgc := xuJacobi_weight_continuousOn (W := W) α δ 0
  have hgp := xuJacobi_weight_positive α δ W 0
  have hP' (q : ℝ) (n : ℕ) : xuMonicOrthogonal (fun x => g x*evenAngularWeight W q x) n (P q n) := by
    simpa only [he] using hP q n
  have hflows := xuPerturbed_recurrence_flows (U₀ := W) g hg hgc hgp P hP'
  have hP0 (n : ℕ) : xuMonicOrthogonal (fun x : ℝ => (1-x)^α*(1+x)^δ) n (P 0 n) := by
    convert hP 0 n using 1
    ext x
    simp [jacobiAngularWeight,evenAngularWeight]
  obtain ⟨Cdiag,hCdiag,hdiag⟩ := xuJacobi_classical_diagonal_both α δ ha hd (P 0) hP0
  refine ⟨p,hp,hu,?_⟩
  let a := jacobiAngularA α δ W p
  let b := jacobiAngularB α δ W p
  let V (x : ℝ) := Real.log (evenAngularWeight W 1 x)
  let h (q : ℝ) (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*jacobiAngularWeight α δ W q x ∂volume
  let H (q : ℝ) (i j : ℕ) := (∫ x in Set.Ioo (-1 : ℝ) 1,
    V x*(P q i).eval x*(P q j).eval x*jacobiAngularWeight α δ W q x ∂volume)/Real.sqrt (h q i*h q j)
  have hv (x : ℝ) : V x = W (Real.arccos x) := by simp [V,evenAngularWeight]
  have hS (n : ℕ) : (p 0 n).natDegree = n ∧ p 0 n ≠ 0 :=
    ⟨(hp.1 0 n).1, Polynomial.leadingCoeff_ne_zero.mp (hp.1 0 n).2.ne'⟩
  have horth (i j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (p 0 i).eval x*(p 0 j).eval x*g x ∂volume) =
      if i=j then 1 else 0 := (hp.2 0 i j).2
  have hgm : Measurable g := by
    have hm (r : ℝ) : Measurable (fun x : ℝ => x^r) :=
      measurable_of_continuousOn_compl_singleton 0 (fun x hx =>
        (Real.continuousAt_rpow_const x r (.inl (by simpa using hx))).continuousWithinAt)
    rw [show g = (fun x : ℝ => (1-x)^α*(1+x)^δ) by
      ext x
      simp [g,jacobiAngularWeight,evenAngularWeight]]
    have h₁ : Measurable (fun x : ℝ => 1-x) := by fun_prop
    have h₂ : Measurable (fun x : ℝ => 1+x) := by fun_prop
    exact ((hm α).comp h₁).mul ((hm δ).comp h₂)
  have hdiag' (t : ℝ) (n : ℕ) (ht : 0 < t) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (p 0 n).eval x^2*g x/(Real.cosh t-x) ∂volume) ≤ Cdiag/t ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, (p 0 n).eval x^2*g x/(Real.cosh t+x) ∂volume) ≤ Cdiag/t := by
    simpa [g,p,jacobiAngularWeight,evenAngularWeight] using hdiag t n ht
  have hrec := xuWeighted_normalized_recurrence g hg (p 0) (hp.1 0) horth
  have ha' (n : ℕ) : a 0 n = if n=0 then 0 else
      ∫ x in Set.Ioo (-1 : ℝ) 1, x*(p 0 (n-1)).eval x*(p 0 n).eval x*g x ∂volume := by
    cases n with
    | zero => simp [a,jacobiAngularA]
    | succ n => simp [a,jacobiAngularA,g]
  have hb' (n : ℕ) : b 0 n = ∫ x in Set.Ioo (-1 : ℝ) 1, x*(p 0 n).eval x^2*g x ∂volume := rfl
  simp only [← ha',← hb'] at hrec
  obtain ⟨hrec,hrec0,hratio⟩ := hrec
  have hrec' (n : ℕ) (x : ℝ) : x*(p 0 n).eval x = a 0 n*(p 0 (n-1)).eval x+b 0 n*(p 0 n).eval x+a 0 (n+1)*(p 0 (n+1)).eval x := by
    cases n with
    | zero => simpa [a,jacobiAngularA] using congrArg (fun R : Polynomial ℝ => R.eval x) hrec0
    | succ n => simpa using congrArg (fun R : Polynomial ℝ => R.eval x) (hrec n)
  have hap (n : ℕ) : 0 ≤ a 0 n := by
    cases n with
    | zero => simp [a,jacobiAngularA]
    | succ n => exact hc.le.trans (hclassical (n+1) (by omega)).1
  let K' := K+1
  have hK' : 1 ≤ K' := by dsimp [K']; linarith
  have haK (n : ℕ) : |a 0 (n+1)-1/2| ≤ K'/((n:ℝ)+1)^2 := by
    have h := (hclassical (n+1) (by omega)).2.1
    push_cast at h
    exact h.trans (by dsimp [K']; gcongr; linarith)
  have hbK (n : ℕ) : |b 0 (n+1)| ≤ K'/((n:ℝ)+1)^2 := by
    have h := (hclassical (n+1) (by omega)).2.2.2.1
    push_cast at h
    exact h.trans (by dsimp [K']; gcongr; linarith)
  have haD (n : ℕ) : |a 0 (n+2)-a 0 (n+1)| ≤ 2*K'/((n:ℝ)+1)^3 := by
    have h := (hclassical (n+1) (by omega)).2.2.1
    push_cast at h
    exact h.trans (by dsimp [K']; gcongr; linarith)
  have hbD (n : ℕ) : |b 0 (n+2)-b 0 (n+1)| ≤ 2*K'/((n:ℝ)+1)^3 := by
    have h := (hclassical (n+1) (by omega)).2.2.2.2
    push_cast at h
    exact h.trans (by dsimp [K']; gcongr; linarith)
  obtain ⟨E,hE,hEdec,hEshift⟩ := xuAngular_matrix_general g hg hgm (fun x hx => (hgp x hx).le)
    (p 0) hS horth Cdiag K' hCdiag hK' (fun t i ht => (hdiag' t i ht).1)
    (fun t i ht => (hdiag' t i ht).2) (a 0) (b 0) rfl hrec' hap haK hbK haD hbD W hW
  have hHe (q : ℝ) (i j : ℕ) : H q i j =
      ∫ x in Set.Ioo (-1 : ℝ) 1, W (Real.arccos x)*(p q i).eval x*(p q j).eval x*jacobiAngularWeight α δ W q x ∂volume := by
    dsimp [H,p,h]
    simp_rw [Polynomial.eval_mul,Polynomial.eval_C,hv]
    rw [Real.sqrt_mul (hh q i).le,← integral_div]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hsym (q : ℝ) (i j : ℕ) : H q i j = H q j i := by
    rw [hHe,hHe]
    apply integral_congr_ae; filter_upwards [] with x; ring
  have hinit (i j : ℕ) : let r : ℝ := (min i j+1 : ℕ)
      |H 0 (i+1) (j+1)-H 0 i j| ≤ E*((1+Real.log r)/(r*(r+1+|(i:ℝ)-(j:ℝ)|)^2)) := by
    have hordered (i j : ℕ) (hij : i ≤ j) :
        |H 0 (i+1) (j+1)-H 0 i j| ≤ E*((1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+2)^2)) := by
      rw [hHe,hHe]
      convert hEshift i j hij using 1 <;> ring
    dsimp only
    rcases le_total i j with hij | hij
    · have hij' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
      simp only [min_eq_left hij,Nat.cast_add,Nat.cast_one,abs_of_nonpos (sub_nonpos.mpr hij')]
      convert hordered i j hij using 1 <;> ring
    · rw [hsym 0 (i+1) (j+1),hsym 0 i j]
      have hij' : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast hij
      simp only [min_eq_right hij,Nat.cast_add,Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr hij')]
      convert hordered j i hij using 1 <;> ring
  have hPm (q : ℝ) (n : ℕ) : Polynomial.IsMonicOfDegree (P q n) n :=
    ⟨(hP q n).2.1,(hP q n).1⟩
  have hO (q : ℝ) (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(g x*evenAngularWeight W q x) ∂volume) = 0 :=
    xuOrthogonal_lower (hP' q n).2.2 R hR
  have hO0 (i j : ℕ) (hij : i ≠ j) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P 0 i).eval x*(P 0 j).eval x*g x ∂volume) = 0 := by
    rcases lt_or_gt_of_ne hij with hl | hl
    · rw [show (fun x => (P 0 i).eval x*(P 0 j).eval x*g x) =
        (fun x => (P 0 j).eval x*(P 0 i).eval x*g x) by ext x; ring]
      exact xuOrthogonal_lower (hP 0 j).2.2 (P 0 i) (by rw [(hP 0 i).2.1]; exact hl)
    · exact xuOrthogonal_lower (hP 0 i).2.2 (P 0 j) (by rw [(hP 0 j).2.1]; exact hl)
  have hV : Continuous V := (xuWeight_continuous (U₀ := W) 1).log (fun x => (xuWeight_pos (U₀ := W) 1 x).ne')
  have hEdec' : ∃ C : ℝ, 0 < C ∧ ∀ i j, |∫ x in Set.Ioo (-1 : ℝ) 1, V x*(p 0 i).eval x*(p 0 j).eval x*g x ∂volume| ≤
      C/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
    refine ⟨E,hE,?_⟩
    intro i j
    simpa only [hv] using hEdec i j
  intro q₀ hq₀
  obtain ⟨D,hD,hGdec,hKvdec⟩ := xuFrozen_exp_decay g hg (fun x hx => (hgp x hx).le) (P 0)
    (hPm 0) hO0 (hh 0) V hV q₀ hq₀.le hEdec'
  have hww (q x : ℝ) : g x*evenAngularWeight W q x = g x*Real.exp (q*V x) := by simp [V,evenAngularWeight]
  have hFrozen := xuPerturbed_decay_of_frozen_profiles (U₀ := W) g hg hgc hgp P hPm hO q₀ hq₀
  obtain ⟨J,hJ,hJdec⟩ := hFrozen (by
    refine ⟨D,hD,?_,?_⟩
    · intro q i j hq
      simp only [he]
      have hG := hGdec q i j hq
      change |∫ x in Set.Ioo (-1 : ℝ) 1, Real.exp (q*V x)*(p 0 i).eval x*(p 0 j).eval x*g x ∂volume| ≤ _ at hG
      convert hG using 1
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← he,hww]
      ring
    · intro q i j hq
      simp only [he]
      have hk := hKvdec q i j hq
      change |∫ x in Set.Ioo (-1 : ℝ) 1, (V x*Real.exp (q*V x))*(p 0 i).eval x*(p 0 j).eval x*g x ∂volume| ≤ _ at hk
      convert hk using 1
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← he,hww]
      ring)
  have hdec (q : ℝ) (i j : ℕ) (hq : |q| ≤ q₀) : |H q i j| ≤ J/(1+|(i:ℝ)-(j:ℝ)|)^2 := by
    simpa only [he] using hJdec q i j hq
  obtain ⟨B,hB,hprop⟩ := xuMatrix_propagation H q₀ J E hq₀.le hJ hE.le hdec hsym hinit
    (fun t i j => by simpa only [he] using xuPerturbed_matrix_flow (U₀ := W) g hg hgc hgp P hPm hO t i j)
  have haeq (q : ℝ) (n : ℕ) : a q n = if n=0 then 0 else ∫ x in Set.Ioo (-1 : ℝ) 1,
      x*(p q (n-1)).eval x*(p q n).eval x*jacobiAngularWeight α δ W q x ∂volume := by
    cases n <;> simp [a,jacobiAngularA]
  have hflows' := hflows
  let a' (q : ℝ) (n : ℕ) := if n=0 then 0 else ∫ x in Set.Ioo (-1 : ℝ) 1,
      x*(p q (n-1)).eval x*(p q n).eval x*jacobiAngularWeight α δ W q x ∂volume
  have hae : a' = a := funext (fun q => funext (fun n => (haeq q n).symm))
  simp only [he] at hflows'
  change (∀ q n, 1 ≤ n → 0 < a' q n ∧ a' q n ≤ 1) ∧
    (∀ q n, HasDerivAt (fun t => a' t (n+1)) (a' q (n+1)*(H q (n+1) (n+1)-H q n n)/2) q) ∧
    (∀ q n, HasDerivAt (fun t => b t (n+1)) (a' q (n+2)*H q (n+1) (n+2)-a' q (n+1)*H q n (n+1)) q) at hflows'
  rw [hae] at hflows'
  obtain ⟨F,hF,hstab⟩ := xuStability_from_flow a b H q₀ (J+B) K hq₀ (by positivity) hK.le
    (fun q n _ hn => ⟨(hflows'.1 q n hn).1.le,(hflows'.1 q n hn).2⟩)
    (fun q i j hq => (hdec q i j hq).trans (by
      have hd : 1 ≤ (1+|(i:ℝ)-(j:ℝ)|)^2 := by nlinarith [abs_nonneg ((i:ℝ)-(j:ℝ))]
      exact (div_le_self hJ.le hd).trans (by linarith)))
    (fun q i j hq hij => (hprop q i j hq hij).trans (by
      have hl := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
      gcongr; linarith))
    (fun n hn => (hclassical n hn).2.2.1) hflows'.2.1 hflows'.2.2

  have hHfun : H = jacobiAngularH α δ W p := by
    funext q i j
    exact hHe q i j
  have hflow (t : ℝ) (i j : ℕ) := xuPerturbed_matrix_flow (U₀ := W) g hg hgc hgp P hPm hO t i j
  refine ⟨J+B+F, by positivity, ?_, ?_, ?_, ?_⟩
  · intro q i j hq
    rw [← hHfun]
    exact (hdec q i j hq).trans (by gcongr <;> linarith)
  · intro q i j hq hij
    rw [← hHfun]
    exact (hprop q i j hq hij).trans (by
      have hl := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
      gcongr <;> linarith)
  · intro q i j
    rw [← hHfun]
    simpa only [he] using hflow q i j
  · intro q n hq hn
    obtain ⟨h₁,h₂⟩ := hstab q n hq hn
    have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    exact ⟨h₁.trans (by gcongr <;> linarith), h₂.trans (by gcongr <;> linarith)⟩
private theorem xuDiagonal_pair_bound (H : ℕ → ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hsym : ∀ i j, H i j = H j i)
    (hDecay : ∀ i j : ℕ, |H i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2)
    (hDiff : ∀ i j : ℕ, i ≤ j → |H (i+1) (j+1)-H i j| ≤
      C*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+1)^2))
    (n k : ℕ) (hn : 2 ≤ n) (hk : 2*k ≤ n) :
    |H n (n+k)^2-H n (n-k)^2| ≤
      8*C^2*(k : ℝ)*(1+Real.log (n : ℝ))/((n : ℝ)^3*((k : ℝ)+1)^2) := by
  let N : ℝ := n; let L := 1+Real.log N
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_nonneg hN1]
  have hk' : k ≤ n := by omega
  have hd (l : ℕ) (hl : l < k) :
      |H (n-k+l+1) (n+l+1)-H (n-k+l) (n+l)| ≤ 4*C*L/N^3 := by
    let i := n-k+l; let j := n+l
    have hi : i ≤ j := by dsimp [i,j]; omega
    have hI : N/2 ≤ (i : ℝ)+1 := by
      dsimp [N,i]; push_cast [Nat.cast_sub hk']
      have he : 2*(k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α := ℝ) l]
    have hJ : N ≤ (j : ℝ)+1 := by dsimp [N,j]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) l]
    have hi' : (i : ℝ)+1 ≤ 2*N := by
      dsimp [N,i]; have h : n-k+l+1 ≤ 2*n := by omega
      exact_mod_cast h
    have hlog : 1+Real.log ((i : ℝ)+1) ≤ 2*L := by
      have h := Real.log_le_log (by positivity) hi'
      rw [Real.log_mul (by norm_num) hN.ne'] at h
      dsimp [L]; have hln := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
      linarith [Real.log_nonneg hN1]
    have hden : N^3/2 ≤ ((i : ℝ)+1)*((j : ℝ)+1)^2 := by
      calc
        _ = (N/2)*N^2 := by ring
        _ ≤ _ := by gcongr
    refine (hDiff i j hi).trans ?_
    calc
      _ ≤ C*(2*L)/(((i : ℝ)+1)*((j : ℝ)+1)^2) := by gcongr
      _ ≤ C*(2*L)/(N^3/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by ring
  have htel : H n (n+k)-H (n-k) n =
      ∑ l ∈ Finset.range k, (H (n-k+l+1) (n+l+1)-H (n-k+l) (n+l)) := by
    simp only [Nat.add_assoc (n-k),Nat.add_assoc n]; rw [Finset.sum_range_sub (fun l => H (n-k+l) (n+l)) k]
    simp only [Nat.sub_add_cancel hk',Nat.add_zero]
  have hD : |H n (n+k)-H n (n-k)| ≤ (k : ℝ)*(4*C*L/N^3) := by
    rw [hsym n (n-k),htel]
    calc
      _ ≤ ∑ l ∈ Finset.range k, |H (n-k+l+1) (n+l+1)-H (n-k+l) (n+l)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range k, 4*C*L/N^3 := Finset.sum_le_sum (fun l hl => hd l (Finset.mem_range.mp hl))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hPlus : |H n (n+k)| ≤ C/((k : ℝ)+1)^2 := by
    have h := hDecay n (n+k); push_cast at h
    rw [show (n : ℝ)-((n : ℝ)+k) = -(k : ℝ) by ring,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),add_comm (1 : ℝ) (k : ℝ)] at h
    exact h
  have hMinus : |H n (n-k)| ≤ C/((k : ℝ)+1)^2 := by
    have h := hDecay n (n-k)
    rw [Nat.cast_sub hk',show (n : ℝ)-((n : ℝ)-k) = (k : ℝ) by ring,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),add_comm (1 : ℝ) (k : ℝ)] at h
    exact h
  rw [sq_sub_sq,abs_mul]
  calc
    _ ≤ (|H n (n+k)|+|H n (n-k)|)*((k : ℝ)*(4*C*L/N^3)) := by
      apply mul_le_mul (abs_add_le _ _) hD (abs_nonneg _) (by positivity)
    _ ≤ (C/((k : ℝ)+1)^2+C/((k : ℝ)+1)^2)*((k : ℝ)*(4*C*L/N^3)) := by gcongr
    _ = _ := by
      dsimp [L,N]; field_simp
      ring
private theorem xuDiagonal_signed_squares (H : ℕ → ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hsym : ∀ i j, H i j = H j i)
    (hDecay : ∀ i j : ℕ, |H i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2)
    (hDiff : ∀ i j : ℕ, i ≤ j → |H (i+1) (j+1)-H i j| ≤
      C*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+1)^2))
    (n : ℕ) (hn : 2 ≤ n) :
    |(∑' k : ℕ, H n (n+k+1)^2) - (∑ k ∈ Finset.range n, H n (n-k-1)^2)| ≤
      62*C^2*(1+Real.log (n : ℝ))^2/(n : ℝ)^3 := by
  let N : ℝ := n; let L := 1+Real.log N
  let J := n/2; let u := fun k : ℕ => H n (n+k+1)^2
  let v := fun k : ℕ => if k < n then H n (n-k-1)^2 else 0; let d := fun k => u k-v k
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1]
  have hL : 0 < L := by linarith
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have hJ0 : 0 < (J : ℝ) := by positivity
  have hJ' : J ≤ n := Nat.div_le_self n 2
  have hu (k : ℕ) : |u k| ≤ C^2/((k : ℝ)+1)^4 := by
    have h := hDecay n (n+k+1); push_cast at h
    rw [show (n : ℝ)-((n : ℝ)+k+1) = -((k : ℝ)+1) by ring,abs_neg,
      abs_of_nonneg (show 0 ≤ (k : ℝ)+1 by positivity)] at h
    have h' : |H n (n+k+1)| ≤ C/((k : ℝ)+1)^2 :=
      h.trans (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2))
    dsimp [u]; rw [abs_pow]
    calc
      _ ≤ (C/((k : ℝ)+1)^2)^2 := by gcongr
      _ = _ := by rw [div_pow,← pow_mul] <;> norm_num
  have hv (k : ℕ) : |v k| ≤ C^2/((k : ℝ)+1)^4 := by
    dsimp [v]
    split
    · rename_i hk
      have hne : k+1 ≤ n := by omega
      have h := hDecay n (n-k-1)
      rw [show n-k-1 = n-(k+1) by omega,Nat.cast_sub hne,Nat.cast_add,Nat.cast_one,
        show (n : ℝ)-((n : ℝ)-(k+1)) = (k : ℝ)+1 by ring,
        abs_of_nonneg (show 0 ≤ (k : ℝ)+1 by positivity)] at h
      have h' : |H n (n-(k+1))| ≤ C/((k : ℝ)+1)^2 :=
        h.trans (div_le_div_of_nonneg_left hC (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2))
      rw [show n-k-1 = n-(k+1) by omega,abs_pow]
      calc
        _ ≤ (C/((k : ℝ)+1)^2)^2 := by gcongr
        _ = _ := by rw [div_pow,← pow_mul] <;> norm_num
    · simp only [abs_zero]
      positivity
  have hd (k : ℕ) : |d k| ≤ (2*C^2)/((k : ℝ)+1)^4 := by
    dsimp [d]
    calc
      _ ≤ |u k|+|v k| := abs_sub _ _
      _ ≤ _ := by convert add_le_add (hu k) (hv k) using 1 <;> ring
  obtain ⟨hdS,hdTail⟩ := xuQuartic_tail d (2*C^2) (by positivity) hd J hJ
  have htail : |(∑' k, d k)-∑ k ∈ Finset.range J, d k| ≤ 54*C^2/N^3 := by
    refine hdTail.trans ?_
    have hJ3 : N ≤ 3*(J : ℝ) := by dsimp [N,J]; exact_mod_cast (show n ≤ 3*(n/2) by omega)
    have hP : N^3 ≤ 27*(J : ℝ)^3 := by
      calc
        _ ≤ (3*(J : ℝ))^3 := by gcongr
        _ = _ := by ring
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*C^2 by positivity)]
  have hhead :
      |∑ k ∈ Finset.range J, d k| ≤ 8*C^2*L^2/N^3 := by
    calc
      _ ≤ ∑ k ∈ Finset.range J, |d k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range J, (8*C^2*L/N^3)*(1/((k : ℝ)+1)) := by
        apply Finset.sum_le_sum; intro k hk
        have hk' : k+1 ≤ J := Finset.mem_range.mp hk
        have hkn : 2*(k+1) ≤ n := by dsimp [J] at hk'; omega
        change |u k-v k| ≤ _; dsimp [u,v]
        rw [ite_eq_left (show k < n by omega),show n-k-1 = n-(k+1) by omega]
        have h := xuDiagonal_pair_bound H C hC hsym hDecay hDiff n (k+1) hn hkn; push_cast at h
        refine h.trans ?_; change 8*C^2*((k : ℝ)+1)*L/(N^3*((k : ℝ)+1+1)^2) ≤ _
        have he : 8*C^2*((k : ℝ)+1)*L/(N^3*((k : ℝ)+1+1)^2) =
            (8*C^2*L/N^3)*(((k : ℝ)+1)/((k : ℝ)+1+1)^2) := by field_simp <;> ring
        rw [he]; apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      _ = (8*C^2*L/N^3)*(harmonic J : ℝ) := by
        rw [← Finset.mul_sum]; congr 1
        unfold harmonic; push_cast
        apply Finset.sum_congr rfl; intro k hk
        ring
      _ ≤ (8*C^2*L/N^3)*L := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change (harmonic J : ℝ) ≤ 1+Real.log N
        exact (harmonic_le_one_add_log J).trans (add_le_add_right
          (Real.log_le_log hJ0 (by change (J : ℝ) ≤ (n : ℝ); exact_mod_cast hJ')) 1)
      _ = _ := by ring
  have hsU := (xuQuartic_tail u (C^2) (by positivity) hu J hJ).1
  have hsV := (xuQuartic_tail v (C^2) (by positivity) hv J hJ).1
  have hV : (∑' k, v k) = ∑ k ∈ Finset.range n, H n (n-k-1)^2 := by
    rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by simp [v,show ¬k<n from fun h => hk (Finset.mem_range.mpr h)])]
    apply Finset.sum_congr rfl; intro k hk
    simp [v,Finset.mem_range.mp hk]
  rw [← hV,← hsU.tsum_sub hsV]; change |∑' k, d k| ≤ _
  calc
    _ ≤ |(∑' k, d k)-∑ k ∈ Finset.range J, d k|+|∑ k ∈ Finset.range J, d k| := by
      convert abs_add_le ((∑' k, d k)-∑ k ∈ Finset.range J, d k) (∑ k ∈ Finset.range J, d k) using 2 <;> ring
    _ ≤ 54*C^2/N^3+8*C^2*L^2/N^3 := add_le_add htail hhead
    _ ≤ (54*C^2*L^2)/N^3+8*C^2*L^2/N^3 := by
      apply add_le_add _ le_rfl; apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
    _ = _ := by dsimp [L,N]; ring
private theorem xuJacobi_H_symm (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ)
    (q : ℝ) (i j : ℕ) :
    jacobiAngularH α δ W p q i j = jacobiAngularH α δ W p q j i := by
  unfold jacobiAngularH
  apply integral_congr_ae
  filter_upwards [] with x
  ring

private theorem xuJacobi_difference_bound (α δ : ℝ) (W : ℝ → ℝ)
    (p : ℝ → ℕ → Polynomial ℝ) (q C : ℝ)
    (h : ∀ i j : ℕ, i ≤ j →
      |jacobiAngularH α δ W p q (i+1) (j+1)-jacobiAngularH α δ W p q i j| ≤
        C*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+1)^2)) (i j : ℕ) :
    |jacobiAngularDeltaH α δ W p q i j| ≤ jacobiDifferenceBound C i j := by
  unfold jacobiAngularDeltaH jacobiDifferenceBound jacobiLogFactor
  rcases le_total i j with hij | hji
  · simpa only [min_eq_left hij,max_eq_right hij,add_comm (1:ℝ) (i:ℝ),
      add_comm (1:ℝ) (j:ℝ)] using h i j hij
  · rw [xuJacobi_H_symm α δ W p q (i+1) (j+1),xuJacobi_H_symm α δ W p q i j]
    simpa only [min_eq_right hji,max_eq_left hji,add_comm (1:ℝ) (i:ℝ),
      add_comm (1:ℝ) (j:ℝ)] using h j i hji

private theorem xuDiagonal_flow_pair (H : ℝ → ℕ → ℕ → ℝ)
    (q : ℝ) (n : ℕ)
    (hs : Summable (fun k : ℕ => H q n k*H q n k))
    (hd : HasDerivAt (fun t => H t n n)
      ((∑' k : ℕ, H q n k*H q n k) -
        (∑ k ∈ Finset.range n, H q n k*H q n k) -
        (∑ k ∈ Finset.range n, H q n k*H q n k) -
        (H q n n+H q n n)*H q n n/2) q) :
    HasDerivAt (fun t => H t n n)
      ((∑' k : ℕ, H q n (n+k+1)^2) - (∑ k ∈ Finset.range n, H q n (n-k-1)^2)) q := by
  have he : (∑' k : ℕ, H q n k*H q n k) =
      (∑ k ∈ Finset.range n, H q n k^2)+H q n n^2+
        (∑' k : ℕ, H q n (n+k+1)^2) := by
    rw [← hs.sum_add_tsum_nat_add (n+1),Finset.sum_range_succ _ n]
    simp only [pow_two, Nat.add_comm n, Nat.add_assoc]
  have href : (∑ k ∈ Finset.range n, H q n (n-k-1)^2) =
      ∑ k ∈ Finset.range n, H q n k^2 := by
    rw [← Finset.sum_range_reflect (fun k => H q n k^2) n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show n-k-1=n-1-k by omega]
  rw [he] at hd
  convert hd using 1
  rw [href]
  simp only [pow_two]
  ring

private theorem xuDiagonal_flow_bound (H : ℝ → ℕ → ℕ → ℝ) (q C : ℝ) (hC : 0 < C)
    (hsym : ∀ i j, H q i j=H q j i)
    (hDecay : ∀ i j, |H q i j| ≤ C/(1+|(i:ℝ)-(j:ℝ)|)^2)
    (hDiff : ∀ i j, i ≤ j → |H q (i+1) (j+1)-H q i j| ≤
      C*(1+Real.log ((i:ℝ)+1))/(((i:ℝ)+1)*((j:ℝ)+1)^2))
    (hflow : ∀ n, HasDerivAt (fun t => H t n n)
      ((∑' k : ℕ, H q n (n+k+1)^2) - (∑ k ∈ Finset.range n, H q n (n-k-1)^2)) q) :
    ∀ n, 1 ≤ n → |deriv (fun t => H t n n) q| ≤
      62*C^2*(1+Real.log (n:ℝ))^2/(n:ℝ)^3 := by
  intro n hn
  rw [(hflow n).deriv]
  by_cases hn' : 2 ≤ n
  · exact xuDiagonal_signed_squares (H q) C hC.le hsym hDecay hDiff n hn'
  · have hn1 : n=1 := by omega
    subst n
    let u (k : ℕ) := H q 1 (1+k+1)^2
    have hu (k : ℕ) : |u k| ≤ C^2/((k:ℝ)+1)^4 := by
      have h := hDecay 1 (1+k+1)
      push_cast at h
      rw [show (1:ℝ)-(1+(k:ℝ)+1) = -((k:ℝ)+1) by ring, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)] at h
      have h' : |H q 1 (1+k+1)| ≤ C/((k:ℝ)+1)^2 :=
        h.trans (div_le_div_of_nonneg_left hC.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2))
      dsimp [u]
      rw [abs_pow]
      calc
        _ ≤ (C/((k:ℝ)+1)^2)^2 := by gcongr
        _ = _ := by rw [div_pow,← pow_mul] <;> norm_num
    have htail := (xuQuartic_tail u (C^2) (by positivity) hu 1 (by decide)).2
    have huv := hu 0
    have hv := hDecay 1 0
    simp only [Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, sub_zero,
      abs_one, Real.log_one, add_zero, one_pow, div_one] at htail huv hv ⊢
    norm_num at htail huv hv ⊢
    change |(∑' k, u k)-H q 1 0^2| ≤ 62*C^2
    have hv' : |H q 1 0| ≤ C := hv.trans (by norm_num; linarith)
    have hv'' : |H q 1 0^2| ≤ C^2 := by rw [abs_pow]; gcongr
    calc
      _ ≤ |(∑' k, u k)-u 0|+|u 0|+|H q 1 0^2| := by
        have h1 := abs_add_le ((∑' k, u k)-u 0) (u 0)
        have h2 := abs_sub (∑' k, u k) (H q 1 0^2)
        rw [sub_add_cancel] at h1
        linarith
      _ ≤ 62*C^2 := by nlinarith
private theorem xuMoment_limit (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (S : ℕ → Polynomial ℝ) (a b : ℕ → ℝ)
    (hO : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (hrec : ∀ n x, x*(S (n+1)).eval x =
      a (n+1)*(S n).eval x+b (n+1)*(S (n+1)).eval x+a (n+2)*(S (n+2)).eval x)
    (ha : Filter.Tendsto a Filter.atTop (nhds (1/2 : ℝ)))
    (hb : Filter.Tendsto b Filter.atTop (nhds 0)) :
    ∀ (r i j : ℕ), Filter.Tendsto
      (fun n : ℕ => ∫ x in Set.Ioo (-1 : ℝ) 1, x^r*(S (n+i)).eval x*(S (n+j)).eval x*w x ∂volume)
      Filter.atTop (nhds ((∫ θ in (0 : ℝ)..Real.pi, Real.cos θ^r*Real.cos (((i:ℝ)-j)*θ))/Real.pi)) := by
  let M (r i j n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x^r*(S (n+i)).eval x*(S (n+j)).eval x*w x ∂volume
  let c (r i j : ℕ) := (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ^r*Real.cos (((i:ℝ)-j)*θ))/Real.pi
  change ∀ r i j, Filter.Tendsto (M r i j) Filter.atTop (nhds (c r i j))
  intro r
  induction r with
  | zero =>
    intro i j
    have hM (n : ℕ) : M 0 i j n = if i=j then 1 else 0 := by
      simp [M, hO]
    have hc : c 0 i j = if i=j then 1 else 0 := by
      by_cases h : i=j
      · subst j
        simp [c, Real.pi_ne_zero]
      · have hn : (i:ℝ)-(j:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
        have hs : Real.sin (((i:ℝ)-j)*Real.pi) = 0 := by
          have hs := Real.sin_int_mul_pi ((i:ℤ)-(j:ℤ))
          push_cast at hs
          exact hs
        simp only [c, pow_zero, one_mul, if_neg h]
        rw [intervalIntegral.integral_comp_mul_left _ hn, integral_cos, hs]
        simp
    rw [hc]
    exact tendsto_const_nhds.congr (fun n => (hM n).symm)
  | succ r ih =>
    intro i j
    have hM (n : ℕ) : M (r+1) i j (n+1) =
        a (n+j+1)*M r (i+1) j n+b (n+j+1)*M r (i+1) (j+1) n+
          a (n+j+2)*M r (i+1) (j+2) n := by
      dsimp [M]
      have he (x : ℝ) : x^(r+1)*(S (n+1+i)).eval x*(S (n+1+j)).eval x*w x =
          a (n+j+1)*(x^r*(S (n+(i+1))).eval x*(S (n+j)).eval x*w x)+
          b (n+j+1)*(x^r*(S (n+(i+1))).eval x*(S (n+(j+1))).eval x*w x)+
          a (n+j+2)*(x^r*(S (n+(i+1))).eval x*(S (n+(j+2))).eval x*w x) := by
        rw [pow_succ, show n+1+j=n+j+1 by omega,
          show n+1+i=n+(i+1) by omega,
          show x^r*x*(S (n+(i+1))).eval x*(S (n+j+1)).eval x*w x =
            x^r*(S (n+(i+1))).eval x*(x*(S (n+j+1)).eval x)*w x by ring,
          hrec (n+j) x]
        simp only [← Nat.add_assoc]
        ring
      simp_rw [he]
      have hi (k : ℕ) : IntegrableOn (fun x => x^r*(S (n+(i+1))).eval x*(S k).eval x*w x) (Set.Ioo (-1:ℝ) 1) volume :=
        xuIntegrable_weighted (by fun_prop) hw
      have h₁ := integral_add ((hi (n+j)).const_mul (a (n+j+1)))
        ((hi (n+(j+1))).const_mul (b (n+j+1)))
      have h₂ := integral_add ((hi (n+j)).const_mul (a (n+j+1)) |>.add
        ((hi (n+(j+1))).const_mul (b (n+j+1)))) ((hi (n+(j+2))).const_mul (a (n+j+2)))
      simp only [Pi.add_apply] at h₂
      rw [h₂,h₁]
      simp only [integral_const_mul]
    have hc : c (r+1) i j = (1/2)*c r (i+1) j+0*c r (i+1) (j+1)+(1/2)*c r (i+1) (j+2) := by
      dsimp [c]
      have he (θ : ℝ) : Real.cos θ^(r+1)*Real.cos (((i:ℝ)-j)*θ) =
        (1/2)*(Real.cos θ^r*Real.cos ((((i:ℝ)+1)-j)*θ))+
        (1/2)*(Real.cos θ^r*Real.cos ((((i:ℝ)+1)-(j+2))*θ)) := by
        rw [pow_succ, show (((i:ℝ)+1)-j)*θ = ((i:ℝ)-j)*θ+θ by ring,
          show (((i:ℝ)+1)-(j+2))*θ = ((i:ℝ)-j)*θ-θ by ring,
          Real.cos_add, Real.cos_sub]
        ring
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero]
      simp_rw [he]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [intervalIntegral.integral_const_mul]
      ring
    rw [hc, ← Filter.tendsto_add_atTop_iff_nat 1]
    have ha₁ := ha.comp (Filter.tendsto_add_atTop_nat (j+1))
    have ha₂ := ha.comp (Filter.tendsto_add_atTop_nat (j+2))
    have hb₁ := hb.comp (Filter.tendsto_add_atTop_nat (j+1))
    refine (((ha₁.mul (ih (i+1) j)).add (hb₁.mul (ih (i+1) (j+1)))).add
      (ha₂.mul (ih (i+1) (j+2)))).congr ?_
    intro n
    simpa only [Function.comp_def, Nat.add_assoc] using (hM n).symm

private theorem xuContinuous_diagonal_limit (w : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (a b : ℕ → ℝ)
    (hO : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (hrec : ∀ n x, x*(S (n+1)).eval x =
      a (n+1)*(S n).eval x+b (n+1)*(S (n+1)).eval x+a (n+2)*(S (n+2)).eval x)
    (ha : Filter.Tendsto a Filter.atTop (nhds (1/2 : ℝ)))
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Filter.Tendsto
      (fun n : ℕ => ∫ x in Set.Ioo (-1 : ℝ) 1, f x*(S n).eval x*(S n).eval x*w x ∂volume)
      Filter.atTop (nhds ((∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ))/Real.pi)) := by
  let g (n : ℕ) (x : ℝ) := (S n).eval x*(S n).eval x*w x
  let M (F : ℝ → ℝ) (n : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, F x*g n x ∂volume
  let c (F : ℝ → ℝ) := (∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ))/Real.pi
  have hg (n : ℕ) : IntegrableOn (g n) (Set.Ioo (-1:ℝ) 1) volume :=
    xuIntegrable_weighted (by fun_prop) hw
  have hg1 (n : ℕ) : (∫ x in Set.Ioo (-1:ℝ) 1, |g n x| ∂volume) ≤ 1 := by
    have he : (∫ x in Set.Ioo (-1:ℝ) 1, |g n x| ∂volume) = ∫ x in Set.Ioo (-1:ℝ) 1, g n x ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact abs_of_nonneg (mul_nonneg (mul_self_nonneg _) (hw0 x hx))
    rw [he]
    simpa [g] using le_of_eq (hO n n)
  have hMsub (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G) (n : ℕ) :
      M F n-M G n=M (fun x => F x-G x) n := by
    dsimp [M]
    simp_rw [sub_mul]
    rw [integral_sub (xuIntegrable_weighted hF (hg n)) (xuIntegrable_weighted hG (hg n))]
  have hcsub (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G) :
      c F-c G=c (fun x => F x-G x) := by
    dsimp [c]
    have hI := intervalIntegral.integral_sub (a := 0) (b := Real.pi) (μ := volume)
      (hF.comp Real.continuous_cos |>.intervalIntegrable _ _)
      (hG.comp Real.continuous_cos |>.intervalIntegrable _ _)
    simp only [Function.comp_apply] at hI
    rw [hI, sub_div]
  have hp (P : Polynomial ℝ) :
      Filter.Tendsto (M P.eval) Filter.atTop (nhds (c P.eval)) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      have hM (n : ℕ) : M (P+Q).eval n = M P.eval n+M Q.eval n := by
        simp only [M, Polynomial.eval_add, add_mul]
        rw [integral_add (xuIntegrable_weighted P.continuous (hg n)) (xuIntegrable_weighted Q.continuous (hg n))]
      have hc : c (P+Q).eval = c P.eval+c Q.eval := by
        simp only [c, Polynomial.eval_add]
        have hI := intervalIntegral.integral_add (a := 0) (b := Real.pi) (μ := volume)
          (P.continuous.comp Real.continuous_cos |>.intervalIntegrable _ _)
          (Q.continuous.comp Real.continuous_cos |>.intervalIntegrable _ _)
        simp only [Function.comp_apply] at hI
        rw [hI, add_div]
      rw [hc]
      exact (hP.add hQ).congr (fun n => (hM n).symm)
    | monomial k z =>
      have ht := xuMoment_limit w hw S a b hO hrec ha hb k 0 0
      simp only [Nat.add_zero, Nat.cast_zero, sub_self, zero_mul, Real.cos_zero, mul_one] at ht
      have hM (n : ℕ) : M (Polynomial.monomial k z).eval n =
          z*(∫ x in Set.Ioo (-1:ℝ) 1, x^k*(S n).eval x*(S n).eval x*w x ∂volume) := by
        simp only [M, Polynomial.eval_monomial, g, ← integral_const_mul]
        congr 1
        ext x
        ring
      have hc : c (Polynomial.monomial k z).eval =
        z*((∫ θ in (0:ℝ)..Real.pi, Real.cos θ^k)/Real.pi) := by
        simp only [c, Polynomial.eval_monomial, intervalIntegral.integral_const_mul]
        ring
      rw [hc]
      exact (tendsto_const_nhds.mul ht).congr (fun n => (hM n).symm)
  have ht : Filter.Tendsto (M f) Filter.atTop (nhds (c f)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn (ε/3) (by positivity)
    have hD (n : ℕ) : |M f n-M P.eval n| ≤ ε/3 := by
      rw [hMsub _ _ hf P.continuous]
      apply xuBounded_cross_entry (g n) (fun x => f x-P.eval x) (hg n) (hf.sub P.continuous)
        (ε/3) (by positivity) _ (hg1 n)
      intro x hx
      rw [abs_sub_comm]
      exact (hP x (Set.Ioo_subset_Icc_self hx)).le
    have hC : |c P.eval-c f| ≤ ε/3 := by
      rw [hcsub _ _ P.continuous hf]
      dsimp [c]
      rw [abs_div, abs_of_pos Real.pi_pos]
      apply (div_le_iff₀ Real.pi_pos).mpr
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := Real.pi) (C := ε/3)
        (f := fun t => P.eval (Real.cos t)-f (Real.cos t)) (by
          intro t ht
          rw [Real.norm_eq_abs]
          exact (hP _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩).le)
      simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using h
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hp P) (ε/3) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hN' := hN n hn
    rw [Real.dist_eq] at hN'
    calc
      |M f n-c f| ≤ |M f n-M P.eval n|+|M P.eval n-c P.eval|+|c P.eval-c f| := by
        rw [show M f n-c f = (M f n-M P.eval n+(M P.eval n-c P.eval))+(c P.eval-c f) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ < ε := by linarith [hD n,hN',hC]
  apply ht.congr
  intro n
  dsimp [M,g]
  congr 1
  ext x
  ring

private theorem xuDiagonal_limit_rate (f : ℕ → ℝ) (l C : ℝ) (hC : 0 ≤ C)
    (hlim : Filter.Tendsto f Filter.atTop (nhds l))
    (hd : ∀ k : ℕ, |f (k+1)-f k| ≤ C*(1+Real.log ((k:ℝ)+1))/((k:ℝ)+1)^3) :
    ∀ n : ℕ, 1 ≤ n → |f n-l| ≤ 2*C*(1+Real.log (n:ℝ))/(n:ℝ)^2 := by
  intro n hn
  let N : ℝ := n
  let L := 1+Real.log N
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 1 ≤ L := by
    dsimp [L,N]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]
  have hbound (k : ℕ) :
      |f (n+k+1)-f (n+k)| ≤ (2*C*L/N)*(1/((k:ℝ)+N)-1/((k:ℝ)+N+1)) := by
    let x : ℝ := (k:ℝ)+N
    have hx : 0 < x := by dsimp [x]; positivity
    have hxN : N ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := hd (n+k)
    push_cast at h
    have he : (n:ℝ)+(k:ℝ) = x := by dsimp [x,N]; ring
    rw [he] at h
    refine h.trans ?_
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (x+1)/N by positivity)
    rw [Real.log_div (by positivity : x+1 ≠ 0) hN.ne'] at hlog
    have hlog' : 1+Real.log (x+1) ≤ L+(x+1)/N := by dsimp [L]; linarith
    have hlog'' : L+(x+1)/N ≤ 2*L*((x+1)/N) := by
      have hr : 1 ≤ (x+1)/N := (le_div_iff₀ hN).mpr (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hr)]
    calc
      _ ≤ C*(2*L*((x+1)/N))/(x+1)^3 := by
        gcongr
        exact hlog'.trans hlog''
      _ = (2*C*L/N)*(1/(x+1)^2) := by field_simp <;> ring
      _ ≤ (2*C*L/N)*(1/x-1/(x+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show 1/x-1/(x+1) = 1/(x*(x+1)) by field_simp <;> ring]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
  have ht : Filter.Tendsto (fun k : ℕ => |f (n+k)-f n|) Filter.atTop (nhds |l-f n|) :=
    ((hlim.comp (Filter.tendsto_add_atTop_nat n)).sub tendsto_const_nhds).abs.congr
      (fun k => by rw [Nat.add_comm]; rfl)
  rw [abs_sub_comm]
  apply le_of_tendsto ht
  filter_upwards [] with m
  have he : f (n+m)-f n = ∑ k ∈ Finset.range m, (f (n+k+1)-f (n+k)) := by
    simpa [Nat.add_assoc] using (Finset.sum_range_sub (fun k => f (n+k)) m).symm
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.range m, |f (n+k+1)-f (n+k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, (2*C*L/N)*(1/((k:ℝ)+N)-1/((k:ℝ)+N+1)) :=
      Finset.sum_le_sum (fun k hk => hbound k)
    _ = (2*C*L/N)*(1/N-1/((m:ℝ)+N)) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := Finset.sum_range_sub' (fun k : ℕ => 1/((k:ℝ)+N)) m
      push_cast at h
      simpa [add_assoc,add_comm,add_left_comm] using h
    _ ≤ (2*C*L/N)*(1/N) := by
      apply mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by dsimp [N,L]; ring

private theorem xuRecurrence_limit_of_bounds (a : ℕ → ℝ) (l C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, 2 ≤ n → |a n-l| ≤ C/(n:ℝ)^2) :
    Filter.Tendsto a Filter.atTop (nhds l) := by
  have h : Filter.Tendsto (fun n : ℕ => C/(n:ℝ)^2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Filter.Eventually.of_forall fun n => dist_nonneg
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simpa [Real.dist_eq] using ha n hn

private theorem xuCoefficient_limit (a a₀ : ℕ → ℝ) (l C K q : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h₀ : ∀ n : ℕ, 1 ≤ n → |a₀ n-l| ≤ K/(n:ℝ)^2)
    (h₁ : ∀ n : ℕ, 2 ≤ n → |a n-a₀ n| ≤ C * |q| *Real.log (n:ℝ)/(n:ℝ)^3) :
    Filter.Tendsto a Filter.atTop (nhds l) := by
  apply xuRecurrence_limit_of_bounds a l (C * |q| + K) (by positivity)
  intro n hn
  have hN : 0 < (n:ℝ) := by positivity
  have hlog : Real.log (n:ℝ) ≤ n := by linarith [Real.log_le_sub_one_of_pos hN]
  calc
    _ ≤ |a n-a₀ n|+|a₀ n-l| := abs_sub_le _ _ _
    _ ≤ C * |q| *Real.log (n:ℝ)/(n:ℝ)^3+K/(n:ℝ)^2 :=
      add_le_add (h₁ n hn) (h₀ n (by omega))
    _ ≤ C * |q| *(n:ℝ)/(n:ℝ)^3+K/(n:ℝ)^2 := by gcongr
    _ = _ := by field_simp <;> ring

private theorem xuJacobi_diagonal_limit (α δ : ℝ) (W : ℝ → ℝ)
    (ha : -(1/2:ℝ) ≤ α) (hd : -(1/2:ℝ) ≤ δ) (hW : XuAnalytic W)
    (p : ℝ → ℕ → Polynomial ℝ) (hp : jacobiAngularOrthonormal α δ W p)
    (C q : ℝ) (hC : 0 ≤ C)
    (hstab : ∀ n, 2 ≤ n →
      |jacobiAngularA α δ W p q n-jacobiAngularA α δ W p 0 n| ≤ C * |q| *Real.log (n:ℝ)/(n:ℝ)^3 ∧
      |jacobiAngularB α δ W p q n-jacobiAngularB α δ W p 0 n| ≤ C * |q| *Real.log (n:ℝ)/(n:ℝ)^3) :
    Filter.Tendsto (fun n => jacobiAngularH α δ W p q n n) Filter.atTop (nhds (angularMean W)) := by
  letI : Fact (XuAnalytic W) := ⟨hW⟩
  let w := jacobiAngularWeight α δ W q
  let a := jacobiAngularA α δ W p q
  let b := jacobiAngularB α δ W p q
  let f (x : ℝ) := W (Real.arccos x)
  have hw := xuJacobi_weight_integrable (W := W) α δ q (by linarith) (by linarith)
  have hO (i j : ℕ) : (∫ x in Set.Ioo (-1:ℝ) 1, (p q i).eval x*(p q j).eval x*w x ∂volume) =
      if i=j then 1 else 0 := (hp.2 q i j).2
  have hrec := xuWeighted_normalized_recurrence w hw (p q) (hp.1 q) hO
  have ha' (n : ℕ) : a n = if n=0 then 0 else ∫ x in Set.Ioo (-1:ℝ) 1,
    x*(p q (n-1)).eval x*(p q n).eval x*w x ∂volume := by
    cases n <;> simp [a,jacobiAngularA,w]
  have hb' (n : ℕ) : b n = ∫ x in Set.Ioo (-1:ℝ) 1, x*(p q n).eval x^2*w x ∂volume := rfl
  simp only [← ha',← hb'] at hrec
  have hrec' (n : ℕ) (x : ℝ) : x*(p q (n+1)).eval x =
      a (n+1)*(p q n).eval x+b (n+1)*(p q (n+1)).eval x+a (n+2)*(p q (n+2)).eval x := by
    simpa using congrArg (fun R : Polynomial ℝ => R.eval x) (hrec.1 n)
  obtain ⟨c,K,hc,hK,hclassical⟩ := xuJacobi_coefficients_classical α δ W ha hd hW p hp
  have haL : Filter.Tendsto a Filter.atTop (nhds (1/2:ℝ)) :=
    xuCoefficient_limit a (jacobiAngularA α δ W p 0) (1/2) C K q hC hK.le
      (fun n hn => (hclassical n hn).2.1) (fun n hn => (hstab n hn).1)
  have hbL : Filter.Tendsto b Filter.atTop (nhds 0) :=
    xuCoefficient_limit b (jacobiAngularB α δ W p 0) 0 C K q hC hK.le
      (fun n hn => by simpa using (hclassical n hn).2.2.2.1) (fun n hn => (hstab n hn).2)
  have hf : Continuous f :=
    hW.continuousOn.comp_continuous Real.continuous_arccos (fun x => ⟨Real.arccos_nonneg x,Real.arccos_le_pi x⟩)
  have h := xuContinuous_diagonal_limit w hw (fun x hx => (xuJacobi_weight_positive α δ W q x hx).le)
    (p q) a b hO hrec' haL hbL f hf
  have he : (∫ θ in (0:ℝ)..Real.pi, f (Real.cos θ)) / Real.pi = angularMean W := by
    unfold angularMean
    congr 1
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with θ hθ
    exact congrArg W (Real.arccos_cos hθ.1.le hθ.2)
  rw [he] at h
  exact h


theorem lemma_2_simultaneous_index_differences_at_the_jacobi_weight : _root_.part1 :=
  by
    intro α δ W q₀ ha hd hW hq₀
    obtain ⟨p,hp,hu,hfacts⟩ := xuJacobi_matrix_facts α δ W ha hd hW
    refine ⟨⟨p,hp⟩,?_⟩
    intro p' hp'
    rw [hu p' hp']
    obtain ⟨C,hC,hdec,hdiff,_,_⟩ := hfacts q₀ hq₀
    exact ⟨C,hC,fun i j => ⟨hdec 0 i j (by simpa using hq₀.le),
      xuJacobi_difference_bound α δ W p 0 C (fun i j hij => hdiff 0 i j (by simpa using hq₀.le) hij) i j⟩⟩


theorem lemma_3_propagation_of_simultaneous_differences_and_diagonal : _root_.part2 :=
  by
    intro α δ W q₀ ha hd hW hq₀
    obtain ⟨p,hp,hu,hfacts⟩ := xuJacobi_matrix_facts α δ W ha hd hW
    refine ⟨⟨p,hp⟩,?_⟩
    intro p' hp'
    rw [hu p' hp']
    obtain ⟨C,hC,hdec,hdiff,hflow,hstab⟩ := hfacts q₀ hq₀
    let D := 2*C+62*C^2+C
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨D,hD,?_⟩
    intro q hq
    let H := jacobiAngularH α δ W p
    have hs (i j : ℕ) : H q i j = H q j i := xuJacobi_H_symm α δ W p q i j
    have hf (n : ℕ) := xuDiagonal_flow_pair H q n (hflow q n n).1 (hflow q n n).2
    refine ⟨?_,fun n => (hf n).differentiableAt,?_⟩
    · intro i j
      apply xuJacobi_difference_bound α δ W p q D
      intro i' j' hij
      refine (hdiff q i' j' hq hij).trans ?_
      have hl : 0 ≤ Real.log ((i':ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i'])
      dsimp [D]
      gcongr <;> linarith [sq_nonneg C]
    · intro n hn
      have ht := xuJacobi_diagonal_limit α δ W ha hd hW p hp C q hC.le
        (fun n hn => hstab q n hq hn)
      have hr := xuDiagonal_limit_rate (fun n => H q n n) (angularMean W) C hC.le ht
        (fun k => by simpa [pow_succ, mul_comm] using hdiff q k k hq le_rfl) n hn
      have hd' := xuDiagonal_flow_bound H q C hC hs (fun i j => hdec q i j hq)
        (fun i j hij => hdiff q i j hq hij) hf n hn
      have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      constructor
      · refine hr.trans ?_
        dsimp [jacobiLogFactor,D]
        gcongr <;> linarith [sq_nonneg C]
      · refine hd'.trans ?_
        dsimp [jacobiLogFactor,D]
        gcongr <;> linarith [sq_nonneg C]

