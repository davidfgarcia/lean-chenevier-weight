module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open MeasureTheory

/-- For real $q$ and $x$, this is $w_q(x)=\exp\left(q\log\left(\arcsin(x)/x\right)\right)$ when $x\ne
0$, and $w_q(0)=1$. For $0<|x|\le 1$ the quotient $\arcsin(x)/x$ is positive, so
$w_q(x)=\left(\arcsin(x)/x\right)^q$. For $|x|>1$, Lean takes $\arcsin x$ to be $\pm\frac{\pi}{2}$
according to the sign of $x$. -/
noncomputable def xuWeight (q x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.exp (q * Real.log (Real.arcsin x / x))

/-- For a real $q$, a natural number $n$ and a real polynomial $P$, this says that $P$ is monic of
degree $n$ and that, for every natural $k<n$, the function $P(x)\,x^k\,w_q(x)$ is Lebesgue
integrable on $(-1,1)$ with integral $0$, where $w_q$ is the weight xuWeight. For $n=0$ there is no
integral condition, and the property says exactly that $P=1$. -/
noncomputable def xuMonicOrthogonal (q : ℝ) (n : ℕ) (P : Polynomial ℝ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
  ∀ k : ℕ, k < n →
    IntegrableOn (fun x : ℝ => P.eval x * x ^ k * xuWeight q x) (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * xuWeight q x ∂volume) = 0

/-- For a family of real polynomials $Q_{q,n}$, a real $q$ and a natural $n$, this is the quotient
$\frac{Q_{q,n+1}(1)}{Q_{q,n}(1)}$ of the values at $x=1$ of two consecutive polynomials. It is $0$
by Lean's convention if $Q_{q,n}(1)=0$. -/
noncomputable def xuEndpointRatio (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  (Q q (n + 1)).eval 1 / (Q q n).eval 1

/-- For a family of real polynomials $Q_{q,n}$, a real $q$ and a natural $n$, this is the real number
$1-2\,\frac{Q_{q,n+1}(1)}{Q_{q,n}(1)}$. If $Q_{q,n}(1)=0$, the quotient is $0$ by Lean's convention
and the value is $1$. -/
noncomputable def xuD (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  1 - 2 * xuEndpointRatio Q q n

/-- This is the real function $J(x)=\frac{x}{\sqrt{1-x^2}\,\arcsin x}+\frac{1}{(\arcsin
x)^2}-\frac{1}{x^2}-1-\frac{2}{\pi\sqrt{1-x^2}}$. Lean sets every quotient with denominator $0$
equal to $0$, so $J(0)=-1-\frac{2}{\pi}$ and $J(\pm 1)=\frac{4}{\pi^2}-2$. For $|x|>1$, Lean takes
the square root of the negative number to be $0$ and $\arcsin x$ to be $\pm\frac{\pi}{2}$ according
to the sign of $x$. -/
noncomputable def xuJStar (x : ℝ) : ℝ :=
  x / (Real.sqrt (1 - x ^ 2) * Real.arcsin x) +
  1 / (Real.arcsin x) ^ 2 - 1 / x ^ 2 - 1 -
  2 / (Real.pi * Real.sqrt (1 - x ^ 2))

/-- This is the real constant $\frac{\gamma+4\log
2}{\pi^2}+\frac{1}{2\pi}\int_0^1\frac{J(x)}{\sqrt{1-x^2}}\,dx$, where $\gamma$ is the
Euler-Mascheroni constant and $J$ is the function xuJStar. The integral is a Lebesgue integral over
the open interval $(0,1)$, and Lean would give it the value $0$ if the integrand were not
integrable. -/
noncomputable def xuClin : ℝ :=
  (Real.eulerMascheroniConstant + 4 * Real.log 2) / Real.pi ^ 2 +
  (1 / (2 * Real.pi)) *
    (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x / Real.sqrt (1 - x ^ 2) ∂volume)

/-- For real $q$ and $x$, this is $(1-x)\,w_q(x)$, where $w_q$ is the weight xuWeight. It is positive on
$(-1,1)$. -/
noncomputable def xuTiltedWeight (q x : ℝ) : ℝ :=
  (1 - x) * xuWeight q x

/-- For real polynomials $p_{q,n}$ and real numbers $a_n(q)$, $b_n(q)$, indexed by all real $q$ and
natural $n$, this says that each $p_{q,n}$ has degree $n$ and positive leading coefficient, and that
for each $q$ the $p_{q,n}$ are orthonormal on $(-1,1)$ for the weight $(1-x)\,w_q(x)$, with all
products $p_{q,i}\,p_{q,j}$ times the weight integrable. It also requires $a_0(q)=0$ and $a_n(q)>0$
for $n\ge 1$. Finally it requires the polynomial identity
$x\,p_{q,n}=a_{n+1}(q)\,p_{q,n+1}+b_n(q)\,p_{q,n}+a_n(q)\,p_{q,n-1}$ for all $n$, with the last term
omitted when $n=0$. -/
noncomputable def xuTiltedRecurrence
    (p : ℝ → ℕ → Polynomial ℝ) (a b : ℝ → ℕ → ℝ) : Prop :=
  (∀ q : ℝ, ∀ n : ℕ,
    (p q n).natDegree = n ∧ 0 < (p q n).leadingCoeff) ∧
  (∀ q : ℝ, ∀ i j : ℕ,
    IntegrableOn
      (fun x : ℝ => (p q i).eval x * (p q j).eval x * xuTiltedWeight q x)
      (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1,
      (p q i).eval x * (p q j).eval x * xuTiltedWeight q x ∂volume) =
      (if i = j then 1 else 0)) ∧
  (∀ q : ℝ, a q 0 = 0) ∧
  (∀ q : ℝ, ∀ n : ℕ, 1 ≤ n → 0 < a q n) ∧
  (∀ q : ℝ, ∀ n : ℕ,
    Polynomial.X * p q n =
      Polynomial.C (a q (n + 1)) * p q (n + 1) +
      Polynomial.C (b q n) * p q n +
      (if n = 0 then 0 else Polynomial.C (a q n) * p q (n - 1)))

def part1 : Prop :=
  (∃ Q : ℝ → ℕ → Polynomial ℝ,
    ∀ q : ℝ, ∀ n : ℕ,
      xuMonicOrthogonal q n (Q q n) ∧ 0 < (Q q n).eval 1) ∧
  (∃ (p : ℝ → ℕ → Polynomial ℝ) (a b : ℝ → ℕ → ℝ),
    xuTiltedRecurrence p a b) ∧
  IntegrableOn (fun x : ℝ => xuJStar x / Real.sqrt (1 - x ^ 2))
    (Set.Ioo 0 1) volume ∧
  (∀ (Q p : ℝ → ℕ → Polynomial ℝ) (a b : ℝ → ℕ → ℝ),
    (∀ q : ℝ, ∀ n : ℕ,
      xuMonicOrthogonal q n (Q q n) ∧ 0 < (Q q n).eval 1) →
    xuTiltedRecurrence p a b →
    (∀ q : ℝ, ∀ n : ℕ, 1 ≤ n →
      (a q n)^2 = (1 / 4 : ℝ) * (1 - (xuD Q q n)^2) ∧
      b q n = (1 / 2 : ℝ) * (xuD Q q n - xuD Q q (n + 1))) ∧
    (∀ q₀ : ℝ, 0 < q₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
          |a q n - a 0 n -
            q / (4 * (n : ℝ)^3) *
              (Real.log (n : ℝ) / Real.pi^2 + xuClin)| ≤
            C * |q| * (Real.log (n : ℝ))^2 / (n : ℝ)^4) ∧
    (∀ q : ℝ, q ≠ 0 →
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
        ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
          |q| / Real.pi^2 - ε <
            (n : ℝ)^3 * |b q n - b 0 n| / Real.log (n : ℝ)))


end
public section
open MeasureTheory

private theorem xuWeight_pos (q x : ℝ) : 0 < xuWeight q x := by
  unfold xuWeight
  split <;> positivity

private theorem xuWeight_continuous (q : ℝ) : Continuous (xuWeight q) := by
  have hpos (x : ℝ) : 0 < Real.sinc (Real.arcsin x) := by
    apply Real.sinc_pos; rw [abs_lt]
    constructor <;> linarith [Real.arcsin_le_pi_div_two x,
      Real.neg_pi_div_two_le_arcsin x, Real.pi_pos]


  have hcont : ContinuousOn (xuWeight q) (Set.Icc (-1) 1) := by
    have hc : Continuous (fun x : ℝ =>
        Real.exp (q * Real.log (Real.sinc (Real.arcsin x))⁻¹)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (((Real.continuous_sinc.comp Real.continuous_arcsin).inv₀
          (fun x => (hpos x).ne')).log (fun x => inv_ne_zero (hpos x).ne')))
    apply hc.continuousOn.congr; intro x hx
    by_cases h : x = 0
    · simp [h, xuWeight]
    · dsimp only
      rw [xuWeight, ite_eq_right h, Real.sinc_of_ne_zero (Real.arcsin_eq_zero_iff.not.mpr h),
        Real.sin_arcsin hx.1 hx.2, inv_div]
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases hx : x = 0
  · subst x
    exact hcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  · have hne : Real.arcsin x / x ≠ 0 := div_ne_zero
      (Real.arcsin_eq_zero_iff.not.mpr hx) hx
    have hc : ContinuousAt (fun y : ℝ => Real.exp (q * Real.log (Real.arcsin y / y))) x :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul ((Real.continuous_arcsin.continuousAt.div continuousAt_id hx).log hne))
    apply hc.congr
    filter_upwards [IsOpen.eventually_mem isOpen_compl_singleton (show x ∈ ({0} : Set ℝ)ᶜ from hx)] with y hy
    simp [xuWeight, show y ≠ 0 from hy]

private theorem xuJStar_bound (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : |xuJStar x| ≤ 5 := by
  let t := Real.arcsin x; let c := Real.sqrt (1 - x ^ 2)
  have hx0 := hx.1; have hx1 := hx.2
  have ht : 0 < t := Real.arcsin_pos.mpr hx0
  have ht' : t < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hx1
  have hs : Real.sin t = x := Real.sin_arcsin (by linarith) hx1.le
  have hc : Real.cos t = c := Real.cos_arcsin x
  have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hp := Real.pi_pos; have hp4 := Real.pi_lt_four
  have hlow : 2 / Real.pi * t ≤ x := by
    rw [← hs]; exact Real.mul_le_sin ht.le ht'.le
  have hhigh : x ≤ t := hs ▸ Real.sin_le ht.le
  have ht2 : t / 2 ≤ x := by
    have h : 1 / 2 ≤ 2 / Real.pi := by
      apply (le_div_iff₀ hp).2; linarith
    nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  have hcube : t - x ≤ t ^ 3 / 6 := by
    linarith [Real.sin_ge_sub_cube ht.le]
  have ha0 : 0 ≤ (x / t - 2 / Real.pi) / c := by
    apply div_nonneg _ hc0.le; exact sub_nonneg.mpr ((le_div_iff₀ ht).2 (by linarith))
  have ha2 : (x / t - 2 / Real.pi) / c ≤ 2 := by
    apply (div_le_iff₀ hc0).2
    by_cases htsmall : t ≤ 1 / 2
    · have hc' : 1 / 2 ≤ c := by
        rw [← hc]; nlinarith [Real.one_sub_sq_div_two_le_cos (x := t), sq_nonneg (t - 1 / 2)]
      have hxt : x / t ≤ 1 := (div_le_iff₀ ht).2 (by linarith)
      have : 0 < 2 / Real.pi := by positivity
      linarith
    · have hcos : 1 - 2 / Real.pi * t ≤ c := hc ▸ Real.one_sub_mul_le_cos ht.le ht'.le
      have h : x - 2 / Real.pi * t ≤ 2 * c * t := by
        nlinarith [mul_nonneg hc0.le (show 0 ≤ 2 * t - 1 by linarith)]
      calc
        x / t - 2 / Real.pi = (x - 2 / Real.pi * t) / t := by field_simp
        _ ≤ 2 * c := (div_le_iff₀ ht).2 h
  have hb0 : 0 ≤ 1 / x ^ 2 - 1 / t ^ 2 := by
    apply sub_nonneg.mpr; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hb2 : 1 / x ^ 2 - 1 / t ^ 2 ≤ 2 := by
    have hmul : (t - x) * (t + x) ≤ (t ^ 3 / 6) * (2 * t) :=
      mul_le_mul hcube (by linarith) (by linarith) (by positivity)
    have hsq : t ^ 2 / 4 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ x - t / 2 by linarith)
        (show 0 ≤ x + t / 2 by positivity)]
    have hmul2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg t); field_simp
    nlinarith
  have heq : xuJStar x = (x / t - 2 / Real.pi) / c -
      (1 / x ^ 2 - 1 / t ^ 2) - 1 := by
    unfold xuJStar
    change x / (c * t) + 1 / t ^ 2 - 1 / x ^ 2 - 1 -
      2 / (Real.pi * c) = _
    ring
  rw [heq, abs_le]
  constructor <;> linarith

private theorem xuJStar_integrable :
    IntegrableOn (fun x : ℝ => xuJStar x / Real.sqrt (1 - x ^ 2)) (Set.Ioo 0 1) volume := by
  have hi : IntegrableOn (fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹)
      (Set.Ioo 0 1) volume := by
    refine (show IntegrableOn (fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹) (Set.Ioc (-1) 1) volume from ?_).mono_set ?_
    · simpa only [Real.sqrt_inv] using Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.1
    · intro x hx
      exact ⟨by linarith [hx.1], hx.2.le⟩
  refine (hi.const_mul 5).mono' (by apply Measurable.aestronglyMeasurable; unfold xuJStar; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith [hx.1,hx.2])
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (xuJStar_bound x hx) (inv_nonneg.mpr hs.le)

private theorem xuIntegral_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    IntegrableOn f (Set.Ioo (-1 : ℝ) 1) volume :=
  hf.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private theorem xuIntegral_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f x)
    (hp : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < f x) :
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume := by
  have hi := xuIntegral_continuous f hf
  have hn' : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx; exact hn x hx
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn') ?_; intro he
  have ha := (setIntegral_eq_zero_iff_of_nonneg_ae hn' hi).mp he.symm
  have hz := Measure.eqOn_open_of_ae_eq ha isOpen_Ioo hf.continuousOn continuous_zero.continuousOn
  obtain ⟨x, hx, hxp⟩ := hp; exact hxp.ne' (hz hx)

open Polynomial in
private theorem xuExists_nonroot (P : Polynomial ℝ) (hP : P ≠ 0) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, P.eval x ≠ 0 := by
  by_contra! h
  exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1))
    (P.finite_setOfPred_isRoot hP |>.subset (fun x hx => h x hx))

open Polynomial in
private theorem xuOrthogonal_lower {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : ∀ k : ℕ, k < n →
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * xuWeight q x) (Set.Ioo (-1) 1) volume ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * xuWeight q x ∂volume) = 0)
    (R : Polynomial ℝ) (hR : R.natDegree < n) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * R.eval x * xuWeight q x ∂volume = 0 := by
  have hsum (x : ℝ) : R.eval x = ∑ k ∈ Finset.range n, R.coeff k * x ^ k := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' hR]
    simp [eval_finsetSum]
  calc
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
        ∑ k ∈ Finset.range n, R.coeff k * (P.eval x * x ^ k * xuWeight q x) ∂volume := by
        congr 1; ext x
        rw [hsum, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl
        intro k hk; ring
    _ = ∑ k ∈ Finset.range n, R.coeff k *
          (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * xuWeight q x ∂volume) := by
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · intro k hk
          exact (hP k (Finset.mem_range.mp hk)).1.const_mul _
    _ = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [(hP k (Finset.mem_range.mp hk)).2, mul_zero]

open Polynomial in
private theorem xuOrthogonal_unique {q : ℝ} {n : ℕ} {P R : Polynomial ℝ}
    (hP : xuMonicOrthogonal q n P) (hR : xuMonicOrthogonal q n R) : P = R := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_monic_natDegree_zero hP.1 hP.2.1,
      eq_one_of_monic_natDegree_zero hR.1 hR.2.1]
  · have hp : IsMonicOfDegree P n := ⟨hP.2.1, hP.1⟩
    have hr : IsMonicOfDegree R n := ⟨hR.2.1, hR.1⟩
    have hd := hp.natDegree_sub_lt hn hr; let S := P - R
    have h1 := xuOrthogonal_lower hP.2.2 S hd; have h2 := xuOrthogonal_lower hR.2.2 S hd
    have hi : ∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x ^ 2 * xuWeight q x ∂volume = 0 := by
      have he : (fun x : ℝ => S.eval x ^ 2 * xuWeight q x) =
          fun x => P.eval x * S.eval x * xuWeight q x - R.eval x * S.eval x * xuWeight q x := by
        ext x; simp [S]
        ring
      rw [he, integral_sub, h1, h2, sub_zero]
      · apply xuIntegral_continuous
        exact (P.continuous.mul S.continuous).mul (xuWeight_continuous q)
      · apply xuIntegral_continuous
        exact (R.continuous.mul S.continuous).mul (xuWeight_continuous q)
    by_contra hne
    have hs : S ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot S hs
    have hp' := xuIntegral_pos (fun x => S.eval x ^ 2 * xuWeight q x)
      ((S.continuous.pow 2).mul (xuWeight_continuous q))
      (fun y hy => mul_nonneg (sq_nonneg _) (xuWeight_pos q y).le)
      ⟨x, hx, mul_pos (sq_pos_of_ne_zero hxs) (xuWeight_pos q x)⟩
    linarith

open Polynomial in
private theorem xuOrthogonal_no_root_right {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal q n P) {a : ℝ} (ha : 1 ≤ a) :
    P.eval a ≠ 0 := by
  intro hz; obtain ⟨R, hR⟩ := (dvd_iff_isRoot).2 (show P.IsRoot a from hz)
  have hr : R ≠ 0 := by
    intro h; exact hP.1.ne_zero (by rw [hR, h, mul_zero])
  have hd : R.natDegree < n := by
    rw [← hP.2.1, hR, natDegree_mul (X_sub_C_ne_zero a) hr, natDegree_X_sub_C]; omega
  have h0 := xuOrthogonal_lower hP.2.2 R hd
  have he : (fun x : ℝ => (a - x) * R.eval x ^ 2 * xuWeight q x) =
      fun x => -(P.eval x * R.eval x * xuWeight q x) := by
    ext x
    conv_rhs => rw [hR]
    simp; ring
  have hzero : ∫ x in Set.Ioo (-1 : ℝ) 1, (a - x) * R.eval x ^ 2 * xuWeight q x ∂volume = 0 := by
    rw [he, integral_neg, h0, neg_zero]
  obtain ⟨x, hx, hxs⟩ := xuExists_nonroot R hr
  have hpos := xuIntegral_pos (fun x => (a - x) * R.eval x ^ 2 * xuWeight q x)
    (((continuous_const.sub continuous_id).mul (R.continuous.pow 2)).mul (xuWeight_continuous q))
    (fun y hy => mul_nonneg (mul_nonneg (by linarith [hy.2]) (sq_nonneg _)) (xuWeight_pos q y).le)
    ⟨x, hx, mul_pos (mul_pos (by linarith [hx.2]) (sq_pos_of_ne_zero hxs)) (xuWeight_pos q x)⟩
  linarith

open Polynomial in
private theorem xuOrthogonal_endpoint_pos {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal q n P) : 0 < P.eval 1 := by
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
    exact xuOrthogonal_no_root_right hP ha.1 hzero

open Polynomial in
private theorem xuOrthogonal_exists (q : ℝ) (n : ℕ) :
    ∃ P : Polynomial ℝ, xuMonicOrthogonal q n P := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by simp [xuMonicOrthogonal]⟩
  have hi (P : Polynomial ℝ) (k : ℕ) :
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * xuWeight q x) (Set.Ioo (-1) 1) volume :=
    xuIntegral_continuous _ ((P.continuous.mul (continuous_id.pow k)).mul (xuWeight_continuous q))
  let B : Polynomial ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun P i => ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ (i : ℕ) * xuWeight q x ∂volume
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
        (∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ k * xuWeight q x ∂volume) = 0 :=
      congrFun hv ⟨k, hk⟩
    have h0 := xuOrthogonal_lower (fun k hk => ⟨hi (S v) k, hz k hk⟩) (S v) (hs v)
    by_contra hne
    have hS : S v ≠ 0 := by
      intro h; apply hne
      apply hsinj; simpa using h
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot (S v) hS
    have hp := xuIntegral_pos (fun x => (S v).eval x * (S v).eval x * xuWeight q x)
      (((S v).continuous.mul (S v).continuous).mul (xuWeight_continuous q))
      (fun y hy => mul_nonneg (mul_self_nonneg _) (xuWeight_pos q y).le)
      ⟨x, hx, mul_pos (mul_self_pos.mpr hxs) (xuWeight_pos q x)⟩
    linarith
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hainj) (B (X ^ n))
  let P : Polynomial ℝ := X ^ n - S v
  have hmonic : IsMonicOfDegree P n := (isMonicOfDegree_X_pow ℝ n).sub (hs v)
  have hz : B P = 0 := by
    rw [show P = X ^ n - S v from rfl, map_sub]; exact sub_eq_zero.mpr hv.symm
  exact ⟨P, hmonic.monic, hmonic.natDegree_eq, fun k hk => ⟨hi P k, congrFun hz ⟨k,hk⟩⟩⟩

open Polynomial in
private theorem xuIntegral_iterate_derivative (F G : Polynomial ℝ) (n : ℕ)
    (hF : ∀ j < n, (derivative^[j] F).eval (-1) = 0 ∧ (derivative^[j] F).eval 1 = 0)
    (hG : derivative^[n] G = 0) :
    ∫ x in (-1 : ℝ)..1, G.eval x * (derivative^[n] F).eval x = 0 := by
  induction n generalizing G with
  | zero =>
      have he : G = 0 := hG; simp [he]
  | succ n ih =>
      have hFn := hF n (Nat.lt_succ_self n); let H := derivative^[n] F
      have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := (-1 : ℝ)) (b := 1) G.continuous.continuousOn H.continuous.continuousOn
        (fun x _ => G.hasDerivAt x) (fun x _ => H.hasDerivAt x)
        (G.derivative.continuous.intervalIntegrable _ _)
        (H.derivative.continuous.intervalIntegrable _ _)
      rw [Function.iterate_succ_apply']; change (∫ x in (-1 : ℝ)..1, G.eval x * H.derivative.eval x) = 0
      rw [he, show H.eval (-1) = 0 from hFn.1, show H.eval 1 = 0 from hFn.2,
        mul_zero, mul_zero, sub_self, ih G.derivative (fun j hj => hF j (by omega))
          (by simpa only [Function.iterate_succ_apply] using hG), sub_zero]

open Polynomial in
private theorem xuRodrigues_endpoint (n : ℕ) :
    ∃ P : Polynomial ℝ, xuMonicOrthogonal 0 n P ∧
      P.eval 1 = 2 ^ n * (n.factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ) := by
  let F : Polynomial ℝ := (X - C 1) ^ n * (X - C (-1)) ^ n
  let R : Polynomial ℝ := derivative^[n] F
  let c : ℝ := (n.factorial : ℝ) / ((2 * n).factorial : ℝ)
  let P : Polynomial ℝ := C c * R
  have hFm : F.Monic := ((monic_X_sub_C (1 : ℝ)).pow n).mul ((monic_X_sub_C (-1 : ℝ)).pow n)
  have hFd : F.natDegree = 2 * n := by
    dsimp [F]
    rw [natDegree_mul (((monic_X_sub_C (1 : ℝ)).pow n).ne_zero)
      (((monic_X_sub_C (-1 : ℝ)).pow n).ne_zero), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hRc : R.coeff n = ((2 * n).descFactorial n : ℝ) := by
    dsimp [R]
    rw [coeff_iterate_derivative, show n + n = 2 * n by omega, ← hFd, hFm.coeff_natDegree,
      nsmul_eq_mul, mul_one, hFd]
  have hRd : R.natDegree ≤ n := by
    have h := natDegree_iterate_derivative F n; rw [hFd] at h
    dsimp [R]; omega
  have hc : c * ((2 * n).descFactorial n : ℝ) = 1 := by
    have h := Nat.factorial_mul_descFactorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    have h' : (n.factorial : ℝ) * ((2 * n).descFactorial n : ℝ) = ((2 * n).factorial : ℝ) := by exact_mod_cast h
    dsimp [c]; field_simp
    exact h'
  have hPm : IsMonicOfDegree P n := (isMonicOfDegree_iff P n).2
    ⟨(natDegree_C_mul_le _ _).trans hRd, by rw [show P = C c * R from rfl, coeff_C_mul, hRc, hc]⟩
  have hvanish (a : ℝ) (j : ℕ) (hj : j < n) (ha : (X - C a) ^ n ∣ F) :
      (derivative^[j] F).eval a = 0 := by
    apply eval_eq_zero_of_dvd_of_eval_eq_zero (pow_sub_dvd_iterate_derivative_of_pow_dvd j ha)
    simp [zero_pow (show n - j ≠ 0 by omega)]
  have hF (j : ℕ) (hj : j < n) :
      (derivative^[j] F).eval (-1) = 0 ∧ (derivative^[j] F).eval 1 = 0 :=
    ⟨hvanish (-1) j hj (dvd_mul_left _ _), hvanish 1 j hj (dvd_mul_right _ _)⟩
  have hweight : ∀ x : ℝ, xuWeight 0 x = 1 := by
    intro x; unfold xuWeight
    split <;> simp
  have horth : xuMonicOrthogonal 0 n P := by
    refine ⟨hPm.monic, hPm.natDegree_eq, ?_⟩; intro k hk
    refine ⟨xuIntegral_continuous _ ((P.continuous.mul (continuous_id.pow k)).mul (xuWeight_continuous 0)), ?_⟩
    have hi := xuIntegral_iterate_derivative F ((X : Polynomial ℝ)^k) n hF
      (iterate_derivative_eq_zero (by simpa using hk))
    simp only [eval_pow, eval_X] at hi
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at hi
    simp_rw [hweight, mul_one, show P = C c * R from rfl, eval_mul, eval_C, mul_assoc]
    rw [integral_const_mul, show (fun x : ℝ => R.eval x * x ^ k) =
      fun x => x ^ k * (derivative^[n] F).eval x from funext (fun x => mul_comm _ _), hi, mul_zero]
  have hRe : R.eval 1 = (n.factorial : ℝ) * 2 ^ n := by
    dsimp [R, F]
    rw [iterate_derivative_mul, eval_finsetSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
    · rw [Nat.choose_zero_right, one_smul, Nat.sub_zero, Function.iterate_zero_apply,
        iterate_derivative_X_sub_pow_self, eval_mul, eval_natCast, eval_pow, eval_sub, eval_X, eval_C]
      ring
    · intro j hj hj0
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [eval_smul, eval_mul, iterate_derivative_X_sub_pow, eval_smul, eval_pow, eval_sub, eval_X,
        eval_C, sub_self, show n - (n - j) = j by omega, zero_pow hj0, smul_zero,
        zero_mul, smul_zero]
  refine ⟨P, horth, ?_⟩; change (C c * R).eval 1 = _
  rw [eval_mul, eval_C, hRe]; dsimp [c]
  ring

open Polynomial in
private theorem xuLegendre_endpoint {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal 0 n P) :
    P.eval 1 = 2 ^ n * (n.factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ) := by
  obtain ⟨R, hR, he⟩ := xuRodrigues_endpoint n; rw [xuOrthogonal_unique hP hR, he]

private theorem xuD_zero (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n)) (n : ℕ) :
    xuD Q 0 n = -1 / (2 * (n : ℝ) + 1) := by
  unfold xuD xuEndpointRatio
  rw [xuLegendre_endpoint (hQ (n + 1)), xuLegendre_endpoint (hQ n),
    show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ (2 * n + 1),
    Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ]
  push_cast; have hn : 0 < (n.factorial : ℝ) := by positivity
  have hm : 0 < ((2 * n).factorial : ℝ) := by positivity
  field_simp; ring

private theorem xuTaylor_bound (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (q M : ℝ) (hM : 0 ≤ M)
    (h : ∀ v ∈ Set.uIcc 0 q, |deriv (deriv f) v| ≤ M) :
    |f q - f 0 - q * deriv f 0| ≤ M * |q| ^ 2 := by
  have habs (v : ℝ) (hv : v ∈ Set.uIcc 0 q) : |v| ≤ |q| := by
    rcases Set.mem_uIcc.mp hv with h' | h'
    · rw [abs_of_nonneg h'.1, abs_of_nonneg (h'.1.trans h'.2)]
      exact h'.2
    · rw [abs_of_nonpos h'.2, abs_of_nonpos (h'.1.trans h'.2)]
      linarith [h'.1]
  have hb (v : ℝ) (hv : v ∈ Set.uIcc 0 q) : |deriv f v - deriv f 0| ≤ M * |q| := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f)
      (fun x _ => hf' x) (fun x hx => by simpa only [Real.norm_eq_abs] using h x hx)
      (convex_uIcc (0 : ℝ) q) Set.left_mem_uIcc hv
    exact (by simpa only [Real.norm_eq_abs, sub_zero] using hh :
      |deriv f v - deriv f 0| ≤ M * |v|).trans (mul_le_mul_of_nonneg_left (habs v hv) hM)
  let g := fun v : ℝ => f v - v * deriv f 0
  have hg (v : ℝ) : HasDerivAt g (deriv f v - deriv f 0) v := by
    have hlin : HasDerivAt (fun y : ℝ => y * deriv f 0) (deriv f 0) v := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id v).mul_const (deriv f 0)
    exact (hf v).hasDerivAt.sub hlin
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v (_ : v ∈ Set.uIcc 0 q) => (hg v).hasDerivWithinAt)
    (fun v hv => by simpa only [Real.norm_eq_abs] using hb v hv)
    (convex_uIcc (0 : ℝ) q) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [g, Real.norm_eq_abs, zero_mul, sub_zero] at hh
  rw [show f q - f 0 - q * deriv f 0 = f q - q * deriv f 0 - f 0 by ring, pow_two, ← mul_assoc]
  exact hh

private theorem xuMoment_smooth (k : ℕ) :
    ContDiff ℝ 2 (fun q : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k * xuWeight q x ∂volume) := by
  let g : ℝ → ℝ × ℝ := fun x => (x, Real.log (xuWeight 1 x))
  have hg : Continuous g := continuous_id.prodMk ((xuWeight_continuous 1).log
    (fun x => (xuWeight_pos 1 x).ne'))
  let μ₀ := volume.restrict (Set.Ioo (-1 : ℝ) 1); let μ := Measure.map g μ₀
  let K := g '' Set.Icc (-1 : ℝ) 1; have hK : IsCompact K := isCompact_Icc.image hg
  let _ : IsFiniteMeasure μ₀ := Real.isFiniteMeasure_restrict_Ioo _ _
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μ₀ g
  have hae : ∀ᵐ y ∂μ, y ∈ K := by
    apply (ae_map_iff hg.measurable.aemeasurable hK.measurableSet).2
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo] with x hx
    exact ⟨x, Set.Ioo_subset_Icc_self hx, rfl⟩
  let F : ℝ → ℝ × ℝ → ℝ := fun q y => y.1 ^ k * Real.exp (q * y.2)
  have hF : ContDiff ℝ 2 (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hI := hF.parametric_integral (μ := μ) hK (Set.Subset.rfl : K ⊆ K) (measure_ne_top μ K)
  have he : (fun q : ℝ => ∫ y in K, F q y ∂μ) =
      fun q : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k * xuWeight q x ∂volume := by
    ext q; rw [Measure.restrict_eq_self_of_ae_mem hae]
    rw [show μ = Measure.map g μ₀ from rfl, integral_map hg.measurable.aemeasurable]
    · congr 1
      ext x; dsimp [F, g, xuWeight]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx, Real.log_exp]
    · have hc : Continuous (F q) := by dsimp [F]; fun_prop
      exact hc.aestronglyMeasurable
  rwa [he] at hI

private theorem xuDet_smooth {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, ContDiff ℝ 2 (fun q => M q i j)) :
    ContDiff ℝ 2 (fun q => (M q).det) := by
  simp only [Matrix.det_apply']; apply ContDiff.sum
  intro σ hσ; apply contDiff_const.mul
  exact contDiff_prod (fun i _ => h (σ i) i)

open Polynomial in
private theorem xuEndpoint_smooth (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (n : ℕ) :
    ContDiff ℝ 2 (fun q => (Q q n).eval 1) := by
  classical
  by_cases hn : n = 0
  · subst n
    have h : ∀ q, Q q 0 = 1 := fun q =>
      eq_one_of_monic_natDegree_zero (hQ q 0).1 (hQ q 0).2.1
    simp_rw [h, eval_one]; exact contDiff_const
  let mom (q : ℝ) (k : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k * xuWeight q x ∂volume
  let M (q : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => mom q ((i : ℕ) + (j : ℕ))
  let b (q : ℝ) (i : Fin n) := -mom q (n + (i : ℕ)); let E := degreeLTEquiv ℝ n
  let S (v : Fin n → ℝ) : Polynomial ℝ := (E.symm v).val
  have hs (v : Fin n → ℝ) : (S v).natDegree < n := by
    by_cases hz : S v = 0
    · simp [hz, Nat.pos_of_ne_zero hn]
    · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.mp (E.symm v).property)
  have hsinj : Function.Injective S := by
    intro v w h; apply E.symm.injective
    exact Subtype.ext h
  have hev (v : Fin n → ℝ) (x : ℝ) :
      (S v).eval x = ∑ j : Fin n, v j * x ^ (j : ℕ) := by
    simpa [S, E] using eval_eq_sum_degreeLTEquiv (E.symm v).property x
  have hi (q : ℝ) (P : Polynomial ℝ) (k : ℕ) :
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * xuWeight q x) (Set.Ioo (-1) 1) volume :=
    xuIntegral_continuous _ ((P.continuous.mul (continuous_id.pow k)).mul (xuWeight_continuous q))
  have hmul (q : ℝ) (v : Fin n → ℝ) (i : Fin n) :
      (M q).mulVec v i = ∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ (i : ℕ) * xuWeight q x ∂volume := by
    simp_rw [Matrix.mulVec, dotProduct, M, mom, hev, Finset.sum_mul]; rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj; rw [← integral_mul_const]
      congr 1; ext x
      rw [pow_add]; ring
    · intro j hj
      apply xuIntegral_continuous
      exact (((continuous_const.mul (continuous_id.pow _)).mul (continuous_id.pow _)).mul
        (xuWeight_continuous q))
  have hinj (q : ℝ) : Function.Injective (M q).mulVec := by
    change Function.Injective (M q).mulVecLin; refine (injective_iff_map_eq_zero (M q).mulVecLin).2 ?_
    intro v hv
    have hz (k : ℕ) (hk : k < n) :
        (∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ k * xuWeight q x ∂volume) = 0 := by
      rw [← hmul q v ⟨k,hk⟩]; exact congrFun hv ⟨k,hk⟩
    have h0 := xuOrthogonal_lower (fun k hk => ⟨hi q (S v) k, hz k hk⟩) (S v) (hs v)
    by_contra hne
    have hS : S v ≠ 0 := by
      intro h; apply hne
      apply hsinj; simpa [S, E] using h
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot (S v) hS
    have hp := xuIntegral_pos (fun x => (S v).eval x * (S v).eval x * xuWeight q x)
      (((S v).continuous.mul (S v).continuous).mul (xuWeight_continuous q))
      (fun y hy => mul_nonneg (mul_self_nonneg _) (xuWeight_pos q y).le)
      ⟨x, hx, mul_pos (mul_self_pos.mpr hxs) (xuWeight_pos q x)⟩
    linarith
  have hd (q : ℝ) : (M q).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (hinj q)))
  let c (q : ℝ) (i : Fin n) := (Matrix.cramer (M q) (b q) i) / (M q).det
  have hc (q : ℝ) : (M q).mulVec (c q) = b q := by
    rw [show c q = (M q).det⁻¹ • Matrix.cramer (M q) (b q) by
      ext i; simp [c, div_eq_mul_inv, mul_comm], Matrix.mulVec_smul,
      Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ (hd q), one_smul]
  have he (q : ℝ) : (Q q n).eval 1 = 1 + ∑ i, c q i := by
    let R := Q q n - X ^ n
    have hr := (show IsMonicOfDegree (Q q n) n from ⟨(hQ q n).2.1,(hQ q n).1⟩).natDegree_sub_X_pow hn
    have hr' : R ∈ degreeLT ℝ n :=
      mem_degreeLT.mpr ((degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hr))
    let v := E ⟨R, hr'⟩; have hSr : S v = R := by simp [S, v, E]
    have hv : (M q).mulVec v = b q := by
      ext i; rw [hmul, hSr]
      simp only [R, eval_sub, eval_pow, eval_X, sub_mul]
      have hInt : Integrable (fun x : ℝ => x ^ n * x ^ (i : ℕ) * xuWeight q x)
          (volume.restrict (Set.Ioo (-1) 1)) :=
        xuIntegral_continuous _ (((continuous_id.pow n).mul (continuous_id.pow (i : ℕ))).mul (xuWeight_continuous q))
      rw [integral_sub (hi q (Q q n) i) hInt, ((hQ q n).2.2 i i.isLt).2, zero_sub]; simp only [b, mom, pow_add]
    have hvc : v = c q := hinj q (hv.trans (hc q).symm); have h := hev v 1
    rw [hSr, hvc] at h; simp [R] at h
    linarith
  have hM (i j : Fin n) : ContDiff ℝ 2 (fun q => M q i j) := xuMoment_smooth _
  have hb (i : Fin n) : ContDiff ℝ 2 (fun q => b q i) := (xuMoment_smooth _).neg
  have hcramer (i : Fin n) : ContDiff ℝ 2 (fun q => Matrix.cramer (M q) (b q) i) := by
    simp only [Matrix.cramer_apply]; apply xuDet_smooth
    intro j k
    by_cases h : k = i
    · subst k
      simpa only [Matrix.updateCol_self] using hb j
    · simpa only [Matrix.updateCol_ne h] using hM j k
  have hcs (i : Fin n) : ContDiff ℝ 2 (fun q => c q i) :=
    (hcramer i).div (xuDet_smooth M hM) hd
  simp_rw [he]; exact contDiff_const.add (ContDiff.sum (fun i _ => hcs i))

private theorem xuD_smooth (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (n : ℕ) :
    ContDiff ℝ 2 (fun q => xuD Q q n) := by
  unfold xuD xuEndpointRatio
  exact contDiff_const.sub (contDiff_const.mul
    ((xuEndpoint_smooth Q hQ (n+1)).div (xuEndpoint_smooth Q hQ n)
      (fun q => (xuOrthogonal_endpoint_pos (hQ q n)).ne')))

private theorem xuAngular_profile :
    AnalyticOnNhd ℝ (fun θ : ℝ => -Real.log (Real.sinc (Real.pi / 2 - θ))) (Set.Icc 0 Real.pi) ∧
    ∀ q θ : ℝ, θ ∈ Set.Icc 0 Real.pi →
      xuWeight q (Real.cos θ) = Real.exp (q * (-Real.log (Real.sinc (Real.pi / 2 - θ)))) := by
  constructor
  · intro θ hθ
    have hpos : 0 < Real.sinc (Real.pi / 2 - θ) := by
      apply Real.sinc_pos; rw [abs_lt]
      constructor <;> linarith [hθ.1,hθ.2,Real.pi_pos]
    have hs : AnalyticAt ℝ Real.sinc (Real.pi / 2 - θ) := by
      rw [Real.sinc_eq_dslope]; exact Real.analyticAt_sin.dslope 0
    have h := hs.comp (show AnalyticAt ℝ (fun t : ℝ => Real.pi / 2 - t) θ from by fun_prop)
    exact (h.log hpos).neg
  · intro q θ hθ
    have ht : Real.arcsin (Real.cos θ) = Real.pi / 2 - θ := by
      rw [Real.arcsin_eq_pi_div_two_sub_arccos, Real.arccos_cos hθ.1 hθ.2]
    by_cases h : Real.cos θ = 0
    · have ht0 : Real.pi / 2 - θ = 0 := by rw [← ht, h, Real.arcsin_zero]
      simp [xuWeight, h, ht0]
    · have ht0 : Real.pi / 2 - θ ≠ 0 := by
        rw [← ht]; exact Real.arcsin_eq_zero_iff.not.mpr h
      rw [xuWeight, ite_eq_right h, ht, Real.sinc_of_ne_zero ht0, Real.sin_pi_div_two_sub,
        ← Real.log_inv, inv_div]

open Polynomial in
private theorem xuChristoffel_norm (q : ℝ) (n : ℕ) (P T : Polynomial ℝ)
    (hP : xuMonicOrthogonal q n P) (hT : xuMonicOrthogonal q (n + 1) T) :
    ∃ R : Polynomial ℝ, R.Monic ∧ R.natDegree = n ∧
      (∀ S : Polynomial ℝ, S.natDegree < n →
        ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1 - x) * xuWeight q x ∂volume = 0) ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x ^ 2 * (1 - x) * xuWeight q x ∂volume) =
        (T.eval 1 / P.eval 1) * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * xuWeight q x ∂volume) := by
  let r := T.eval 1 / P.eval 1; let F := T - C r * P
  have hp1 : P.eval 1 ≠ 0 := (xuOrthogonal_endpoint_pos hP).ne'
  have hFd : IsMonicOfDegree F (n + 1) :=
    (show IsMonicOfDegree T (n+1) from ⟨hT.2.1,hT.1⟩).sub
      ((natDegree_C_mul_le _ _).trans_lt (by rw [hP.2.1]; omega))
  have hroot : F.IsRoot 1 := by
    change (T - C r * P).eval 1 = 0; simp only [eval_sub, eval_mul, eval_C, r, div_mul_cancel₀ _ hp1, sub_self]
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hroot
  have hRm : R.Monic := (monic_X_sub_C (1 : ℝ)).of_mul_monic_left (hR ▸ hFd.monic)
  have hRd : R.natDegree = n := by
    have h := hFd.natDegree_eq; rw [hR, natDegree_mul (X_sub_C_ne_zero 1) hRm.ne_zero, natDegree_X_sub_C] at h
    omega
  have he (x : ℝ) : (1 - x) * R.eval x = r * P.eval x - T.eval x := by
    have h := congrArg (eval x) hR; simp [F] at h
    linarith [h]
  have hpair (S : Polynomial ℝ) (hS : S.natDegree ≤ n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1 - x) * xuWeight q x ∂volume) =
        r * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * S.eval x * xuWeight q x ∂volume) := by
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
          r * (P.eval x * S.eval x * xuWeight q x) - T.eval x * S.eval x * xuWeight q x ∂volume := by
        congr 1; ext x
        calc
          _ = ((1 - x) * R.eval x) * S.eval x * xuWeight q x := by ring
          _ = _ := by rw [he]; ring
      _ = _ := by
        have h1 : IntegrableOn (fun x : ℝ => P.eval x * S.eval x * xuWeight q x) (Set.Ioo (-1) 1) volume :=
          xuIntegral_continuous _ ((P.continuous.mul S.continuous).mul (xuWeight_continuous q))
        have h2 : IntegrableOn (fun x : ℝ => T.eval x * S.eval x * xuWeight q x) (Set.Ioo (-1) 1) volume :=
          xuIntegral_continuous _ ((T.continuous.mul S.continuous).mul (xuWeight_continuous q))
        rw [integral_sub (h1.const_mul r) h2, integral_const_mul, xuOrthogonal_lower hT.2.2 S (by omega), sub_zero]
  refine ⟨R, hRm, hRd, ?_, ?_⟩
  · intro S hS
    rw [hpair S hS.le, xuOrthogonal_lower hP.2.2 S hS, mul_zero]
  have hPR :
      (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * R.eval x * xuWeight q x ∂volume) =
        ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * P.eval x * xuWeight q x ∂volume := by
    by_cases hn : n = 0
    · rw [eq_one_of_monic_natDegree_zero hRm (hRd.trans hn),
        eq_one_of_monic_natDegree_zero hP.1 (hP.2.1.trans hn)]
    · have hdiff : (R-P).natDegree < n :=
        (show IsMonicOfDegree R n from ⟨hRd,hRm⟩).natDegree_sub_lt hn
          (show IsMonicOfDegree P n from ⟨hP.2.1,hP.1⟩)
      have hzero := xuOrthogonal_lower hP.2.2 (R-P) hdiff; simp only [eval_sub, mul_sub, sub_mul] at hzero
      have h1 : IntegrableOn (fun x : ℝ => P.eval x * R.eval x * xuWeight q x) (Set.Ioo (-1) 1) volume :=
        xuIntegral_continuous _ ((P.continuous.mul R.continuous).mul (xuWeight_continuous q))
      have h2 : IntegrableOn (fun x : ℝ => P.eval x * P.eval x * xuWeight q x) (Set.Ioo (-1) 1) volume :=
        xuIntegral_continuous _ ((P.continuous.mul P.continuous).mul (xuWeight_continuous q))
      rw [integral_sub h1 h2] at hzero; exact sub_eq_zero.mp hzero
  simp only [pow_two]; rw [hpair R hRd.le, hPR]


private theorem xuWeight_zero (x : ℝ) : xuWeight 0 x = 1 := by
  unfold xuWeight
  split <;> simp

private theorem xuWeight_even (q x : ℝ) : xuWeight q (-x) = xuWeight q x := by
  simp [xuWeight, Real.arcsin_neg]

private theorem xuIntegral_reflect (f : ℝ → ℝ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, f (-x) ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume := by
  simp only [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp

open Polynomial in
private theorem xuOrthogonal_parity {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal q n P) (x : ℝ) :
    P.eval (-x) = (-1 : ℝ)^n * P.eval x := by
  let R := C ((-1 : ℝ)^n) * P.comp (-X); have hc : ((-1 : ℝ)^n) ≠ 0 := by positivity
  have hd : R.natDegree = n := by
    change (C ((-1 : ℝ)^n) * P.comp (-X)).natDegree = n; rw [natDegree_C_mul hc, natDegree_comp, hP.2.1]
    simp
  have hm : R.Monic := by
    unfold Monic
    rw [show R = C ((-1 : ℝ)^n) * P.comp (-X) from rfl, leadingCoeff_mul,
      leadingCoeff_C, leadingCoeff_comp (by simp), hP.1, hP.2.1]
    simp only [leadingCoeff_neg, leadingCoeff_X, one_mul, ← mul_pow]; norm_num
  have hR : xuMonicOrthogonal q n R := by
    refine ⟨hm, hd, ?_⟩; intro k hk
    refine ⟨xuIntegral_continuous _ ((R.continuous.mul (continuous_id.pow k)).mul
      (xuWeight_continuous q)), ?_⟩
    have he : (fun x : ℝ => R.eval x * x ^ k * xuWeight q x) =
        fun x => ((-1 : ℝ)^n * (-1 : ℝ)^k) * (P.eval (-x) * (-x)^k * xuWeight q (-x)) := by
      ext y; simp only [R, eval_mul, eval_C, eval_comp, eval_neg, eval_X, xuWeight_even]
      rw [neg_pow]; ring_nf
      rw [Nat.mul_comm k 2, pow_mul]; norm_num
    rw [he, integral_const_mul, xuIntegral_reflect (fun a => P.eval a * a ^ k * xuWeight q a),
      (hP.2.2 k hk).2, mul_zero]
  have h := congrArg (eval (-x)) (xuOrthogonal_unique hR hP); simpa [R] using h.symm

open Polynomial in
private theorem xuLegendre_green (P R : Polynomial ℝ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * (derivative ((1-X^2)*P.derivative)).eval x ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * (derivative ((1-X^2)*R.derivative)).eval x ∂volume := by
  let D : Polynomial ℝ := 1-X^2
  have h (A B : Polynomial ℝ) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x * (derivative (D*B.derivative)).eval x ∂volume) =
      -(∫ x in Set.Ioo (-1 : ℝ) 1, A.derivative.eval x * D.eval x * B.derivative.eval x ∂volume) := by
    let H := D * B.derivative
    have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1 : ℝ)) (b := 1) A.continuous.continuousOn H.continuous.continuousOn
      (fun x _ => A.hasDerivAt x) (fun x _ => H.hasDerivAt x)
      (A.derivative.continuous.intervalIntegrable _ _)
      (H.derivative.continuous.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at hi
    have hf : ∀ x : ℝ, H.eval x = D.eval x * B.derivative.eval x := fun x => eval_mul
    have h1 : H.eval 1 = 0 := by simp [H,D]
    have h2 : H.eval (-1) = 0 := by simp [H,D]
    rw [h1,h2,mul_zero,mul_zero,sub_self,zero_sub] at hi; rw [hi]
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp only; rw [hf]; ring)
  change (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * (derivative (D*P.derivative)).eval x ∂volume) = _
  rw [h R P, h P R]; congr 1
  apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)

open Polynomial in
private theorem xuLegendre_operator_degree (P : Polynomial ℝ) :
    (derivative ((1-X^2)*P.derivative)).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [coeff_derivative, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul' _ 2,
    ite_eq_left (by omega), coeff_derivative, coeff_derivative,
    show k+1-2+1 = k by omega,
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+1+1),
    coeff_eq_zero_of_natDegree_lt hk]
  ring

open Polynomial in
private theorem xuLegendre_equation {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal 0 n P) :
    derivative ((1-X^2)*P.derivative) = C (-(n : ℝ)*(n+1)) * P := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_monic_natDegree_zero hP.1 hP.2.1]; simp
  let L := derivative ((1-X^2)*P.derivative); let S := L + C ((n : ℝ)*(n+1)) * P
  have hd : S.natDegree < n := by
    apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn); have hPn := hP.2.1
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
    have hk' : n-1 < k := hk; have hkn : n ≤ k := by omega
    by_cases h : n = k
    · subst k
      simp only [S,L,coeff_add,coeff_C_mul,coeff_derivative,sub_mul,one_mul,coeff_sub]
      rw [coeff_X_pow_mul' _ 2, ite_eq_left (by omega), coeff_derivative,
        show n+1-2+1 = n by omega,
        coeff_eq_zero_of_natDegree_lt (by rw [hP.2.1]; omega : P.natDegree < n+1+1)]
      rw [show n+1-2 = n-1 by omega, Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    · have hlt : n < k := by omega
      rw [show S = L + C ((n : ℝ)*(n+1))*P from rfl, coeff_add, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (by have hh := xuLegendre_operator_degree P; change L.natDegree ≤ P.natDegree at hh; omega),
        coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
      ring
  have horth (R : Polynomial ℝ) (hr : R.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * R.eval x ∂volume) = 0 := by
    simpa only [xuWeight_zero,mul_one] using xuOrthogonal_lower hP.2.2 R hr
  have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x * S.eval x ∂volume) = 0 := by
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x * L.eval x +
          ((n : ℝ)*(n+1)) * (P.eval x * S.eval x) ∂volume := by
        congr 1; ext x
        simp only [S, eval_add, eval_mul, eval_C]; ring
      _ = _ := by
        have hi₁ : IntegrableOn (fun x => S.eval x * L.eval x) (Set.Ioo (-1 : ℝ) 1) volume :=
          xuIntegral_continuous _ (S.continuous.mul L.continuous)
        have hi₂ : IntegrableOn (fun x => P.eval x * S.eval x) (Set.Ioo (-1 : ℝ) 1) volume :=
          xuIntegral_continuous _ (P.continuous.mul S.continuous)
        rw [integral_add hi₁ (hi₂.const_mul ((n : ℝ)*(n+1))), integral_const_mul,
          horth S hd, mul_zero, add_zero]
        change (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x * (derivative ((1-X^2)*P.derivative)).eval x ∂volume) = 0
        rw [xuLegendre_green]; exact horth _ ((xuLegendre_operator_degree S).trans_lt hd)
  have hS : S = 0 := by
    by_contra hne
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot S hne
    have hp := xuIntegral_pos (fun x => S.eval x * S.eval x) (S.continuous.mul S.continuous)
      (fun y _ => mul_self_nonneg (S.eval y)) ⟨x,hx,mul_self_pos.mpr hxs⟩
    linarith
  have hs := add_eq_zero_iff_eq_neg.mp hS; change L = -(C ((n : ℝ)*(n+1))*P) at hs
  simpa [L, neg_mul] using hs

private theorem xuWeight_hasDerivAt (q x : ℝ) :
    HasDerivAt (fun t => xuWeight t x) (Real.log (xuWeight 1 x) * xuWeight q x) q := by
  by_cases hx : x = 0
  · simp [hx, xuWeight, hasDerivAt_const]
  · simp only [xuWeight, ite_eq_right hx, Real.log_exp, one_mul]
    simpa [mul_comm] using (((hasDerivAt_id q).mul_const (Real.log (Real.arcsin x / x))).exp)

private theorem xuWeight_joint_continuous :
    Continuous (fun p : ℝ × ℝ => xuWeight p.1 p.2) := by
  have he (q x : ℝ) : xuWeight q x = Real.exp (q * Real.log (xuWeight 1 x)) := by
    by_cases hx : x = 0 <;> simp [xuWeight, hx, Real.log_exp]
  rw [show (fun p : ℝ × ℝ => xuWeight p.1 p.2) =
    fun p => Real.exp (p.1 * Real.log (xuWeight 1 p.2)) from funext (fun p => he p.1 p.2)]
  exact Real.continuous_exp.comp (continuous_fst.mul
    (((xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')).comp continuous_snd))

private theorem xuIntegral_hasDerivAt (F G : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hd : ∀ q x, HasDerivAt (fun t => F t x) (G q x) q) (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1, F t x ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1, G q x ∂volume) q := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioo _ _
  let K := Set.Icc (q-1) (q+1) ×ˢ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image hG.norm.continuousOn
  have hcont (t : ℝ) : Continuous (F t) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hgcont : Continuous (G q) :=
    hG.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := G) (s := Set.Ioo (q-1) (q+1)) (bound := fun _ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall (fun t => (hcont t).aestronglyMeasurable))
    (xuIntegral_continuous _ (hcont q)) hgcont.aestronglyMeasurable ?_ (integrable_const M)
    (Filter.Eventually.of_forall (fun x t _ => hd t x))).2
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo] with x hx; intro t ht
  exact hM ⟨(t,x), ⟨Set.Ioo_subset_Icc_self ht, Set.Ioo_subset_Icc_self hx⟩, rfl⟩

open Polynomial in
private theorem xuEndpointRatio_le_two (q : ℝ) (n : ℕ) (P T : Polynomial ℝ)
    (hP : xuMonicOrthogonal q n P) (hT : xuMonicOrthogonal q (n+1) T) :
    T.eval 1 / P.eval 1 ≤ 2 := by
  obtain ⟨R,hm,hd,horth,hnorm⟩ := xuChristoffel_norm q n P T hP hT; let S := P-R
  have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1-x) * xuWeight q x ∂volume) = 0 := by
    by_cases hn : n = 0
    · have hS : S = 0 := by
        dsimp [S]
        rw [eq_one_of_monic_natDegree_zero hP.1 (hP.2.1.trans hn),
          eq_one_of_monic_natDegree_zero hm (hd.trans hn), sub_self]
      simp [hS]
    · apply horth
      exact (show IsMonicOfDegree P n from ⟨hP.2.1,hP.1⟩).natDegree_sub_lt hn
        (show IsMonicOfDegree R n from ⟨hd,hm⟩)
  have hi (A B : Polynomial ℝ) :
      Integrable (fun x => A.eval x * B.eval x * (1-x) * xuWeight q x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    xuIntegral_continuous _ (((A.continuous.mul B.continuous).mul
      (continuous_const.sub continuous_id)).mul (xuWeight_continuous q))
  have hn (A : Polynomial ℝ) :
      0 ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x ^ 2 * (1-x) * xuWeight q x ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo] with x hx
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hx.2])) (xuWeight_pos q x).le
  have hdecomp : (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * (1-x) * xuWeight q x ∂volume) =
      (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x ^ 2 * (1-x) * xuWeight q x ∂volume) +
      ∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x ^ 2 * (1-x) * xuWeight q x ∂volume := by
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
          (R.eval x * R.eval x * (1-x) * xuWeight q x +
            S.eval x * S.eval x * (1-x) * xuWeight q x) +
          2 * (R.eval x * S.eval x * (1-x) * xuWeight q x) ∂volume := by
        congr 1; ext x
        simp only [S,eval_sub]; ring
      _ = _ := by
        have hsum : Integrable (fun x => R.eval x * R.eval x * (1-x) * xuWeight q x +
            S.eval x * S.eval x * (1-x) * xuWeight q x) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
          (hi R R).add (hi S S)
        rw [integral_add hsum ((hi R S).const_mul 2),
          integral_add (hi R R) (hi S S), integral_const_mul, hz, mul_zero, add_zero]
        simp only [pow_two]
  have hbound : (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * (1-x) * xuWeight q x ∂volume) ≤
      2 * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * xuWeight q x ∂volume) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (by simpa only [pow_two] using hi P P)
      ((xuIntegral_continuous _ ((P.continuous.pow 2).mul (xuWeight_continuous q))).const_mul 2)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo] with x hx; dsimp
    have := mul_nonneg (sq_nonneg (P.eval x)) (xuWeight_pos q x).le
    nlinarith [mul_nonneg (show 0 ≤ 1 + x by linarith [hx.1]) this]
  obtain ⟨x,hx,hxs⟩ := xuExists_nonroot P hP.1.ne_zero
  have hp := xuIntegral_pos (fun x => P.eval x ^ 2 * xuWeight q x)
    ((P.continuous.pow 2).mul (xuWeight_continuous q))
    (fun y _ => mul_nonneg (sq_nonneg _) (xuWeight_pos q y).le)
    ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (xuWeight_pos q x)⟩
  apply le_of_mul_le_mul_right _ hp; linarith [hn S]

open Polynomial in
private theorem xuAffine_coeff_smooth (a b : ℝ) (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hO : ∀ q (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x * R.eval x * (a+b*x) * xuWeight q x ∂volume = 0)
    (k : ℕ) : ContDiff ℝ 2 (fun q => (P q).coeff k) := by
  classical
  by_cases hk : k < n
  · let w (q x : ℝ) := (a+b*x)*xuWeight q x
    have hw (q : ℝ) : Continuous (w q) :=
      (continuous_const.add (continuous_const.mul continuous_id)).mul (xuWeight_continuous q)
    let mom (q : ℝ) (j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ j * w q x ∂volume
    have hmom (j : ℕ) : ContDiff ℝ 2 (fun q => mom q j) := by
      have he (q : ℝ) : mom q j =
          a * (∫ x in Set.Ioo (-1 : ℝ) 1, x ^ j * xuWeight q x ∂volume) +
          b * (∫ x in Set.Ioo (-1 : ℝ) 1, x ^ (j+1) * xuWeight q x ∂volume) := by
        have hi (l : ℕ) : IntegrableOn (fun x : ℝ => x ^ l * xuWeight q x) (Set.Ioo (-1) 1) volume :=
          xuIntegral_continuous _ ((continuous_id.pow l).mul (xuWeight_continuous q))
        calc
          _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
              a * (x ^ j * xuWeight q x) + b * (x ^ (j+1) * xuWeight q x) ∂volume := by
            change (∫ x in Set.Ioo (-1 : ℝ) 1, x ^ j * w q x ∂volume) = _; congr 1
            ext x; simp only [w,pow_succ]
            ring
          _ = _ := by rw [integral_add ((hi j).const_mul a) ((hi (j+1)).const_mul b),
                            integral_const_mul, integral_const_mul]
      simp_rw [he]; exact (contDiff_const.mul (xuMoment_smooth j)).add (contDiff_const.mul (xuMoment_smooth (j+1)))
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
      xuIntegral_continuous _ ((R.continuous.mul (continuous_id.pow i)).mul (hw q))
    have hmul (q : ℝ) (v : Fin n → ℝ) (i : Fin n) :
        (M q).mulVec v i = ∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ (i : ℕ) * w q x ∂volume := by
      simp_rw [Matrix.mulVec, dotProduct,M,mom,hev,Finset.sum_mul]; rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j hj; rw [← integral_mul_const]
        congr 1; ext x
        rw [pow_add]; ring
      · intro j hj
        apply xuIntegral_continuous
        exact (((continuous_const.mul (continuous_id.pow _)).mul (continuous_id.pow _)).mul (hw q))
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
      have hpos := xuIntegral_pos (fun x => (S v).eval x * (S v).eval x * w q x)
        (((S v).continuous.mul (S v).continuous).mul (hw q))
        (fun y hy => mul_nonneg (mul_self_nonneg _) (mul_pos (hp y hy) (xuWeight_pos q y)).le)
        ⟨x,hx,mul_pos (mul_self_pos.mpr hxs) (mul_pos (hp x hx) (xuWeight_pos q x))⟩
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
          xuIntegral_continuous _ (((continuous_id.pow n).mul (continuous_id.pow (i : ℕ))).mul (hw q))
        rw [integral_sub (hi q (P q) i) hInt]; have ho := hO q (X^(i : ℕ)) (by simp)
        simp only [eval_pow,eval_X] at ho
        have ho' : (∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x * x^(i : ℕ)*w q x ∂volume) = 0 := by
          rw [show (fun x : ℝ => (P q).eval x * x^(i : ℕ)*w q x) =
            fun x => (P q).eval x * x^(i : ℕ)*(a+b*x)*xuWeight q x from
              funext (fun x => by dsimp [w]; ring)]
          exact ho
        rw [ho',zero_sub]; simp only [B,mom,pow_add]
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

open Polynomial in
private theorem xuAffine_norm_hasDerivAt (a b : ℝ)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hO : ∀ q (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x * R.eval x * (a+b*x) * xuWeight q x ∂volume = 0)
    (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1, (P t).eval x ^ 2 * (a+b*x) * xuWeight t x ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x ^ 2 * (a+b*x) *
        Real.log (xuWeight 1 x) * xuWeight q x ∂volume) q := by
  let c (i : ℕ) (t : ℝ) := (P t).coeff i
  let V (t x : ℝ) := ∑ i ∈ Finset.range n, deriv (c i) t * x ^ i
  let E (t x : ℝ) := (P t).eval x
  have hc (i : ℕ) : ContDiff ℝ 2 (c i) :=
    xuAffine_coeff_smooth a b hp n P hP hO i
  have he (t x : ℝ) : E t x = (∑ i ∈ Finset.range n, c i t * x ^ i) + x ^ n := by
    change (P t).eval x = _
    rw [(P t).eval_eq_sum_range, (hP t).natDegree_eq, Finset.sum_range_succ,
      ← (hP t).natDegree_eq, coeff_natDegree, (hP t).monic, (hP t).natDegree_eq, one_mul]
  have hEc : Continuous (Function.uncurry E) := by
    change Continuous (fun p : ℝ × ℝ => E p.1 p.2); simp_rw [he]
    exact (continuous_finsetSum _ (fun i _ => ((hc i).continuous.comp continuous_fst).mul
      (continuous_snd.pow i))).add (continuous_snd.pow n)
  have hVc : Continuous (Function.uncurry V) := by
    change Continuous (fun p : ℝ × ℝ => ∑ i ∈ Finset.range n, deriv (c i) p.1 * p.2 ^ i)
    exact continuous_finsetSum _ (fun i _ => (((hc i).continuous_deriv (by norm_num)).comp
      continuous_fst).mul (continuous_snd.pow i))
  have hEd (t x : ℝ) : HasDerivAt (fun s => E s x) (V t x) t := by
    simp_rw [he]
    exact (HasDerivAt.fun_sum (u := Finset.range n) (fun i _ =>
      (((hc i).differentiable (by norm_num) t).hasDerivAt).mul_const (x ^ i))).add_const _
  let F (t x : ℝ) := E t x ^ 2 * (a+b*x) * xuWeight t x
  let G (t x : ℝ) := 2 * E t x * V t x * (a+b*x) * xuWeight t x +
      E t x ^ 2 * (a+b*x) * Real.log (xuWeight 1 x) * xuWeight t x
  have hA : Continuous (fun p : ℝ × ℝ => a+b*p.2) := continuous_const.add (continuous_const.mul continuous_snd)
  have hlog : Continuous (fun p : ℝ × ℝ => Real.log (xuWeight 1 p.2)) :=
    ((xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')).comp continuous_snd
  have hd := xuIntegral_hasDerivAt F G
    (((hEc.pow 2).mul hA).mul xuWeight_joint_continuous)
    (((((continuous_const.mul hEc).mul hVc).mul hA).mul xuWeight_joint_continuous).add
      ((((hEc.pow 2).mul hA).mul hlog).mul xuWeight_joint_continuous))
    (fun t x => by
      have h := (((hEd t x).pow 2).mul_const (a+b*x)).mul (xuWeight_hasDerivAt t x)
      convert h using 1
      dsimp [F,G]
      ring) q
  have hzero : (∫ x in Set.Ioo (-1 : ℝ) 1, E q x * V q x * (a+b*x)*xuWeight q x ∂volume) = 0 := by
    by_cases hn : n = 0
    · simp [V,hn]
    · let R : Polynomial ℝ := ∑ i ∈ Finset.range n, C (deriv (c i) q) * X^i
      have hr : R.natDegree < n := by
        apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn); apply natDegree_sum_le_of_forall_le
        intro i hi; exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
      have heR (x : ℝ) : R.eval x = V q x := by simp [R,V,eval_finsetSum]
      simpa only [E,heR] using hO q R hr
  have heG : (∫ x in Set.Ioo (-1 : ℝ) 1, G q x ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, E q x ^ 2 * (a+b*x) * Real.log (xuWeight 1 x) * xuWeight q x ∂volume := by
    have h1 : Integrable (fun x => E q x * V q x * (a+b*x)*xuWeight q x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      xuIntegral_continuous _ ((((hEc.comp (continuous_const.prodMk continuous_id)).mul
        (hVc.comp (continuous_const.prodMk continuous_id))).mul
        (continuous_const.add (continuous_const.mul continuous_id))).mul (xuWeight_continuous q))
    have h2 : Integrable (fun x => E q x ^ 2 * (a+b*x) * Real.log (xuWeight 1 x) * xuWeight q x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      xuIntegral_continuous _ (((((hEc.comp (continuous_const.prodMk continuous_id)).pow 2).mul
        (continuous_const.add (continuous_const.mul continuous_id))).mul
        ((xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne'))).mul (xuWeight_continuous q))
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, 2*(E q x * V q x * (a+b*x)*xuWeight q x) +
        E q x ^ 2 * (a+b*x) * Real.log (xuWeight 1 x) * xuWeight q x ∂volume := by
        congr 1; ext x
        dsimp [G]; ring
      _ = _ := by rw [integral_add (h1.const_mul 2) h2, integral_const_mul, hzero, mul_zero, zero_add]
  rw [heG] at hd; exact hd

open Polynomial in
private theorem xuD_norm_variation (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (n : ℕ) :
    ∃ R : ℝ → Polynomial ℝ,
      (∀ q, IsMonicOfDegree (R q) n ∧
        ∀ S : Polynomial ℝ, S.natDegree < n →
          ∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x * S.eval x * (1-x) * xuWeight q x ∂volume = 0) ∧
      ∀ q : ℝ,
        deriv (fun t => xuD Q t n) q =
          -2 * xuEndpointRatio Q q n *
            ((∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x ^ 2 * (1-x) * Real.log (xuWeight 1 x) * xuWeight q x ∂volume) /
              (∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x ^ 2 * (1-x) * xuWeight q x ∂volume) -
             (∫ x in Set.Ioo (-1 : ℝ) 1, (Q q n).eval x ^ 2 * Real.log (xuWeight 1 x) * xuWeight q x ∂volume) /
              (∫ x in Set.Ioo (-1 : ℝ) 1, (Q q n).eval x ^ 2 * xuWeight q x ∂volume)) := by
  choose R hm hd ho hn using fun q => xuChristoffel_norm q n (Q q n) (Q q (n+1)) (hQ q n) (hQ q (n+1))
  refine ⟨R,fun q => ⟨⟨hd q,hm q⟩,ho q⟩,?_⟩; intro q
  let h₀ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (Q t n).eval x ^ 2 * xuWeight t x ∂volume
  let h₁ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (R t).eval x ^ 2 * (1-x) * xuWeight t x ∂volume
  let I₀ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (Q t n).eval x ^ 2 * Real.log (xuWeight 1 x) * xuWeight t x ∂volume
  let I₁ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (R t).eval x ^ 2 * (1-x) * Real.log (xuWeight 1 x) * xuWeight t x ∂volume
  have hr (t : ℝ) : h₁ t = xuEndpointRatio Q t n * h₀ t := hn t
  have hp₀ (t : ℝ) : 0 < h₀ t := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (Q t n) (hQ t n).1.ne_zero
    exact xuIntegral_pos _ (((Q t n).continuous.pow 2).mul (xuWeight_continuous t))
      (fun y _ => mul_nonneg (sq_nonneg _) (xuWeight_pos t y).le)
      ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (xuWeight_pos t x)⟩
  have hp₁ (t : ℝ) : 0 < h₁ t := by
    rw [hr]
    exact mul_pos (div_pos (xuOrthogonal_endpoint_pos (hQ t (n+1)))
      (xuOrthogonal_endpoint_pos (hQ t n))) (hp₀ t)
  have hD₀ : HasDerivAt h₀ (I₀ q) q := by
    simpa only [h₀,I₀,zero_mul,add_zero,mul_one] using
      xuAffine_norm_hasDerivAt 1 0 (by intro x hx; norm_num) n (fun t => Q t n)
        (fun t => ⟨(hQ t n).2.1,(hQ t n).1⟩)
        (fun t S hS => by simpa using xuOrthogonal_lower (hQ t n).2.2 S hS) q
  have hD₁ : HasDerivAt h₁ (I₁ q) q := by
    simpa only [h₁,I₁,neg_one_mul,← sub_eq_add_neg] using
      xuAffine_norm_hasDerivAt 1 (-1) (by intro x hx; linarith [hx.2]) n R
        (fun t => ⟨hd t,hm t⟩) (fun t S hS => by simpa only [neg_one_mul,← sub_eq_add_neg] using ho t S hS) q
  have he : (fun t => xuD Q t n) = fun t => 1 - 2 * (h₁ t / h₀ t) := by
    ext t; unfold xuD
    rw [hr,mul_div_cancel_right₀ _ (hp₀ t).ne']
  have hDer := (hasDerivAt_const q (1 : ℝ)).sub ((hD₁.div hD₀ (hp₀ q).ne').const_mul 2)
  change HasDerivAt (fun t => 1-2*(h₁ t / h₀ t)) _ q at hDer; rw [he,hDer.deriv]
  change 0 - 2 * ((I₁ q * h₀ q - h₁ q * I₀ q) / h₀ q ^ 2) =
    -2 * xuEndpointRatio Q q n * (I₁ q / h₁ q - I₀ q / h₀ q)
  have hrr : xuEndpointRatio Q q n = h₁ q / h₀ q := by rw [hr,mul_div_cancel_right₀ _ (hp₀ q).ne']
  rw [hrr]; field_simp [(hp₀ q).ne',(hp₁ q).ne']
  ring

open Polynomial in
private theorem xuLegendre_operator_top (P : Polynomial ℝ) :
    (derivative ((1-X^2)*P.derivative)).coeff P.natDegree =
      -((P.natDegree : ℝ)*(P.natDegree+1))*P.leadingCoeff := by
  let n := P.natDegree
  by_cases hn : n = 0
  · have hP := eq_C_of_natDegree_eq_zero hn
    have he : P.derivative = 0 := by rw [hP,derivative_C]
    simp [he,show P.natDegree = 0 from hn]
  · change (derivative ((1-X^2)*P.derivative)).coeff n = -((n : ℝ)*(n+1))*P.leadingCoeff
    rw [coeff_derivative,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul' _ 2,
      ite_eq_left (by omega),coeff_derivative,coeff_derivative,show n+1-2+1 = n by omega,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+1+1 by dsimp [n]; omega),
      show n+1-2 = n-1 by omega,Nat.cast_sub (by omega : 1 ≤ n)]
    change _ = _ * P.coeff n; ring

open Polynomial in
private theorem xuLegendre_eigen_degree (P : Polynomial ℝ) (hP : P ≠ 0) (n : ℕ)
    (h : derivative ((1-X^2)*P.derivative) = C (-(n : ℝ)*(n+1))*P) :
    P.natDegree = n := by
  have he := congrArg (fun R : Polynomial ℝ => R.coeff P.natDegree) h
  change (derivative ((1-X^2)*P.derivative)).coeff P.natDegree =
    (C (-(n : ℝ)*(n+1))*P).coeff P.natDegree at he
  rw [xuLegendre_operator_top,coeff_C_mul,coeff_natDegree] at he
  have hne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hh := mul_right_cancel₀ hne he
  have hnn : ((P.natDegree : ℝ) - n) * ((P.natDegree : ℝ)+n+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hnn with h0|h0
  · exact_mod_cast (sub_eq_zero.mp h0)
  · have hp : 0 < (P.natDegree : ℝ) + n + 1 := by positivity
    linarith

open Polynomial in
private theorem xuLegendre_raise {n : ℕ} {P T : Polynomial ℝ}
    (hP : xuMonicOrthogonal 0 n P) (hT : xuMonicOrthogonal 0 (n+1) T) :
    C ((n : ℝ)+1) * X * P - (1-X^2)*P.derivative = C (2*(n : ℝ)+1)*T := by
  let D : Polynomial ℝ := 1-X^2; let A := C ((n : ℝ)+1)
  let B := C (2*(n : ℝ)+1); let F := A*X*P-D*P.derivative
  have hn := hP.2.1; have hD : D.derivative = -C 2 * X := by simp [D,derivative_pow]
  have hL : (D*P.derivative).derivative = C (-(n : ℝ)*(n+1))*P := xuLegendre_equation hP
  have hF' : F.derivative = A*A*P + A*X*P.derivative := by
    dsimp [F]; rw [derivative_sub,hL,derivative_mul,derivative_mul]
    simp only [A,derivative_C,derivative_X,derivative_one,zero_mul,zero_add,mul_one,map_mul,map_add,map_neg,map_one]
    ring
  have hL' : (D*F.derivative).derivative = C (-((n : ℝ)+1)*(n+2))*F := by
    rw [derivative_mul,hD,hF',derivative_add]
    simp only [derivative_mul,A,derivative_C,derivative_X,zero_mul,zero_add,mul_one]
    have he : D*P.derivative.derivative = C (-(n : ℝ)*(n+1))*P + C 2*X*P.derivative := by
      rw [derivative_mul,hD] at hL
      linear_combination hL
    dsimp [F,A]

    calc
      _ = C ((n : ℝ)+1) * X * (D * P.derivative.derivative) +
          C (((n : ℝ)+1)*(n+2))*D*P.derivative -
          C (2*((n : ℝ)+1)^2)*X*P - C (2*((n : ℝ)+1))*X^2*P.derivative := by
            simp only [map_add,map_mul,map_ofNat,map_pow,map_one]; ring
      _ = _ := by
        rw [he]; simp only [map_add,map_mul,map_neg,map_ofNat,map_pow,map_one]
        ring
  have hFdeg : F.natDegree ≤ n+1 := by
    by_cases h : n = 0
    · have he : P = 1 := eq_one_of_monic_natDegree_zero hP.1 (hn.trans h)
      simp [F,A,D,he,h]
    · have h1 : (A*X*P).natDegree ≤ n+1 := by
        refine natDegree_mul_le.trans ?_
        have hh := natDegree_C_mul_le ((n : ℝ)+1) (X : Polynomial ℝ); rw [natDegree_X] at hh
        change (A*X).natDegree ≤ 1 at hh; omega
      have h2 : (D*P.derivative).natDegree ≤ n+1 := by
        have h1 : D.natDegree ≤ 2 := by
          dsimp [D]; exact (natDegree_sub_le _ _).trans (by simp)
        have h2 := natDegree_derivative_le P; exact natDegree_mul_le.trans (by omega)
      exact (natDegree_sub_le_of_le h1 h2).trans (by simp)
  have hFc : F.coeff (n+1) = 2*(n : ℝ)+1 := by
    have hPc : P.coeff n = 1 := by rw [← hn,coeff_natDegree,hP.1]
    rw [show F = C ((n : ℝ)+1)*(X*P) - (1-X^2)*P.derivative by dsimp [F,A,D]; ring,
      coeff_sub,coeff_C_mul,coeff_X_mul,sub_mul,one_mul,coeff_sub,coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n+1+1),zero_mul,hPc,
      coeff_X_pow_mul' _ 2]
    by_cases h : n = 0
    · simp [h]
    · rw [ite_eq_left (by omega),coeff_derivative,show n+1-2+1 = n by omega,hPc,
        show n+1-2 = n-1 by omega,Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
  let S := F-B*T
  have hs : S.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
    by_cases h : k = n+1
    · subst k
      have ht : T.coeff (n+1) = 1 := by rw [← hT.2.1,coeff_natDegree,hT.1]
      simp only [S,B,coeff_sub,coeff_C_mul,hFc,ht,mul_one,sub_self]
    · have hf := coeff_eq_zero_of_natDegree_lt (show F.natDegree < k by omega)
      have ht := coeff_eq_zero_of_natDegree_lt (show T.natDegree < k by rw [hT.2.1]; omega)
      simp only [S,coeff_sub,coeff_C_mul,B,hf,ht,mul_zero,sub_self]
  have hS : (D*S.derivative).derivative = C (-((n : ℝ)+1)*(n+2))*S := by
    dsimp [S]; rw [derivative_sub,derivative_C_mul,mul_sub,derivative_sub,hL']
    have he : D*(B*T.derivative) = B*(D*T.derivative) := by ring
    rw [show B = C (2*(n : ℝ)+1) from rfl,he,derivative_C_mul]; have ht := xuLegendre_equation hT
    change (D*T.derivative).derivative = _ at ht; rw [ht]
    push_cast; ring_nf
  by_contra h
  have hnS : S ≠ 0 := sub_ne_zero.mpr h
  have hd := xuLegendre_eigen_degree S hnS (n+1) (by
    change (D*S.derivative).derivative = _; rw [hS]
    push_cast
    ring)
  omega

open Polynomial in
private theorem xuLegendre_norm {n : ℕ} {P T : Polynomial ℝ}
    (hP : xuMonicOrthogonal 0 n P) (hT : xuMonicOrthogonal 0 (n+1) T) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 ∂volume) = 2 * P.eval 1 ^ 2 / (2*(n : ℝ)+1) := by
  have hnP := hP.2.1; have hnT := hT.2.1
  have hPc : P.coeff n = 1 := by rw [← hnP,coeff_natDegree,hP.1]
  have hTc : T.coeff (n+1) = 1 := by rw [← hnT,coeff_natDegree,hT.1]
  let S := T.derivative - C ((n : ℝ)+1)*P
  have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * S.eval x ∂volume) = 0 := by
    by_cases hn : n = 0
    · have hdeg : T.derivative.natDegree = 0 := by rw [natDegree_derivative,hnT]; omega
      have he := eq_C_of_natDegree_eq_zero hdeg
      have hcoeff : T.derivative.coeff 0 = 1 := by
        rw [coeff_derivative]; simpa [hn] using hTc
      rw [show S = 0 by
        dsimp [S]; rw [he,hcoeff,eq_one_of_monic_natDegree_zero hP.1 (hnP.trans hn)]
        simp [hn]]
      simp
    · have hd : S.natDegree < n := by
        apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn); apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk; have hk' : n-1 < k := hk
        rw [show S = T.derivative - C ((n : ℝ)+1)*P from rfl,coeff_sub,coeff_C_mul,coeff_derivative]
        by_cases h : k = n
        · subst k
          rw [hTc,hPc]; ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree < k+1),
            coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
          ring
      simpa only [xuWeight_zero,mul_one] using xuOrthogonal_lower hP.2.2 S hd
  have hi₁ : Integrable (fun x => P.eval x * T.derivative.eval x)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    xuIntegral_continuous _ (P.continuous.mul T.derivative.continuous)
  have hi₂ : Integrable (fun x => P.eval x ^ 2)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    xuIntegral_continuous _ (P.continuous.pow 2)
  have he : (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * T.derivative.eval x ∂volume) =
      ((n : ℝ)+1) * ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 ∂volume := by
    have heq : (fun x : ℝ => P.eval x * S.eval x) =
        fun x => P.eval x * T.derivative.eval x - ((n : ℝ)+1)*(P.eval x ^ 2) := by
      ext x; simp only [S,eval_sub,eval_mul,eval_C]
      ring
    rw [heq,integral_sub hi₁ (hi₂.const_mul _),integral_const_mul] at hz; exact sub_eq_zero.mp hz
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1 : ℝ)) (b := 1) P.continuous.continuousOn T.continuous.continuousOn
      (fun x _ => P.hasDerivAt x) (fun x _ => T.hasDerivAt x)
      (P.derivative.continuous.intervalIntegrable _ _)
      (T.derivative.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at hparts
  have hzero : (∫ x in Set.Ioo (-1 : ℝ) 1, P.derivative.eval x * T.eval x ∂volume) = 0 := by
    simpa only [xuWeight_zero,mul_one,one_mul,mul_comm] using
      xuOrthogonal_lower hT.2.2 P.derivative (by have hh := natDegree_derivative_le P; omega)
  rw [he,hzero,sub_zero,show P.eval (-1) = (-1 : ℝ)^n * P.eval 1 from xuOrthogonal_parity hP 1,
    show T.eval (-1) = (-1 : ℝ)^(n+1) * T.eval 1 from xuOrthogonal_parity hT 1,pow_succ] at hparts
  have hpar : ((-1 : ℝ)^n)*(-1)^n = 1 := by rw [← pow_add,← two_mul,pow_mul]; norm_num
  have hparts' : ((n : ℝ)+1) * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 ∂volume) =
      2 * P.eval 1 * T.eval 1 := by
    calc
      _ = P.eval 1 * T.eval 1 - ((-1 : ℝ)^n * P.eval 1) *
          (((-1 : ℝ)^n * (-1)) * T.eval 1) := hparts
      _ = _ := by ring_nf; rw [Nat.mul_comm n 2,pow_mul]; norm_num; ring
  have hr : T.eval 1 / P.eval 1 = ((n : ℝ)+1)/(2*(n : ℝ)+1) := by
    rw [xuLegendre_endpoint hP,xuLegendre_endpoint hT,
      show 2*(n+1) = 2*n+1+1 by omega,Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),
      Nat.factorial_succ n,pow_succ]
    push_cast; field_simp
    ring
  have hpos := xuOrthogonal_endpoint_pos hP
  have hr' := (div_eq_div_iff hpos.ne' (by positivity : 2*(n : ℝ)+1 ≠ 0)).mp hr
  apply (mul_left_cancel₀ (by positivity : (n : ℝ)+1 ≠ 0))
  rw [hparts']; field_simp
  nlinarith [congrArg (fun t : ℝ => 2*P.eval 1*t) hr']

open Polynomial in
private theorem xuAffine_unique (a b : ℝ) (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (q : ℝ) (n : ℕ) (P R : Polynomial ℝ)
    (hP : IsMonicOfDegree P n) (hR : IsMonicOfDegree R n)
    (hO : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * S.eval x * (a+b*x) * xuWeight q x ∂volume = 0)
    (hO' : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (a+b*x) * xuWeight q x ∂volume = 0) :
    P = R := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_monic_natDegree_zero hP.monic hP.natDegree_eq,
      eq_one_of_monic_natDegree_zero hR.monic hR.natDegree_eq]
  · let S := P-R
    have hd : S.natDegree < n := hP.natDegree_sub_lt hn hR; have h₁ := hO S hd
    have h₂ := hO' S hd
    have hi (A : Polynomial ℝ) : Integrable (fun x => A.eval x*S.eval x*(a+b*x)*xuWeight q x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      xuIntegral_continuous _ (((A.continuous.mul S.continuous).mul
        (continuous_const.add (continuous_const.mul continuous_id))).mul (xuWeight_continuous q))
    have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x ^ 2*(a+b*x)*xuWeight q x ∂volume) = 0 := by
      rw [show (fun x : ℝ => S.eval x ^ 2*(a+b*x)*xuWeight q x) =
        fun x => P.eval x*S.eval x*(a+b*x)*xuWeight q x - R.eval x*S.eval x*(a+b*x)*xuWeight q x by
          ext x; simp only [S,eval_sub]; ring,
        integral_sub (hi P) (hi R),h₁,h₂,sub_self]
    by_contra hne
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot S (sub_ne_zero.mpr hne)
    have hpos := xuIntegral_pos (fun x => S.eval x ^ 2*(a+b*x)*xuWeight q x)
      (((S.continuous.pow 2).mul (continuous_const.add (continuous_const.mul continuous_id))).mul (xuWeight_continuous q))
      (fun y hy => mul_nonneg (mul_nonneg (sq_nonneg _) (hp y hy).le) (xuWeight_pos q y).le)
      ⟨x,hx,mul_pos (mul_pos (sq_pos_of_ne_zero hxs) (hp x hx)) (xuWeight_pos q x)⟩
    linarith

open Polynomial in
private theorem xuLegendre_christoffel_eval {n : ℕ} {P T R : Polynomial ℝ}
    (hP : xuMonicOrthogonal 0 n P) (hT : xuMonicOrthogonal 0 (n+1) T)
    (hR : IsMonicOfDegree R n)
    (hO : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1-x) * xuWeight 0 x ∂volume = 0) (x : ℝ) :
    R.eval x = (((n : ℝ)+1)*P.eval x+(1+x)*P.derivative.eval x)/(2*(n : ℝ)+1) := by
  let c : ℝ := 2*(n : ℝ)+1
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let A : Polynomial ℝ := C c⁻¹ * (C ((n : ℝ)+1)*P+(1+X)*P.derivative)
  have hRaise := xuLegendre_raise hP hT
  have he : (X-1)*A = T - C (((n : ℝ)+1)/c)*P := by
    have hh : C c * A = C ((n : ℝ)+1)*P+(1+X)*P.derivative := by
      dsimp [A]; rw [← mul_assoc,← C_mul,mul_inv_cancel₀ hc,C_1,one_mul]
    have heq : C c * ((X-1)*A) = C c * (T-C (((n : ℝ)+1)/c)*P) := by
      rw [show C c * ((X-1)*A) = (X-1)*(C c * A) by ring,hh]
      have hRaise' : C c * T = C ((n : ℝ)+1)*X*P-(1-X^2)*P.derivative := hRaise.symm
      rw [mul_sub,hRaise',← mul_assoc,← C_mul,
        show c * (((n : ℝ)+1)/c) = (n : ℝ)+1 by field_simp]
      ring
    exact mul_left_cancel₀ (C_ne_zero.mpr hc) heq
  have hF : IsMonicOfDegree (T - C (((n : ℝ)+1)/c)*P) (n+1) :=
    (show IsMonicOfDegree T (n+1) from ⟨hT.2.1,hT.1⟩).sub
      ((natDegree_C_mul_le _ _).trans_lt (by rw [hP.2.1]; omega))
  have hmA : A.Monic := by
    apply (monic_X_sub_C (1 : ℝ)).of_mul_monic_left; rw [C_1,he]
    exact hF.monic
  have hdA : A.natDegree = n := by
    have hh := hF.natDegree_eq
    rw [← he,show (X-1 : Polynomial ℝ)=X-C 1 by rw [C_1],
      natDegree_mul (X_sub_C_ne_zero 1) hmA.ne_zero,natDegree_X_sub_C] at hh
    omega
  have hA (S : Polynomial ℝ) (hS : S.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x * S.eval x * (1-x) * xuWeight 0 x ∂volume) = 0 := by
    have hEval (x : ℝ) : A.eval x*(1-x) = ((n : ℝ)+1)/c*P.eval x - T.eval x := by
      have hh := congrArg (eval x) he; simp only [eval_mul,eval_sub,eval_X,eval_one,eval_C] at hh
      linarith
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
        (((n : ℝ)+1)/c)*(P.eval x*S.eval x*xuWeight 0 x) -
          T.eval x*S.eval x*xuWeight 0 x ∂volume := by
        congr 1; ext x
        calc
          _ = (A.eval x*(1-x))*S.eval x*xuWeight 0 x := by ring
          _ = _ := by rw [hEval]; ring
      _ = _ := by
        have hi (B : Polynomial ℝ) : Integrable (fun x => B.eval x*S.eval x*xuWeight 0 x)
            (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
          xuIntegral_continuous _ ((B.continuous.mul S.continuous).mul (xuWeight_continuous 0))
        rw [integral_sub ((hi P).const_mul _) (hi T),integral_const_mul,
          xuOrthogonal_lower hP.2.2 S hS,xuOrthogonal_lower hT.2.2 S (by omega),mul_zero,sub_self]
  have hRA := xuAffine_unique 1 (-1) (by intro y hy; linarith [hy.2]) 0 n R A hR ⟨hdA,hmA⟩
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hO)
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hA)
  rw [hRA]; simp only [A,eval_mul,eval_add,eval_C,eval_one,eval_X]
  rw [div_eq_inv_mul]

open Polynomial in
private theorem xuOrthogonal_derivative_parity {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : xuMonicOrthogonal q n P) (x : ℝ) :
    P.derivative.eval (-x) = (-1 : ℝ)^(n+1)*P.derivative.eval x := by
  have h₁ := (P.hasDerivAt (-x)).comp x ((hasDerivAt_id x).neg)
  have h₂ := (P.hasDerivAt x).const_mul ((-1 : ℝ)^n)
  change HasDerivAt (fun y : ℝ => P.eval (-y)) (P.derivative.eval (-x)*(-1)) x at h₁
  rw [show (fun y : ℝ => P.eval (-y)) = fun y => (-1 : ℝ)^n*P.eval y from
    funext (xuOrthogonal_parity hP)] at h₁
  have he := h₁.unique h₂; rw [pow_succ]
  linarith [he]

open Polynomial in
private theorem xuChristoffel_norm_of_orthogonal {q : ℝ} {n : ℕ} {P T R : Polynomial ℝ}
    (hP : xuMonicOrthogonal q n P) (hT : xuMonicOrthogonal q (n+1) T)
    (hR : IsMonicOfDegree R n)
    (hO : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1-x) * xuWeight q x ∂volume = 0) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x ^ 2 * (1-x) * xuWeight q x ∂volume) =
      (T.eval 1 / P.eval 1) * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * xuWeight q x ∂volume) := by
  obtain ⟨A,hm,hd,ho,hnorm⟩ := xuChristoffel_norm q n P T hP hT
  have he := xuAffine_unique 1 (-1) (by intro x hx; linarith [hx.2]) q n R A hR ⟨hd,hm⟩
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hO)
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using ho)
  rwa [he]

open Polynomial in
private theorem xuFirstVariation_legendre (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (n : ℕ) :
    (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
      -(∫ x in Set.Ioo (-1 : ℝ) 1, Real.log (xuWeight 1 x) *
        ((1-x^2)*(Q 0 n).derivative.eval x ^ 2 - (n : ℝ)*((n : ℝ)+1)*(Q 0 n).eval x ^ 2) ∂volume) /
        (Q 0 n).eval 1 ^ 2 := by
  obtain ⟨R,hR,hvar⟩ := xuD_norm_variation Q hQ n; let P := Q 0 n
  let T := Q 0 (n+1); let A := R 0
  let c : ℝ := 2*(n : ℝ)+1; let m : ℝ := (n : ℝ)+1
  let r := xuEndpointRatio Q 0 n; let φ (x : ℝ) := Real.log (xuWeight 1 x)
  let f (x : ℝ) := A.eval x ^ 2*(1-x)*φ x; let g (x : ℝ) := P.eval x ^ 2*φ x
  let B (x : ℝ) := φ x * ((1-x^2)*P.derivative.eval x ^ 2 - (n : ℝ)*m*P.eval x ^ 2)
  let I₀ := ∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume
  let I₁ := ∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume
  let h₀ := ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 ∂volume
  let h₁ := ∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x ^ 2*(1-x) ∂volume
  have hr : r = m / c := by
    have h := xuD_zero Q (hQ 0) n; change 1 - 2*r = -1/c at h
    dsimp [m,c]
    have hc : 0 < c := by dsimp [c]; positivity
    have he := (eq_div_iff hc.ne').mp (show 1-2*r = -1/c from h)
    apply (eq_div_iff (by positivity : 2*(n : ℝ)+1 ≠ 0)).mpr
    dsimp [c] at he; nlinarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hPpos : 0 < P.eval 1 := xuOrthogonal_endpoint_pos (hQ 0 n)
  have hnorm : h₀ = 2*P.eval 1^2/c := xuLegendre_norm (hQ 0 n) (hQ 0 (n+1))
  have h₀pos : 0 < h₀ := by rw [hnorm]; positivity
  have hrpos : 0 < r := by rw [hr]; positivity
  have hnorm₁ : h₁ = r*h₀ := by
    change (∫ x in Set.Ioo (-1 : ℝ) 1, (R 0).eval x ^ 2*(1-x) ∂volume) =
      ((Q 0 (n+1)).eval 1 / (Q 0 n).eval 1) *
        (∫ x in Set.Ioo (-1 : ℝ) 1, (Q 0 n).eval x ^ 2 ∂volume)
    simpa only [xuWeight_zero,mul_one] using
      xuChristoffel_norm_of_orthogonal (hQ 0 n) (hQ 0 (n+1)) (hR 0).1 (hR 0).2
  have hA (x : ℝ) : A.eval x = (m*P.eval x+(1+x)*P.derivative.eval x)/c :=
    xuLegendre_christoffel_eval (hQ 0 n) (hQ 0 (n+1)) (hR 0).1 (hR 0).2 x
  have he (x : ℝ) : c^2/2*(f x+f (-x)) - m*c*g x = B x := by
    dsimp only [f,g,B]
    rw [hA,hA,show φ (-x) = φ x by simp [φ,xuWeight_even],
      show P.eval (-x) = (-1 : ℝ)^n * P.eval x from xuOrthogonal_parity (hQ 0 n) x,
      show P.derivative.eval (-x) = (-1 : ℝ)^(n+1)*P.derivative.eval x from
        xuOrthogonal_derivative_parity (hQ 0 n) x,pow_succ]
    field_simp [hc.ne']; ring_nf
    simp only [Nat.mul_comm n 2,pow_mul,neg_sq,one_pow,mul_one]; dsimp [m,c]
    ring
  have hφ : Continuous φ := (xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')
  have hf : Continuous f := ((A.continuous.pow 2).mul (continuous_const.sub continuous_id)).mul hφ
  have hg : Continuous g := (P.continuous.pow 2).mul hφ
  have hi₁ : Integrable f (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := xuIntegral_continuous _ hf
  have hi₂ : Integrable (fun x => f (-x)) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    xuIntegral_continuous _ (hf.comp continuous_neg)
  have hi₃ : Integrable g (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := xuIntegral_continuous _ hg
  have hsum : Integrable (fun x => f x+f (-x)) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := hi₁.add hi₂
  have hB : (∫ x in Set.Ioo (-1 : ℝ) 1, B x ∂volume) = c^2*I₁-m*c*I₀ := by
    simp_rw [← he]
    rw [integral_sub (hsum.const_mul _) (hi₃.const_mul _),integral_const_mul,
      integral_add hi₁ hi₂,xuIntegral_reflect f,integral_const_mul]
    change c^2/2*(I₁+I₁)-m*c*I₀ = _; ring
  have hd : deriv (fun t => xuD Q t n) 0 = -2*r*(I₁/h₁-I₀/h₀) := by
    simpa only [xuWeight_zero,mul_one] using hvar 0
  change c*deriv (fun t => xuD Q t n) 0 = -(∫ x in Set.Ioo (-1 : ℝ) 1, B x ∂volume)/P.eval 1^2
  rw [hd,hB,hnorm₁,hr,hnorm]; field_simp [hc.ne',hm.ne',hPpos.ne']

open Polynomial in
private theorem xuFirstVariation_angular (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (n : ℕ) :
    (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
      (∫ θ in (0 : ℝ)..Real.pi,
        deriv (fun v => -Real.sin v * deriv (fun s => -Real.log (Real.sinc (Real.pi/2-s))) v) θ *
          (Q 0 n).eval (Real.cos θ) ^ 2) / (2*(Q 0 n).eval 1 ^ 2) := by
  let P := Q 0 n; let U (t : ℝ) := -Real.log (Real.sinc (Real.pi/2-t))
  let Z (t : ℝ) := -Real.sin t * deriv U t
  let B (x : ℝ) := (1-x^2)*P.derivative.eval x ^ 2 - (n : ℝ)*((n : ℝ)+1)*P.eval x ^ 2
  let φ (x : ℝ) := Real.log (xuWeight 1 x); let K (t : ℝ) := P.eval (Real.cos t)
  let H : Polynomial ℝ := (1-X^2)*P*P.derivative; let F (t : ℝ) := H.eval (Real.cos t)
  have hφ : Continuous φ := (xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hU : AnalyticOnNhd ℝ U (Set.Icc 0 Real.pi) := xuAngular_profile.1
  have hZ : AnalyticOnNhd ℝ Z (Set.Icc 0 Real.pi) := by
    intro t ht; exact Real.analyticAt_sin.neg.mul (hU.deriv t ht)
  have hUD (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) : HasDerivAt U (deriv U t) t :=
    ((hU t ht).differentiableAt).hasDerivAt
  have hZD (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) : HasDerivAt Z (deriv Z t) t :=
    ((hZ t ht).differentiableAt).hasDerivAt
  have hUp (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) : φ (Real.cos t) = U t := by
    dsimp [φ,U]; rw [xuAngular_profile.2 1 t ht,Real.log_exp,one_mul]
  have hH (x : ℝ) : H.derivative.eval x = B x := by
    rw [show H = P*((1-X^2)*P.derivative) by dsimp [H]; ring,
      derivative_mul,xuLegendre_equation (hQ 0 n)]
    simp only [eval_add,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C,B]; ring
  have hF (t : ℝ) : HasDerivAt F (-(Real.sin t)*B (Real.cos t)) t := by
    have hd := (H.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
    change HasDerivAt F (H.derivative.eval (Real.cos t)*(-Real.sin t)) t at hd; rw [hH,mul_comm] at hd
    exact hd
  have hK (t : ℝ) : HasDerivAt K (P.derivative.eval (Real.cos t)*(-Real.sin t)) t :=
    (P.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have hFc : Continuous F := H.continuous.comp Real.continuous_cos
  have hKc : Continuous K := P.continuous.comp Real.continuous_cos
  have hle : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.cos) (f' := fun t => -Real.sin t) (g := fun x => φ x * B x)
    (fun t _ => Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn (hφ.mul hB)
  rw [Real.cos_zero,Real.cos_pi,intervalIntegral.integral_symm (a := (-1 : ℝ)) (b := 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at hsub
  have hsub' : (∫ x in Set.Ioo (-1 : ℝ) 1, φ x * B x ∂volume) =
      -(∫ t in (0 : ℝ)..Real.pi, U t * (-Real.sin t * B (Real.cos t))) := by
    have he : (∫ t in (0 : ℝ)..Real.pi, (φ (Real.cos t) * B (Real.cos t)) * (-Real.sin t)) =
        ∫ t in (0 : ℝ)..Real.pi, U t * (-Real.sin t * B (Real.cos t)) := by
      apply intervalIntegral.integral_congr; intro t ht
      rw [Set.uIcc_of_le hle] at ht
      dsimp only
      rw [hUp t ht]; ring
    rw [← he]
    change (∫ x in Set.Ioo (-1 : ℝ) 1, φ x * B x ∂volume) =
      -(∫ t in (0 : ℝ)..Real.pi, ((fun x => φ x * B x) ∘ Real.cos) t * (-Real.sin t))
    rw [hsub,neg_neg]
  have hucont := hU.continuousOn; have hzcont := hZ.continuousOn
  have hudcont := hU.deriv.continuousOn; have hzdcont := hZ.deriv.continuousOn
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := Real.pi)
    (u := U) (v := F) (u' := deriv U) (v' := fun t => -Real.sin t * B (Real.cos t))
    (by rwa [Set.uIcc_of_le hle]) hFc.continuousOn
    (fun t ht => hUD t (Set.Ioo_subset_Icc_self (by simpa [min_eq_left hle,max_eq_right hle] using ht)))
    (fun t _ => hF t)
    (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hle])
    ((Real.continuous_sin.neg.mul (hB.comp Real.continuous_cos)).intervalIntegrable _ _)
  have hF₀ : F 0 = 0 := by simp [F,H]
  have hFπ : F Real.pi = 0 := by simp [F,H,Real.cos_pi]
  rw [hF₀,hFπ,mul_zero,mul_zero,sub_self,zero_sub] at hparts; have hZ₀ : Z 0 = 0 := by simp [Z]
  have hZπ : Z Real.pi = 0 := by simp [Z]
  have heq (t : ℝ) : deriv U t * F t =
      1/2*(Z t * (2*K t *(P.derivative.eval (Real.cos t)*(-Real.sin t)))) := by
    dsimp [F,H,K,Z]; simp only [eval_mul,eval_sub,eval_one,eval_pow,eval_X]
    rw [show 1-Real.cos t^2 = Real.sin t^2 by nlinarith [Real.sin_sq_add_cos_sq t]]
    ring
  have hp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := Real.pi) (u := Z) (v := fun t => K t ^ 2)
    (u' := deriv Z) (v' := fun t => 2*K t*(P.derivative.eval (Real.cos t)*(-Real.sin t)))
    (by rwa [Set.uIcc_of_le hle]) (hKc.pow 2).continuousOn
    (fun t ht => hZD t (Set.Ioo_subset_Icc_self (by simpa [min_eq_left hle,max_eq_right hle] using ht)))
    (fun t _ => by convert (hK t).pow 2 using 1; ring)
    (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hle])
    (((continuous_const.mul hKc).mul ((P.derivative.continuous.comp Real.continuous_cos).mul
      Real.continuous_sin.neg)).intervalIntegrable _ _)
  rw [hZ₀,hZπ,zero_mul,zero_mul,sub_self,zero_sub] at hp2
  have hi : (∫ x in Set.Ioo (-1 : ℝ) 1, φ x * B x ∂volume) =
      -(1/2)*(∫ t in (0 : ℝ)..Real.pi, deriv Z t * K t^2) := by
    rw [hsub',hparts,neg_neg]; simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,hp2]; ring
  have h := xuFirstVariation_legendre Q hQ n
  change (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
    -(∫ x in Set.Ioo (-1 : ℝ) 1, φ x * B x ∂volume)/P.eval 1^2 at h
  rw [hi] at h
  change (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
    (∫ t in (0 : ℝ)..Real.pi, deriv Z t * K t^2)/(2*P.eval 1^2)
  rw [h]; ring

private theorem xuAngular_regular_derivative (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (Real.pi/2)) :
    deriv (fun v => -Real.sin v * deriv (fun s => -Real.log (Real.sinc (Real.pi/2-s))) v) θ =
      2/Real.pi + Real.sin θ * xuJStar (Real.cos θ) := by
  let U (s : ℝ) := -Real.log (Real.sinc (Real.pi/2-s))
  let Z (s : ℝ) := -Real.sin s * deriv U s
  have hu (v : ℝ) (hv : v ∈ Set.Ioo 0 (Real.pi/2)) :
      U v = Real.log (Real.pi/2-v) - Real.log (Real.cos v) := by
    have ht : 0 < Real.pi/2-v := by linarith [hv.2]
    have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1,Real.pi_pos],hv.2⟩
    dsimp [U]; rw [Real.sinc_of_ne_zero ht.ne', Real.sin_pi_div_two_sub,Real.log_div hc.ne' ht.ne']
    ring
  have hd (v : ℝ) (hv : v ∈ Set.Ioo 0 (Real.pi/2)) :
      deriv U v = -1/(Real.pi/2-v) + Real.sin v/Real.cos v := by
    have ht : 0 < Real.pi/2-v := by linarith [hv.2]
    have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1,Real.pi_pos],hv.2⟩
    have h := (((hasDerivAt_const v (Real.pi/2)).sub (hasDerivAt_id v)).log ht.ne').sub
      ((Real.hasDerivAt_cos v).log hc.ne')
    have he : U =ᶠ[nhds v] fun s => Real.log (Real.pi/2-s)-Real.log (Real.cos s) := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with s hs; exact hu s hs
    rw [(h.congr_of_eventuallyEq he).deriv]; dsimp only [Pi.sub_apply,id_eq]
    ring
  have hz (v : ℝ) (hv : v ∈ Set.Ioo 0 (Real.pi/2)) :
      Z v = Real.sin v/(Real.pi/2-v) - (Real.cos v)⁻¹ + Real.cos v := by
    have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1,Real.pi_pos],hv.2⟩
    have ht : 0 < Real.pi/2-v := by linarith [hv.2]
    dsimp [Z]; rw [hd v hv]
    calc
      _ = Real.sin v/(Real.pi/2-v) - Real.sin v^2/Real.cos v := by ring
      _ = _ := by
        rw [show Real.sin v^2 = 1-Real.cos v^2 by nlinarith [Real.sin_sq_add_cos_sq v]]
        field_simp; ring
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have ht : 0 < Real.pi/2-θ := by linarith [hθ.2]
  have h := (((Real.hasDerivAt_sin θ).div
    ((hasDerivAt_const θ (Real.pi/2)).sub (hasDerivAt_id θ)) ht.ne').sub
    ((Real.hasDerivAt_cos θ).inv hc.ne')).add (Real.hasDerivAt_cos θ)
  have he : Z =ᶠ[nhds θ] fun v => Real.sin v/(Real.pi/2-v)-(Real.cos v)⁻¹+Real.cos v := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with v hv; exact hz v hv
  change deriv Z θ = _
  rw [(h.congr_of_eventuallyEq he).deriv, xuJStar, Real.arcsin_eq_pi_div_two_sub_arccos,
    Real.arccos_cos hθ.1.le (by linarith [hθ.2,Real.pi_pos]),
    ← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1.le (by linarith [hθ.2,Real.pi_pos])]
  dsimp only [Pi.sub_apply,id_eq]; have ht2 : Real.pi - 2*θ ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero, hc.ne', hs.ne', ht.ne',ht2]; ring

private theorem xuAngular_regular_symm (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (fun v => -Real.sin v * deriv (fun s => -Real.log (Real.sinc (Real.pi/2-s))) v) (Real.pi-θ) =
      deriv (fun v => -Real.sin v * deriv (fun s => -Real.log (Real.sinc (Real.pi/2-s))) v) θ := by
  let U (s : ℝ) := -Real.log (Real.sinc (Real.pi/2-s))
  let Z (s : ℝ) := -Real.sin s * deriv U s
  have hU : AnalyticOnNhd ℝ U (Set.Icc 0 Real.pi) := xuAngular_profile.1
  have hZ : AnalyticOnNhd ℝ Z (Set.Icc 0 Real.pi) := fun v hv =>
    Real.analyticAt_sin.neg.mul (hU.deriv v hv)
  have hsym (v : ℝ) : U (Real.pi-v) = U v := by
    dsimp [U]; rw [show Real.pi/2-(Real.pi-v) = -(Real.pi/2-v) by ring,Real.sinc_neg]
  have hU' (v : ℝ) (hv : v ∈ Set.Icc 0 Real.pi) : deriv U (Real.pi-v) = -deriv U v := by
    have h₁ := ((hU (Real.pi-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩).differentiableAt.hasDerivAt).comp
      v ((hasDerivAt_const v Real.pi).sub (hasDerivAt_id v))
    change HasDerivAt (fun s => U (Real.pi-s)) (deriv U (Real.pi-v)*(0-1)) v at h₁; rw [funext hsym] at h₁
    have h₂ := (hU v hv).differentiableAt.hasDerivAt; have h := h₁.unique h₂
    linarith
  have hZ' (v : ℝ) (hv : v ∈ Set.Icc 0 Real.pi) : Z (Real.pi-v) = -Z v := by
    dsimp [Z]; rw [Real.sin_pi_sub,hU' v hv]
    ring
  have h₁ := ((hZ (Real.pi-θ) ⟨by linarith [hθ.2],by linarith [hθ.1]⟩).differentiableAt.hasDerivAt).comp
    θ ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ))
  change HasDerivAt (fun s => Z (Real.pi-s)) (deriv Z (Real.pi-θ)*(0-1)) θ at h₁
  have he : (fun s => Z (Real.pi-s)) =ᶠ[nhds θ] fun s => -Z s := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with s hs; exact hZ' s (Set.Ioo_subset_Icc_self hs)
  have h₂ := ((hZ θ (Set.Ioo_subset_Icc_self hθ)).differentiableAt.hasDerivAt).neg
  have h := h₁.unique (h₂.congr_of_eventuallyEq he); change deriv Z (Real.pi-θ) = deriv Z θ
  linarith

open Polynomial in
private theorem xuFirstVariation_decomposition (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (n : ℕ) :
    (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
      ((2/Real.pi)*(∫ θ in (0 : ℝ)..Real.pi/2, (Q 0 n).eval (Real.cos θ)^2) +
        (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(Q 0 n).eval x^2 ∂volume)) /
      (Q 0 n).eval 1^2 := by
  let U (s : ℝ) := -Real.log (Real.sinc (Real.pi/2-s))
  let Z (s : ℝ) := -Real.sin s * deriv U s; let t := Real.pi/2
  let P := Q 0 n; let K (s : ℝ) := P.eval (Real.cos s)^2
  let f (s : ℝ) := deriv Z s * K s
  have ht : 0 < t := by dsimp [t]; positivity
  have htπ : t < Real.pi := by dsimp [t]; linarith [Real.pi_pos]
  have hU : AnalyticOnNhd ℝ U (Set.Icc 0 Real.pi) := xuAngular_profile.1
  have hZ : AnalyticOnNhd ℝ Z (Set.Icc 0 Real.pi) := fun v hv =>
    Real.analyticAt_sin.neg.mul (hU.deriv v hv)
  have hK : Continuous K := (P.continuous.comp Real.continuous_cos).pow 2
  have hf : ContinuousOn f (Set.Icc 0 Real.pi) := hZ.deriv.continuousOn.mul hK.continuousOn
  have hleft : IntervalIntegrable f volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le ht.le]
    exact hf.mono (fun x hx => ⟨hx.1,hx.2.trans htπ.le⟩)
  have hright : IntervalIntegrable f volume t Real.pi := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le htπ.le]
    exact hf.mono (fun x hx => ⟨ht.le.trans hx.1,hx.2⟩)
  have hreflect (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : f (Real.pi-s) = f s := by
    have he := xuAngular_regular_symm s ⟨hs.1,hs.2.trans htπ⟩; change deriv Z (Real.pi-s) = deriv Z s at he
    dsimp [f,K]
    rw [he,Real.cos_pi_sub,show P.eval (-Real.cos s) = (-1 : ℝ)^n * P.eval (Real.cos s) from
      xuOrthogonal_parity (hQ 0 n) _]
    rw [mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num
  have hhalf : (∫ s in (0 : ℝ)..Real.pi, f s) = 2*(∫ s in (0 : ℝ)..t, f s) := by
    have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) f Real.pi
    rw [sub_zero,show Real.pi-t=t by dsimp [t]; ring] at he
    have he' : (∫ s in (0 : ℝ)..t, f (Real.pi-s)) = ∫ s in (0 : ℝ)..t, f s :=
      intervalIntegral.integral_congr_Ioo_of_le ht.le hreflect
    rw [he'] at he; rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,← he]
    ring
  have hreg (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      (deriv Z s-2/Real.pi)*K s = (xuJStar (Real.cos s)*K s)*Real.sin s := by
    have h := xuAngular_regular_derivative s hs; change deriv Z s = _ at h
    rw [h]; ring
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := t) (f := Real.cos) (f' := fun s => -Real.sin s)
    (g := fun x => xuJStar x*P.eval x^2) Real.continuous_cos.continuousOn
    (fun s _ => Real.hasDerivAt_cos s) (fun s hs => by
      rw [min_eq_left ht.le,max_eq_right ht.le] at hs
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.trans htπ).le))
  rw [Real.cos_zero,show Real.cos t = 0 by simp [t],intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at hsub
  have hregint : (∫ s in (0 : ℝ)..t, (deriv Z s-2/Real.pi)*K s) =
      ∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*P.eval x^2 ∂volume := by
    have he : (∫ s in (0 : ℝ)..t, (deriv Z s-2/Real.pi)*K s) =
        -(∫ s in (0 : ℝ)..t, ((fun x => xuJStar x*P.eval x^2) ∘ Real.cos) s * (-Real.sin s)) := by
      rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr_Ioo_of_le ht.le
      intro s hs; dsimp only [Function.comp_apply]
      rw [hreg s hs]; dsimp [K]
      ring
    rw [he,hsub,neg_neg]
  have hi₁ : IntervalIntegrable (fun s => (2/Real.pi)*K s) volume 0 t :=
    (continuous_const.mul hK).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun s => (deriv Z s-2/Real.pi)*K s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le ht.le]
    exact ((hZ.deriv.continuousOn.sub continuousOn_const).mul hK.continuousOn).mono
      (fun s hs => ⟨hs.1,hs.2.trans htπ.le⟩)
  have hd : (∫ s in (0 : ℝ)..t, f s) = (2/Real.pi)*(∫ s in (0 : ℝ)..t, K s) +
      ∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*P.eval x^2 ∂volume := by
    rw [show f = fun s => (2/Real.pi)*K s+(deriv Z s-2/Real.pi)*K s by ext s; dsimp [f]; ring,
      intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const_mul,hregint]
  have h := xuFirstVariation_angular Q hQ n
  change (2*(n : ℝ)+1)*deriv (fun s => xuD Q s n) 0 = (∫ s in (0 : ℝ)..Real.pi, f s)/(2*P.eval 1^2) at h
  rw [hhalf,hd] at h; rw [h]
  change 2*((2/Real.pi)*(∫ s in (0 : ℝ)..t, K s) + _) / (2*P.eval 1^2) =
    ((2/Real.pi)*(∫ s in (0 : ℝ)..t, K s)+_) / P.eval 1^2
  ring

private theorem xuCentral_binomial_factorial (n : ℕ) :
    ((2*n).choose n : ℝ) = ((2*n).factorial : ℝ)/(n.factorial : ℝ)^2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega] at h
  have he : ((2*n).choose n : ℝ)*(n.factorial : ℝ)*(n.factorial : ℝ) =
      ((2*n).factorial : ℝ) := by exact_mod_cast h
  apply (eq_div_iff (by positivity)).mpr
  nlinarith

private theorem xuCentral_binomial_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ 1/(Real.pi*(n : ℝ)) - (((2*n).choose n : ℝ)/4^n)^2 ∧
      1/(Real.pi*(n : ℝ)) - (((2*n).choose n : ℝ)/4^n)^2 ≤ 1/(2*Real.pi*(n : ℝ)^2) := by
  let ω := (((2*n).choose n : ℝ)/4^n)^2
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hω : 0 < ω := by dsimp [ω]; rw [xuCentral_binomial_factorial]; positivity
  have hW : Real.Wallis.W n * ((2 : ℝ)*n+1)*ω = 1 := by
    rw [Real.Wallis.W_eq_factorial_ratio]; dsimp [ω]
    rw [xuCentral_binomial_factorial]; field_simp
    rw [show 4*n = 2*n*2 by omega,pow_mul,show (4 : ℝ) = 2^2 by norm_num,← pow_mul,
      show 2*n*2 = 2*(2*n) by omega,pow_mul]
    ring
  have hLo : 2/(Real.pi*(2*(n : ℝ)+1)) ≤ ω := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right (Real.Wallis.W_le n)
      (show 0 ≤ (2*(n : ℝ)+1)*ω by positivity)
    nlinarith [hW]
  have hHi : ω ≤ 1/(Real.pi*(n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (Real.Wallis.le_W n)
      (show 0 ≤ (2*(n : ℝ)+1)*ω by positivity)
    have hh : Real.pi*(n : ℝ)*ω ≤
        ((2*(n : ℝ)+1)/(2*(n : ℝ)+2)*(Real.pi/2))*((2*(n : ℝ)+1)*ω) := by
      rw [show ((2*(n : ℝ)+1)/(2*(n : ℝ)+2)*(Real.pi/2))*((2*(n : ℝ)+1)*ω) =
        (((2*(n : ℝ)+1)^2*Real.pi)/(2*(2*(n : ℝ)+2)))*ω by
          field_simp]
      apply mul_le_mul_of_nonneg_right _ hω.le; apply (le_div_iff₀ (by positivity : 0 < 2*(2*(n : ℝ)+2))).mpr
      nlinarith [Real.pi_pos]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [hW]
  change 0 ≤ 1/(Real.pi*(n : ℝ))-ω ∧ _; refine ⟨sub_nonneg.mpr hHi,?_⟩
  calc
    _ ≤ 1/(Real.pi*(n : ℝ))-2/(Real.pi*(2*(n : ℝ)+1)) := sub_le_sub_left hLo _
    _ = 1/(Real.pi*(n : ℝ)*(2*(n : ℝ)+1)) := by field_simp; ring
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_pos Real.pi_pos hn0]

private theorem xuFirstVariation_bound_of_integrals (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n))
    (hSing : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |(∫ θ in (0 : ℝ)..Real.pi/2, (Q 0 n).eval (Real.cos θ)^2) / (Q 0 n).eval 1^2 -
        (Real.log (n : ℝ)+Real.eulerMascheroniConstant+4*Real.log 2)/(Real.pi*(n : ℝ))| ≤
      A * Real.log (n : ℝ)/(n : ℝ)^2)
    (hReg : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      |(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(Q 0 n).eval x^2 ∂volume) / (Q 0 n).eval 1^2 -
        (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x/Real.sqrt (1-x^2) ∂volume)/(Real.pi*(n : ℝ))| ≤
      B/(n : ℝ)^2) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |deriv (fun q => xuD Q q n) 0 -
        ((Real.log (n : ℝ)/Real.pi^2+xuClin)/(n : ℝ)^2)| ≤
      A * Real.log (n : ℝ)/(n : ℝ)^3 := by
  obtain ⟨A,hA,hSing⟩ := hSing; obtain ⟨B,hB,hReg⟩ := hReg
  let C := (2/Real.pi)*A + B/Real.log 2 + 1/Real.pi^2 + |xuClin|/Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn; let N : ℝ := n
  let L := Real.log N; let M := L+Real.eulerMascheroniConstant+4*Real.log 2
  let I := ∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x/Real.sqrt (1-x^2) ∂volume
  let S := (∫ θ in (0 : ℝ)..Real.pi/2, (Q 0 n).eval (Real.cos θ)^2)/(Q 0 n).eval 1^2
  let R := (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(Q 0 n).eval x^2 ∂volume)/(Q 0 n).eval 1^2
  let K := L/Real.pi^2+xuClin; let D := 2*N+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hLD : N ≤ D := by dsimp [D]; linarith
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by dsimp [N]; exact_mod_cast hn)
  have hLpos : 0 < L := hl2.trans_le hL
  have hs : |S-M/(Real.pi*N)| ≤ A*L/N^2 := hSing n hn
  have hr : |R-I/(Real.pi*N)| ≤ B/N^2 := hReg n hn
  have he : deriv (fun q => xuD Q q n) 0 = ((2/Real.pi)*S+R)/D := by
    have h := xuFirstVariation_decomposition Q hQ n; apply (eq_div_iff hD.ne').mpr
    dsimp [S,R,D,N]; rw [mul_comm]
    rw [h]; ring
  have hK : 2*K/N = (2/Real.pi)*(M/(Real.pi*N)) + I/(Real.pi*N) := by
    dsimp [K,M,I,xuClin]; ring
  have hdiff : |(2/Real.pi)*S+R-2*K/N| ≤ ((2/Real.pi)*A+B/Real.log 2)*L/N^2 := by
    rw [hK,show (2/Real.pi)*S+R-((2/Real.pi)*(M/(Real.pi*N))+I/(Real.pi*N)) =
      (2/Real.pi)*(S-M/(Real.pi*N))+(R-I/(Real.pi*N)) by ring]
    calc
      _ ≤ |(2/Real.pi)*(S-M/(Real.pi*N))|+|R-I/(Real.pi*N)| := abs_add_le _ _
      _ ≤ (2/Real.pi)*(A*L/N^2)+B/N^2 := by
        rw [abs_mul,abs_of_pos (by positivity : 0 < 2/Real.pi)]
        exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) hr
      _ ≤ _ := by
        rw [show ((2/Real.pi)*A+B/Real.log 2)*L/N^2 =
          (2/Real.pi)*(A*L/N^2)+(B/N^2)*(L/Real.log 2) by ring]
        exact add_le_add le_rfl (le_mul_of_one_le_right
          (show 0 ≤ B/N^2 by positivity) ((le_div_iff₀ hl2).mpr (by simpa using hL)))
  have hKbound : |K| ≤ (1/Real.pi^2 + |xuClin|/Real.log 2)*L := by
    calc
      _ ≤ |L/Real.pi^2|+|xuClin| := abs_add_le _ _
      _ = L/Real.pi^2+|xuClin| := by rw [abs_of_pos (by positivity : 0 < L/Real.pi^2)]
      _ ≤ _ := by
        rw [show (1/Real.pi^2+|xuClin|/Real.log 2)*L =
          L/Real.pi^2 + |xuClin| * (L/Real.log 2) by ring]
        exact add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) ((le_div_iff₀ hl2).mpr (by simpa using hL)))
  change |deriv (fun q => xuD Q q n) 0-K/N^2| ≤ C*L/N^3
  rw [he,show ((2/Real.pi)*S+R)/D-K/N^2 =
    ((2/Real.pi)*S+R-2*K/N)/D - K/(N^2*D) by
      dsimp [D]; field_simp; ring]
  calc
    _ ≤ |((2/Real.pi)*S+R-2*K/N)/D|+|K/(N^2*D)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (((2/Real.pi)*S+R-2*K/N)/D) (-(K/(N^2*D)))
    _ ≤ (((2/Real.pi)*A+B/Real.log 2)*L/N^2)/D +
        ((1/Real.pi^2+|xuClin|/Real.log 2)*L)/(N^2*D) := by
      rw [abs_div,abs_div,abs_of_pos hD,abs_of_pos (by positivity : 0 < N^2*D)]
      exact add_le_add ((div_le_div_iff_of_pos_right hD).mpr hdiff)
        ((div_le_div_iff_of_pos_right (by positivity)).mpr hKbound)
    _ = C*L/(N^2*D) := by dsimp [C]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc
        N^3 = N^2*N := by ring
        _ ≤ N^2*D := by gcongr

open Polynomial in
private theorem xuLegendre_three_term {n : ℕ} {S P T : Polynomial ℝ}
    (hS : xuMonicOrthogonal 0 n S) (hP : xuMonicOrthogonal 0 (n+1) P)
    (hT : xuMonicOrthogonal 0 (n+2) T) :
    X*P = T + C (((n : ℝ)+1)^2 / ((2*(n : ℝ)+1)*(2*(n : ℝ)+3)))*S := by
  have h₁ := xuLegendre_raise hS hP
  have h₂ := xuLegendre_raise hP (show xuMonicOrthogonal 0 (n+1+1) T from hT)
  have he : C (2*(n : ℝ)+1)*P.derivative =
      C (((n : ℝ)+1)^2)*S + C ((n : ℝ)+1)*X*S.derivative := by
    have h := congrArg derivative h₁
    rw [derivative_sub,xuLegendre_equation hS,derivative_mul,derivative_mul,derivative_C_mul] at h
    simp only [derivative_C,derivative_X,derivative_one,map_add,map_mul,map_neg,map_one,map_pow,
      map_ofNat,zero_mul,zero_add,mul_one] at h ⊢
    linear_combination -h
  have h₃ : C ((2*(n : ℝ)+1)*(2*(n : ℝ)+3)) * (X*P-T) = C (((n : ℝ)+1)^2)*S := by
    push_cast at h₂; simp only [map_add,map_mul,map_one,map_ofNat,map_pow] at h₁ h₂ he ⊢
    linear_combination (2*C (n : ℝ)+1)*h₂ + (1-X^2)*he -
      (C (n : ℝ)+1)*X*h₁
  have hc : (2*(n : ℝ)+1)*(2*(n : ℝ)+3) ≠ 0 := by positivity
  have h := congrArg (C (((2*(n : ℝ)+1)*(2*(n : ℝ)+3))⁻¹) * ·) h₃
  rw [← mul_assoc,← C_mul,inv_mul_cancel₀ hc,C_1,one_mul,← mul_assoc,← C_mul] at h
  calc
    X*P = (X*P-T)+T := by ring
    _ = _ := by
      rw [h]; simp only [div_eq_mul_inv]
      rw [mul_comm (((2*(n : ℝ)+1)*(2*(n : ℝ)+3))⁻¹)]; ring

open Polynomial in
private theorem xuLegendre_norm_ratio {n : ℕ} {S P T : Polynomial ℝ}
    (hS : xuMonicOrthogonal 0 n S) (hP : xuMonicOrthogonal 0 (n+1) P)
    (hT : xuMonicOrthogonal 0 (n+2) T) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x^2 ∂volume) =
      (((n : ℝ)+1)^2 / ((2*(n : ℝ)+1)*(2*(n : ℝ)+3))) *
      (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2 ∂volume) := by
  rw [xuLegendre_norm hS hP, xuLegendre_norm hP (show xuMonicOrthogonal 0 (n+1+1) T from hT)]
  have he := congrArg (eval 1) (xuLegendre_raise hS hP)
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,one_pow,mul_one,sub_self,zero_mul,sub_zero] at he
  have hne : 2*(n : ℝ)+1 ≠ 0 := by positivity
  have hh : P.eval 1 = ((n : ℝ)+1)*S.eval 1/(2*(n : ℝ)+1) := by
    apply (eq_div_iff hne).mpr; linarith
  rw [hh]; push_cast
  field_simp; ring

private theorem xuLegendre_offdiag_bound (n : ℕ) :
    |Real.sqrt (((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3))) - 1/2| ≤
      1/(12*((n : ℝ)+1)^2) := by
  let N : ℝ := (n : ℝ)+1; let b := N^2/((2*N-1)*(2*N+1))
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 0 < 2*N-1 := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hsq : (Real.sqrt b)^2 = b := Real.sq_sqrt hb.le
  have hdiff : b-1/4 = 1/(4*((2*N-1)*(2*N+1))) := by
    let d := (2*N-1)*(2*N+1); have hd : d ≠ 0 := mul_ne_zero hN'.ne' (by positivity)
    change N^2/d-1/4 = 1/(4*d)
    calc
      _ = (N^2-(1/4)*d)/d := by rw [sub_div,mul_div_cancel_right₀ _ hd]
      _ = (1/4)/d := by congr 1; dsimp [d]; ring
      _ = _ := by rw [div_div]
  have hhalf : 1/2 ≤ Real.sqrt b := by
    have hv : 0 ≤ 1/(4*((2*N-1)*(2*N+1))) := by positivity
    nlinarith [Real.sqrt_nonneg b]
  rw [show 2*(n : ℝ)+1 = 2*N-1 by dsimp [N]; ring,
    show 2*(n : ℝ)+3 = 2*N+1 by dsimp [N]; ring]
  change |Real.sqrt b - 1/2| ≤ 1/(12*N^2); rw [abs_of_nonneg (sub_nonneg.mpr hhalf)]
  have heq : Real.sqrt b-1/2 = (b-1/4)/(Real.sqrt b+1/2) := by
    apply (eq_div_iff (by positivity)).mpr
    nlinarith
  rw [heq,hdiff]
  calc
    _ ≤ 1/(4*((2*N-1)*(2*N+1))) :=
      div_le_self (by positivity) (by linarith)
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      change 12*N^2 ≤ 4*((2*N-1)*(2*N+1)); nlinarith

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

private theorem xuCos_parseval (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ j ≤ n, a (n-j) = a j) :
    (∫ θ in (0 : ℝ)..Real.pi/2,
      (∑ j ∈ Finset.range (n+1), a j * Real.cos (((n : ℝ)-2*j)*θ))^2) =
      (Real.pi/2)*∑ j ∈ Finset.range (n+1), a j^2 := by
  classical
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]; rw [intervalIntegral.integral_finsetSum]
  · calc
      _ = ∑ j ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
        (Real.pi/4)*(a j*a l)*((if j = l then 1 else 0)+(if j+l = n then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro j hj
          rw [intervalIntegral.integral_finsetSum (fun l _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
          apply Finset.sum_congr rfl; intro l hl
          rw [show (fun θ : ℝ => a j * Real.cos (((n : ℝ)-2*j)*θ) *
              (a l * Real.cos (((n : ℝ)-2*l)*θ))) =
              fun θ => (a j*a l)*(Real.cos (((n : ℝ)-2*j)*θ)*Real.cos (((n : ℝ)-2*l)*θ)) from
              funext (fun θ => by ring),intervalIntegral.integral_const_mul,xuCos_half_product]
          ring
      _ = _ := by
        apply Finset.sum_congr rfl; intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp_rw [mul_add, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_add_distrib]; have he : ∀ l : ℕ, j+l = n ↔ l = n-j := fun l => by omega
        simp_rw [he, Finset.sum_ite_eq', Finset.sum_ite_eq]
        simp [hj, Finset.mem_range.mpr (show n-j < n+1 by omega), ha j hjn]
        ring
  · intro j hj
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem xuBinomial_step (n : ℕ) :
    2*((n : ℝ)+1)*(((2*(n+1)).choose (n+1) : ℝ)/4^(n+1)) = (2*(n : ℝ)+1)*(((2*n).choose n : ℝ)/4^n) := by
  have hf (m : ℕ) : (((2*m).choose m : ℝ)/4^m) = ((2*m).factorial : ℝ) /
      ((m.factorial : ℝ)^2*4^m) := by
    rw [Nat.cast_choose]
    · rw [show 2*m-m = m by omega]
      ring
    · omega
  rw [hf (n+1),hf n,show 2*(n+1) = 2*n+1+1 by omega,
    Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),Nat.factorial_succ n,pow_succ]
  push_cast; field_simp
  ring

private theorem xuBinomial_interior (t : ℕ → ℝ)
    (ht : ∀ n : ℕ, 2*((n : ℝ)+1)*t (n+1) = (2*(n : ℝ)+1)*t n)
    (n j : ℕ) (hj : j ≤ n) :
    ((n : ℝ)+2)*t (j+1)*t (n-j+1) +
      ((n : ℝ)+1)*t j*t (n-j) =
    ((2*(n : ℝ)+3)/2)*(t (j+1)*t (n-j) +
        t j*t (n-j+1)) := by
  have hs (m : ℕ) : t (m+1) =
      (2*(m : ℝ)+1)*t m/(2*((m : ℝ)+1)) :=
    (eq_div_iff (by positivity)).mpr (by linarith [ht m])
  rw [hs j,hs (n-j),Nat.cast_sub hj]
  have h : 0 < (n : ℝ)-(j : ℝ)+1 := by
    linarith [show (j : ℝ) ≤ n by exact_mod_cast hj]
  field_simp; ring

private theorem xuBinomial_convolution_recurrence (t : ℕ → ℝ)
    (h₀ : t 0 = 1) (ht : ∀ n : ℕ, 2*((n : ℝ)+1)*t (n+1) = (2*(n : ℝ)+1)*t n)
    (n : ℕ) (c : ℕ → ℝ) :
    ((n : ℝ)+2)*(∑ j ∈ Finset.range (n+3), t j*t (n+2-j)*c j) +
      ((n : ℝ)+1)*(∑ j ∈ Finset.range (n+1), t j*t (n-j)*c (j+1)) =
    ((2*(n : ℝ)+3)/2)*
      ((∑ j ∈ Finset.range (n+2), t j*t (n+1-j)*c j) +
       (∑ j ∈ Finset.range (n+2), t j*t (n+1-j)*c (j+1))) := by
  rw [Finset.sum_range_succ _ (n+2), Finset.sum_range_succ' _ (n+1),
      Finset.sum_range_succ' (fun j => t j*t (n+1-j)*c j) (n+1),
      Finset.sum_range_succ (fun j => t j*t (n+1-j)*c (j+1)) (n+1)]
  simp only [Nat.sub_self,Nat.sub_zero,Nat.add_sub_add_right]; have hE := ht (n+1)
  push_cast at hE; rw [h₀]
  simp only [mul_one,one_mul]
  have hI :
      ((n : ℝ)+2)*(∑ j ∈ Finset.range (n+1), t (j+1)*t (n+1-j)*c (j+1)) +
      ((n : ℝ)+1)*(∑ j ∈ Finset.range (n+1), t j*t (n-j)*c (j+1)) =
      ((2*(n : ℝ)+3)/2)*
        ((∑ j ∈ Finset.range (n+1), t (j+1)*t (n-j)*c (j+1)) +
         (∑ j ∈ Finset.range (n+1), t j*t (n+1-j)*c (j+1))) := by
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [show n+1-j = n-j+1 by omega]
    calc
      _ = (((n : ℝ)+2)*t (j+1)*t (n-j+1) +
            ((n : ℝ)+1)*t j*t (n-j))*c (j+1) := by ring
      _ = _ := by rw [xuBinomial_interior t ht n j hjn]; ring
  have hrew (j : ℕ) : n+2-(j+1) = n+1-j := by omega
  simp_rw [hrew]
  linear_combination hI + (c 0+c (n+2))/2*hE


private theorem xuCosSum_recurrence (t : ℕ → ℝ)
    (h₀ : t 0 = 1) (ht : ∀ n : ℕ, 2*((n : ℝ)+1)*t (n+1) = (2*(n : ℝ)+1)*t n)
    (n : ℕ) (θ : ℝ) :
    let F := fun m : ℕ => ∑ j ∈ Finset.range (m+1), t j*t (m-j)*Real.cos (((m : ℝ)-2*j)*θ)
    ((n : ℝ)+2)*F (n+2)+((n : ℝ)+1)*F n = (2*(n : ℝ)+3)*Real.cos θ*F (n+1) := by
  let c := fun j : ℕ => Real.cos (((n : ℝ)+2-2*j)*θ)
  have h := xuBinomial_convolution_recurrence t h₀ ht n c
  have hc (j : ℕ) : c j+c (j+1) = 2*Real.cos θ*Real.cos (((n : ℝ)+1-2*j)*θ) := by
    dsimp [c]; push_cast
    rw [show ((n : ℝ)+2-2*j)*θ = ((n : ℝ)+1-2*j)*θ+θ by ring,
      show ((n : ℝ)+2-2*((j : ℝ)+1))*θ = ((n : ℝ)+1-2*j)*θ-θ by ring,
      Real.cos_add,Real.cos_sub]
    ring
  rw [← Finset.sum_add_distrib] at h; simp_rw [← mul_add,hc] at h
  dsimp only
  push_cast; dsimp [c] at h
  push_cast at h; have he (j : ℕ) : ((n : ℝ)+2-2*((j : ℝ)+1))*θ = ((n : ℝ)-2*j)*θ := by ring
  simp_rw [he] at h; rw [h, Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  ring
open Polynomial in
private theorem xuLegendre_endpoint_step {n : ℕ} {P T : Polynomial ℝ}
    (hP : xuMonicOrthogonal 0 n P) (hT : xuMonicOrthogonal 0 (n+1) T) :
    (2*(n : ℝ)+1)*T.eval 1 = ((n : ℝ)+1)*P.eval 1 := by
  have he := congrArg (eval 1) (xuLegendre_raise hP hT)
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,one_pow,mul_one,sub_self,zero_mul,sub_zero] at he
  exact he.symm

open Polynomial in
private theorem xuLegendre_normalized_recurrence {n : ℕ} {S P T : Polynomial ℝ}
    (hS : xuMonicOrthogonal 0 n S) (hP : xuMonicOrthogonal 0 (n+1) P)
    (hT : xuMonicOrthogonal 0 (n+2) T) (x : ℝ) :
    ((n : ℝ)+2)*(T.eval x/T.eval 1)+((n : ℝ)+1)*(S.eval x/S.eval 1) =
        (2*(n : ℝ)+3)*x*(P.eval x/P.eval 1) := by
  have he₁ := xuLegendre_endpoint_step hS hP
  have he₂ := xuLegendre_endpoint_step hP (show xuMonicOrthogonal 0 (n+1+1) T from hT); push_cast at he₂
  have hp := xuOrthogonal_endpoint_pos hP; have hs := xuOrthogonal_endpoint_pos hS
  have ht := xuOrthogonal_endpoint_pos hT
  have hsr : S.eval 1 = (2*(n : ℝ)+1)*P.eval 1/((n : ℝ)+1) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  have htr : T.eval 1 = ((n : ℝ)+2)*P.eval 1/(2*(n : ℝ)+3) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  have h := congrArg (eval x) (xuLegendre_three_term hS hP hT); simp only [eval_mul,eval_X,eval_add,eval_C] at h
  rw [hsr,htr]
  calc
    _ = (2*(n : ℝ)+3)*(T.eval x + (((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3)))*S.eval x)/P.eval 1 := by
      field_simp
    _ = _ := by rw [← h]; ring

open Polynomial in
private theorem xuLegendre_cosine_expansion (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n)) (θ : ℝ) (n : ℕ) :
    let t := fun j : ℕ => ((2*j).choose j : ℝ)/4^j
    (Q 0 n).eval (Real.cos θ)/(Q 0 n).eval 1 =
      ∑ j ∈ Finset.range (n+1), t j*t (n-j)*Real.cos (((n : ℝ)-2*j)*θ) := by
  intro t
  induction n using Nat.twoStepInduction with
  | zero =>
      have hP : Q 0 0 = 1 := by
        have hc := (hQ 0).1.coeff_natDegree; rw [(hQ 0).2.1] at hc
        exact (Polynomial.eq_C_of_natDegree_eq_zero (hQ 0).2.1).trans (by rw [hc,C_1])
      rw [hP]; norm_num [t]
  | one =>
      have hP : Q 0 1 = X := by
        have hp := xuOrthogonal_parity (hQ 1) 0; simp only [neg_zero,pow_one,neg_one_mul] at hp
        have hc : (Q 0 1).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; linarith
        rw [(hQ 1).1.eq_X_add_C (hQ 1).2.1,hc,C_0,add_zero]
      rw [hP]; norm_num [t,Finset.sum_range_succ,Real.cos_neg]
      ring
  | more n ih₁ ih₂ =>
      have h := xuLegendre_normalized_recurrence (hQ n) (hQ (n+1)) (hQ (n+2)) (Real.cos θ); rw [ih₁,ih₂] at h
      have hc := xuCosSum_recurrence t (by norm_num [t]) xuBinomial_step n θ
      dsimp only at hc; have hpos : 0 < (n : ℝ)+2 := by positivity
      apply (mul_left_cancel₀ hpos.ne'); linarith
private theorem xuLegendre_singular_exact (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n)) (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi/2, (Q 0 n).eval (Real.cos θ)^2)/(Q 0 n).eval 1^2 =
      (Real.pi/2)*∑ j ∈ Finset.range (n+1),
        (((2*j).choose j : ℝ)/4^j)^2*(((2*(n-j)).choose (n-j) : ℝ)/4^(n-j))^2 := by
  rw [div_eq_mul_inv,← intervalIntegral.integral_mul_const]
  simp_rw [← div_eq_mul_inv,← div_pow,xuLegendre_cosine_expansion Q hQ]
  let t := fun j : ℕ => ((2*j).choose j : ℝ)/4^j
  change (∫ θ in (0 : ℝ)..Real.pi/2,
      (∑ j ∈ Finset.range (n+1), (t j*t (n-j))*Real.cos (((n : ℝ)-2*j)*θ))^2) =
      (Real.pi/2)*∑ j ∈ Finset.range (n+1), (t j)^2*(t (n-j))^2
  rw [xuCos_parseval _ n (fun j hj => by rw [Nat.sub_sub_self hj,mul_comm])]
  simp_rw [mul_pow]
private theorem xuCentral_binomial_shifted (n : ℕ) :
    |(((2*n).choose n : ℝ)/4^n)^2 - 1/(Real.pi*((n : ℝ)+1))| ≤
      4/((n : ℝ)+1)^2 := by
  by_cases hn : n = 0
  · subst n
    have hp := Real.pi_gt_three; norm_num
    rw [abs_le]
    constructor <;> apply le_of_lt <;> linarith [show 0 < Real.pi⁻¹ by positivity,
      show Real.pi⁻¹ < 1 by exact inv_lt_one_of_one_lt₀ (by linarith)]
  · have hn' : 1 ≤ n := by omega
    have hn0 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
    have hnpos : 0 < (n : ℝ) := by positivity
    let N : ℝ := n; let w := (((2*n).choose n : ℝ)/4^n)^2
    have h := xuCentral_binomial_bounds n hn'
    have h₁ : |w - 1/(Real.pi*N)| ≤ 1/(2*Real.pi*N^2) := by
      rw [abs_of_nonpos (by linarith [h.1] : w - 1/(Real.pi*N) ≤ 0)]
      simpa only [neg_sub] using h.2
    have h₂ : |1/(Real.pi*N)-1/(Real.pi*(N+1))| = 1/(Real.pi*N*(N+1)) := by
      rw [show 1/(Real.pi*N)-1/(Real.pi*(N+1)) = 1/(Real.pi*N*(N+1)) by
            field_simp [show N ≠ 0 from hnpos.ne', show N+1 ≠ 0 by positivity]; ring,
          abs_of_pos (by positivity)]
    change |w - 1/(Real.pi*(N+1))| ≤ 4/(N+1)^2
    calc
      _ ≤ |w-1/(Real.pi*N)| + |1/(Real.pi*N)-1/(Real.pi*(N+1))| := by
        convert abs_add_le (w-1/(Real.pi*N)) (1/(Real.pi*N)-1/(Real.pi*(N+1))) using 2 <;> ring
      _ ≤ 1/(2*Real.pi*N^2)+1/(Real.pi*N*(N+1)) := by rw [h₂]; gcongr
      _ ≤ 4/(N+1)^2 := by
        have hN : 1 ≤ N := hn0; have hN2 : (N+1)^2 ≤ 4*N^2 := by nlinarith
        have hN3 : N+1 ≤ 2*N := by linarith
        have hp := Real.pi_gt_three
        have hA : 1/(2*Real.pi*N^2) ≤ 1/(N+1)^2 := by
          apply one_div_le_one_div_of_le (by positivity)
          calc
            _ ≤ 4*N^2 := hN2
            _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi-4 by linarith) (sq_nonneg N)]
        have hB : 1/(Real.pi*N*(N+1)) ≤ 1/(N+1)^2 := by
          apply one_div_le_one_div_of_le (by positivity)
          calc
            _ ≤ 2*N*(N+1) := by nlinarith [mul_nonneg (show 0 ≤ N+1 by positivity) (show 0 ≤ N-1 by linarith)]
            _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ Real.pi-2 by linarith) (show 0 ≤ N*(N+1) by positivity)]
        calc
          _ ≤ 1/(N+1)^2+1/(N+1)^2 := add_le_add hA hB
          _ ≤ _ := by rw [← add_div]; gcongr; norm_num
private theorem xuHarmonic_convolution (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), 1/(((j : ℝ)+1)*((n-j : ℕ)+1))) =
      2*(harmonic (n+1) : ℝ)/((n : ℝ)+2) := by
  have hsum : (∑ j ∈ Finset.range (n+1), 1/((j : ℝ)+1)) = (harmonic (n+1) : ℝ) := by
    unfold harmonic; push_cast
    apply Finset.sum_congr rfl; intro j hj
    push_cast; ring
  have href : (∑ j ∈ Finset.range (n+1), 1/((n-j : ℕ)+1 : ℝ)) =
      ∑ j ∈ Finset.range (n+1), 1/((j : ℝ)+1) := by
    rw [← Finset.sum_range_reflect (fun j => 1/((j : ℝ)+1)) (n+1)]; simp only [Nat.add_sub_cancel]
  apply (eq_div_iff (by positivity : (n : ℝ)+2 ≠ 0)).mpr
  rw [← hsum,mul_comm,Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (n+1), (1/((j : ℝ)+1)+1/((n-j : ℕ)+1 : ℝ)) := by
      apply Finset.sum_congr rfl; intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hm : 0 < ((n-j : ℕ) : ℝ)+1 := by positivity
      field_simp; rw [Nat.cast_sub hjn]
      ring
    _ = _ := by rw [Finset.sum_add_distrib,href]; ring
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
private theorem xuConvolution_error (d : ℕ → ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hd : ∀ j, |d j| ≤ C/((j : ℝ)+1)^2) (n : ℕ) :
    let a := fun j : ℕ => 1/((j : ℝ)+1)
    let H := ∑ j ∈ Finset.range (n+1), a j*a (n-j)
    |(∑ j ∈ Finset.range (n+1), (c*a j+d j)*(c*a (n-j)+d (n-j))) -
      (c^2*H+2*c/((n : ℝ)+1)*(∑' j, d j))| ≤
      (2 * |c| * C+C^2)*H/((n : ℝ)+1)+2 * |c| * C/((n : ℝ)+1)^2 := by
  intro a H; let N : ℝ := (n : ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨hs,ht⟩ := xuSummable_quadratic_error d C hC hd
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have hH : 0 ≤ H := Finset.sum_nonneg (fun j _ => by positivity)
  have hsym : (∑ j ∈ Finset.range (n+1), a j*d (n-j)) =
      ∑ j ∈ Finset.range (n+1), d j*a (n-j) := by
    rw [← Finset.sum_range_reflect (fun j => d j*a (n-j)) (n+1)]; apply Finset.sum_congr rfl
    intro j hj; simp only [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    ring
  have hsplit :
      (∑ j ∈ Finset.range (n+1), (c*a j+d j)*(c*a (n-j)+d (n-j))) =
      c^2*H+2*c*(∑ j ∈ Finset.range (n+1), d j*a (n-j))+
        ∑ j ∈ Finset.range (n+1), d j*d (n-j) := by
    dsimp [H]
    calc
      _ = ∑ j ∈ Finset.range (n+1),
          (c^2*(a j*a (n-j))+c*(a j*d (n-j))+c*(d j*a (n-j))+d j*d (n-j)) := by
        apply Finset.sum_congr rfl; intro j hj
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsym]; ring
  have hprod (j : ℕ) (hj : j ≤ n) : a j*a (n-j) ≤ 1/N := by
    dsimp [a,N]; rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [Nat.cast_sub hj]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr (show (j : ℝ) ≤ n by exact_mod_cast hj))]
  have hcross :
      |(∑ j ∈ Finset.range (n+1), d j*a (n-j)) -
        (∑ j ∈ Finset.range (n+1), d j)/N| ≤ C*H/N := by
    rw [Finset.sum_div,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), |d j*a (n-j)-d j/N| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n+1), C*(a j*a (n-j))/N := by
        apply Finset.sum_le_sum; intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
        have he : a (n-j)-1/N = (j : ℝ)*a (n-j)/N := by
          dsimp [a,N]; have hk : 0 < ((n-j : ℕ) : ℝ)+1 := by positivity
          field_simp; rw [Nat.cast_sub hjn]
          ring
        rw [show d j*a (n-j)-d j/N = d j*(a (n-j)-1/N) by ring,
          he,abs_mul,abs_of_nonneg (show 0 ≤ (j : ℝ)*a (n-j)/N by positivity)]
        calc
          _ ≤ (C/((j : ℝ)+1)^2)*((j : ℝ)*a (n-j)/N) :=
            mul_le_mul_of_nonneg_right (hd j) (by positivity)
          _ ≤ _ := by
            dsimp [a]; have hjpos : 0 < (j : ℝ)+1 := by positivity
            have hk : 0 < ((n-j : ℕ) : ℝ)+1 := by positivity
            apply (le_of_sub_nonneg)
            have he : C*(1/((j : ℝ)+1)*(1/((n-j : ℕ)+1 : ℝ)))/N -
                C/((j : ℝ)+1)^2*((j : ℝ)*(1/((n-j : ℕ)+1 : ℝ))/N) =
                C/(((j : ℝ)+1)^2*((n-j : ℕ)+1 : ℝ)*N) := by
              field_simp; ring
            rw [he]; positivity
      _ = _ := by simp only [H,Finset.sum_div,Finset.mul_sum]
  have hquad : |∑ j ∈ Finset.range (n+1), d j*d (n-j)| ≤ C^2*H/N := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), |d j*d (n-j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n+1), C^2*(a j*a (n-j))/N := by
        apply Finset.sum_le_sum; intro j hj
        rw [abs_mul]
        calc
          _ ≤ (C/((j : ℝ)+1)^2)*(C/((n-j : ℕ)+1 : ℝ)^2) :=
            mul_le_mul (hd j) (hd (n-j)) (abs_nonneg _) (by positivity)
          _ = C^2*(a j*a (n-j))*(a j*a (n-j)) := by
            dsimp [a]; simp only [div_eq_mul_inv,← inv_pow]
            ring
          _ ≤ C^2*(a j*a (n-j))*(1/N) :=
            mul_le_mul_of_nonneg_left (hprod j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (by positivity)
          _ = _ := by ring
      _ = _ := by simp only [H,Finset.mul_sum,Finset.sum_div]
  have htail : |(∑ j ∈ Finset.range (n+1), d j)/N - (∑' j, d j)/N| ≤ C/N^2 := by
    rw [← sub_div,abs_div,abs_of_pos hN,abs_sub_comm]; have h := ht (n+1) (by omega)
    push_cast at h; change |(∑' j, d j)-∑ j ∈ Finset.range (n+1), d j| ≤ C/N at h
    calc
      _ ≤ (C/N)/N := div_le_div_of_nonneg_right h hN.le
      _ = _ := by ring
  have he : |(∑ j ∈ Finset.range (n+1), d j*a (n-j)) - (∑' j, d j)/N| ≤
      C*H/N+C/N^2 := by
    calc
      _ ≤ |(∑ j ∈ Finset.range (n+1), d j*a (n-j))-(∑ j ∈ Finset.range (n+1), d j)/N|+
        |(∑ j ∈ Finset.range (n+1), d j)/N-(∑' j, d j)/N| := by
          convert abs_add_le ((∑ j ∈ Finset.range (n+1), d j*a (n-j))-(∑ j ∈ Finset.range (n+1), d j)/N)
            ((∑ j ∈ Finset.range (n+1), d j)/N-(∑' j, d j)/N) using 2 <;> ring
      _ ≤ _ := add_le_add hcross htail
  rw [hsplit,show c^2*H+2*c*(∑ j ∈ Finset.range (n+1), d j*a (n-j))+
        (∑ j ∈ Finset.range (n+1), d j*d (n-j)) -
        (c^2*H+2*c/N*(∑' j, d j)) =
      2*c*((∑ j ∈ Finset.range (n+1), d j*a (n-j))-(∑' j, d j)/N)+
        ∑ j ∈ Finset.range (n+1), d j*d (n-j) by ring]
  calc
    _ ≤ |2*c*((∑ j ∈ Finset.range (n+1), d j*a (n-j))-(∑' j, d j)/N)|+
      |∑ j ∈ Finset.range (n+1), d j*d (n-j)| := abs_add_le _ _
    _ ≤ (2 * |c|)*(C*H/N+C/N^2)+C^2*H/N := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) hquad
    _ = _ := by change _ = (2 * |c| * C+C^2)*H/N+2 * |c| * C/N^2; ring
private theorem xuHarmonic_approx (n : ℕ) (hn : 1 ≤ n) :
    |(harmonic (n+1) : ℝ)-Real.log (n : ℝ)-Real.eulerMascheroniConstant| ≤ 2/(n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have h₁ := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (n+1)
  have h₂ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n+1)
  simp only [Real.eulerMascheroniSeq,Real.eulerMascheroniSeq',Nat.succ_ne_zero,
    ite_false,Nat.cast_add,Nat.cast_one] at h₁ h₂
  have hlog : Real.log (n : ℝ) ≤ Real.log ((n : ℝ)+1) :=
    Real.log_le_log hn0 (by linarith)
  rw [abs_of_nonneg (by linarith)]
  have h := Real.log_le_sub_one_of_pos
    (show 0 < ((n : ℝ)+1+1)/(n : ℝ) by positivity)
  rw [Real.log_div (by positivity) hn0.ne',
    show ((n : ℝ)+1+1)/(n : ℝ)-1 = 2/(n : ℝ) by field_simp; ring] at h
  linarith
private theorem xuSingular_bound_of_constant (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n))
    (hconst : (∑' j : ℕ, ((((2*j).choose j : ℝ)/4^j)^2 -
        1/(Real.pi*((j : ℝ)+1)))) = 4*Real.log 2/Real.pi) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |(∫ θ in (0 : ℝ)..Real.pi/2, (Q 0 n).eval (Real.cos θ)^2) / (Q 0 n).eval 1^2 -
        (Real.log (n : ℝ)+Real.eulerMascheroniConstant+4*Real.log 2)/(Real.pi*(n : ℝ))| ≤
      A * Real.log (n : ℝ)/(n : ℝ)^2 := by
  let c := 1/Real.pi; let l := Real.log 2
  let K := 1+2/l; let D := 4*l/Real.pi
  let E := (8*c+16)*2*K+8*c/l; let F := 2*c^2*(2/l+2*K)+2*c*D/l
  have hc : 0 < c := by dsimp [c]; positivity
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨(Real.pi/2)*(E+F),by positivity,?_⟩
  intro n hn; let N : ℝ := n
  let L := Real.log N; let M := L+Real.eulerMascheroniConstant
  let G : ℝ := harmonic (n+1); let w := fun j : ℕ => (((2*j).choose j : ℝ)/4^j)^2
  let d := fun j : ℕ => w j - c*(1/((j : ℝ)+1))
  let B := ∑ j ∈ Finset.range (n+1), w j*w (n-j)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN2 : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hL : l ≤ L := Real.log_le_log (by norm_num) hN2
  have hL0 : 0 < L := hl.trans_le hL
  have hOne : 1 ≤ L/l := (le_div_iff₀ hl).mpr (by simpa using hL)
  have hM : 0 < M := by dsimp [M]; linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hMb : M ≤ K*L := by
    dsimp [M,K]; rw [show (1+2/l)*L = L+2*(L/l) by ring]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hG : |G-M| ≤ 2/N := by
    dsimp [G,M,L,N]
    convert xuHarmonic_approx n (by omega) using 2 <;> ring
  have hGb : G ≤ K*L := by
    have hdiff := (abs_le.mp hG).2
    have hsmall : 2/N ≤ 1 := (div_le_iff₀ hN).mpr (by linarith)
    dsimp [M] at hdiff; dsimp [K]
    rw [show (1+2/l)*L = L+2*(L/l) by ring]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hG0 : 0 ≤ G := by dsimp [G]; exact_mod_cast (harmonic_pos (Nat.succ_ne_zero n)).le
  have hd (j : ℕ) : |d j| ≤ 4/((j : ℝ)+1)^2 := by
    dsimp [d,w,c]; rw [one_div_mul_one_div]
    exact xuCentral_binomial_shifted j
  have hds : (∑' j : ℕ, d j) = D := by
    dsimp [d,w,c,D,l]; simp_rw [one_div_mul_one_div]
    exact hconst
  have hconv := xuConvolution_error d 4 c (by norm_num) hd n
  dsimp only at hconv
  simp_rw [show ∀ j : ℕ, c*(1/((j : ℝ)+1))+d j = w j from fun j => by dsimp [d]; ring,
    one_div_mul_one_div] at hconv
  rw [xuHarmonic_convolution, hds, abs_of_pos hc] at hconv
  change |B-(c^2*(2*G/(N+2))+2*c/(N+1)*D)| ≤
    (2*c*4+4^2)*(2*G/(N+2))/(N+1)+2*c*4/(N+1)^2 at hconv
  let U := 2*c^2*G/(N+2)+2*c*D/(N+1)
  have hU : |B-U| ≤ E*L/N^2 := by
    dsimp [U]
    rw [show 2*c^2*G/(N+2)+2*c*D/(N+1) =
      c^2*(2*G/(N+2))+2*c/(N+1)*D by ring]
    refine hconv.trans ?_
    have h₁ : 2*G/(N+2) ≤ 2*(K*L)/N := by
      calc
        _ ≤ 2*G/N := div_le_div_of_nonneg_left (by positivity) hN (by linarith)
        _ ≤ _ := by gcongr
    have h₂ : (2*c*4+4^2)*(2*G/(N+2))/(N+1) ≤
        (8*c+16)*2*K*L/N^2 := by
      calc
        _ ≤ (2*c*4+4^2)*(2*G/(N+2))/N :=
          div_le_div_of_nonneg_left (by positivity) hN (by linarith)
        _ ≤ (2*c*4+4^2)*(2*(K*L)/N)/N := by gcongr
        _ = _ := by ring
    have h₃ : 2*c*4/(N+1)^2 ≤ (8*c/l)*L/N^2 := by
      calc
        _ ≤ 2*c*4/N^2 := by gcongr; linarith
        _ ≤ (2*c*4/N^2)*(L/l) := le_mul_of_one_le_right (by positivity) hOne
        _ = _ := by ring
    dsimp [E]
    calc
      _ ≤ (8*c+16)*2*K*L/N^2+(8*c/l)*L/N^2 := add_le_add h₂ h₃
      _ = _ := by ring
  have hRat : |G/(N+2)-M/N| ≤ (2/l+2*K)*L/N^2 := by
    rw [show G/(N+2)-M/N = (G-M)/(N+2)-2*M/(N*(N+2)) by
      field_simp [hN.ne',show N+2 ≠ 0 by positivity]; ring]
    calc
      _ ≤ |(G-M)/(N+2)|+|2*M/(N*(N+2))| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((G-M)/(N+2)) (-(2*M/(N*(N+2))))
      _ ≤ (2/N)/(N+2)+2*M/(N*(N+2)) := by
        rw [abs_div,abs_of_pos (by positivity : 0 < N+2),abs_of_pos (by positivity : 0 < 2*M/(N*(N+2)))]
        exact add_le_add (div_le_div_of_nonneg_right hG (by positivity)) le_rfl
      _ ≤ (2/N)/N+2*(K*L)/(N*N) := by gcongr <;> linarith
      _ ≤ (2/N^2)*(L/l)+2*(K*L)/(N*N) := by
        rw [show (2/N)/N = 2/N^2 by ring]
        exact add_le_add (le_mul_of_one_le_right (by positivity) hOne) le_rfl
      _ = _ := by ring
  have hRat' : |D/(N+1)-D/N| ≤ (D/l)*L/N^2 := by
    rw [show D/(N+1)-D/N = -(D/(N*(N+1))) by
      field_simp [hN.ne',show N+1 ≠ 0 by positivity]; ring,abs_neg,abs_of_pos (by positivity)]
    calc
      _ ≤ D/N^2 := by gcongr; nlinarith
      _ ≤ (D/N^2)*(L/l) := le_mul_of_one_le_right (by positivity) hOne
      _ = _ := by ring
  have hV : |U-(2*c^2*M/N+2*c*D/N)| ≤ F*L/N^2 := by
    dsimp [U]
    rw [show 2*c^2*G/(N+2)+2*c*D/(N+1)-(2*c^2*M/N+2*c*D/N) =
      (2*c^2)*(G/(N+2)-M/N)+2*c*(D/(N+1)-D/N) by ring]
    calc
      _ ≤ |(2*c^2)*(G/(N+2)-M/N)|+|2*c*(D/(N+1)-D/N)| := abs_add_le _ _
      _ ≤ (2*c^2)*((2/l+2*K)*L/N^2)+2*c*((D/l)*L/N^2) := by
        rw [abs_mul (2*c^2),abs_mul (2*c),abs_of_pos (show 0 < 2*c^2 by positivity),abs_of_pos (show 0 < 2*c by positivity)]
        exact add_le_add (mul_le_mul_of_nonneg_left hRat (by positivity))
          (mul_le_mul_of_nonneg_left hRat' (by positivity))
      _ = _ := by dsimp [F]; ring
  have hB : |B-(2*c^2*M/N+2*c*D/N)| ≤ (E+F)*L/N^2 := by
    calc
      _ ≤ |B-U|+|U-(2*c^2*M/N+2*c*D/N)| := by
        convert abs_add_le (B-U) (U-(2*c^2*M/N+2*c*D/N)) using 2 <;> ring
      _ ≤ E*L/N^2+F*L/N^2 := add_le_add hU hV
      _ = _ := by ring
  rw [xuLegendre_singular_exact Q hQ]
  change |(Real.pi/2)*B-(Real.log N+Real.eulerMascheroniConstant+4*Real.log 2)/(Real.pi*N)| ≤ _
  rw [show (Real.log N+Real.eulerMascheroniConstant+4*Real.log 2)/(Real.pi*N) =
    (Real.pi/2)*(2*c^2*M/N+2*c*D/N) by dsimp [c,M,L,D,l]; field_simp <;> ring,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < Real.pi/2)]
  calc
    _ ≤ (Real.pi/2)*((E+F)*L/N^2) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by dsimp [L,N]; ring
private theorem xuHalf_multichoose (n : ℕ) :
    Ring.multichoose (1/2 : ℝ) n = ((2*n).choose n : ℝ)/4^n := by
  induction n with
  | zero => norm_num [Ring.multichoose_zero_right]
  | succ n ih =>
      have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2 : ℝ) (n+1)
      rw [ascPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_add,
        Polynomial.smeval_X,← Polynomial.C_eq_natCast,Polynomial.smeval_C,
        ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,ih,Nat.factorial_succ] at h
      simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_succ] at h; have hn : 0 < (n.factorial : ℝ) := by positivity
      have he : ((n : ℝ)+1)*Ring.multichoose (1/2 : ℝ) (n+1) =
          (((2*n).choose n : ℝ)/4^n)*(1/2+n) := by
        apply mul_left_cancel₀ hn.ne'
        linear_combination h
      have hb := xuBinomial_step n; have hh : 0 < 2*((n : ℝ)+1) := by positivity
      apply mul_left_cancel₀ hh.ne'; linarith

private theorem xuBinomial_hasSum (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => (((2*n).choose n : ℝ)/4^n)*x^n) (1/Real.sqrt (1-x)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2)).hasSum
      (show x ∈ Metric.eball (0 : ℝ) 1 by
        simpa [Metric.mem_eball,edist_dist,Real.dist_eq,ENNReal.ofReal_lt_one] using hx)
  simp only [zero_add,FormalMultilinearSeries.ofScalars] at h; rw [Real.sqrt_eq_rpow]
  convert h using 1
  ext n; rw [← Ring.multichoose_eq,xuHalf_multichoose]
  simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply]
private theorem xuCos_moment (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi/2, Real.cos θ^(2*n)) =
      (Real.pi/2)*(((2*n).choose n : ℝ)/4^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,integral_cos_pow,ih]
    simp only [Real.cos_pi_div_two,Real.sin_zero,mul_zero,zero_pow (Nat.succ_ne_zero _),
      Real.sin_pi_div_two,zero_mul,sub_zero,zero_div,zero_add]
    have h := xuBinomial_step n; have hne : 2*((n : ℝ)+1) ≠ 0 := by positivity
    have h' : (((2*(n+1)).choose (n+1) : ℝ)/4^(n+1)) =
        (2*(n : ℝ)+1)*(((2*n).choose n : ℝ)/4^n)/(2*((n : ℝ)+1)) :=
      (eq_div_iff hne).mpr (by linarith)
    rw [← show 2*(n+1) = 2*n+2 by omega,h']
    push_cast; rw [show (2*(n : ℝ)+2) = 2*((n : ℝ)+1) by ring]
    ring
private theorem xuBinomial_le_one (n : ℕ) : ((2*n).choose n : ℝ)/4^n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h := xuBinomial_step n; have hn : 0 < 2*((n : ℝ)+1) := by positivity
    apply (mul_le_mul_iff_of_pos_left hn).mp; rw [h,mul_one]
    calc
      _ ≤ (2*(n : ℝ)+1)*1 := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by linarith

private theorem xuBinomial_generating (z : ℝ) (hz : 0 ≤ z) (hz₁ : z < 1) :
    HasSum (fun n : ℕ => (((2*n).choose n : ℝ)/4^n)^2*z^n)
      ((2/Real.pi)*(∫ θ in (0 : ℝ)..Real.pi/2, 1/Real.sqrt (1-z*Real.cos θ^2))) := by
  let t := fun n : ℕ => ((2*n).choose n : ℝ)/4^n
  have htn (n : ℕ) : 0 ≤ t n := by dsimp [t]; positivity
  have htb (n : ℕ) : t n ≤ 1 := xuBinomial_le_one n
  have hcos (θ : ℝ) : Real.cos θ^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)]
  have hx (θ : ℝ) : 0 ≤ z*Real.cos θ^2 ∧ z*Real.cos θ^2 ≤ z :=
    ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left (hcos θ) hz]⟩
  have hs := summable_geometric_of_lt_one hz hz₁
  have hi : HasSum (fun n : ℕ => ∫ θ in (0 : ℝ)..Real.pi/2, t n*(z*Real.cos θ^2)^n)
      (∫ θ in (0 : ℝ)..Real.pi/2, 1/Real.sqrt (1-z*Real.cos θ^2)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => z^n)
    · intro j
      exact (show Continuous (fun θ : ℝ => t j*(z*Real.cos θ^2)^j) by fun_prop).aestronglyMeasurable
    · intro j
      filter_upwards [] with θ _; rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      calc
        _ ≤ 1*(z*Real.cos θ^2)^j := mul_le_mul_of_nonneg_right (htb j) (by positivity)
        _ ≤ _ := by rw [one_mul]; gcongr; exact (hx θ).2
    · exact Filter.Eventually.of_forall (fun θ _ => hs)
    · exact intervalIntegrable_const
    · filter_upwards [] with θ _
      exact xuBinomial_hasSum _ (by rw [abs_of_nonneg (hx θ).1]; exact (hx θ).2.trans_lt hz₁)
  have he (n : ℕ) :
      (∫ θ in (0 : ℝ)..Real.pi/2, t n*(z*Real.cos θ^2)^n) =
        (Real.pi/2)*(t n)^2*z^n := by
    simp_rw [mul_pow,← pow_mul]
    rw [show (fun θ : ℝ => t n*(z^n*Real.cos θ^(2*n))) =
      fun θ => (t n*z^n)*Real.cos θ^(2*n) from funext (fun θ => by ring),
      intervalIntegral.integral_const_mul,xuCos_moment]
    dsimp [t]; ring
  simp_rw [he] at hi
  convert hi.mul_left (2/Real.pi) using 1
  ext n; dsimp [t]
  field_simp
private theorem xuElliptic_main (z : ℝ) (hz : 0 < z) (hz₁ : z < 1) :
    (∫ θ in (0 : ℝ)..Real.pi/2, Real.cos θ/Real.sqrt (1-z*Real.cos θ^2)) =
      (Real.log (1+Real.sqrt z)-Real.log (1-z)/2)/Real.sqrt z := by
  let r := fun θ : ℝ => Real.sqrt (1-z*Real.cos θ^2); let s := Real.sqrt z
  let f := fun θ : ℝ => Real.log (s*Real.sin θ+r θ)/s
  have hs : 0 < s := Real.sqrt_pos.2 hz; have hsq : s^2 = z := Real.sq_sqrt hz.le
  have hrad (θ : ℝ) : 0 < 1-z*Real.cos θ^2 := by
    have hcos : Real.cos θ^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)]
    nlinarith [mul_le_mul_of_nonneg_left hcos hz.le]
  have hr (θ : ℝ) : 0 < r θ := Real.sqrt_pos.2 (hrad θ)
  have hcont : Continuous (fun θ : ℝ => Real.cos θ/r θ) :=
    Real.continuous_cos.div (by dsimp [r]; fun_prop) (fun θ => (hr θ).ne')
  have hder (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) (Real.pi/2)) :
      HasDerivAt f (Real.cos θ/r θ) θ := by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi/2)] at hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    have hl : 0 < s*Real.sin θ+r θ := add_pos_of_nonneg_of_pos (mul_nonneg hs.le hsin) (hr θ)
    have hd : HasDerivAt (fun t : ℝ => 1-z*Real.cos t^2)
        (2*z*Real.cos θ*Real.sin θ) θ := by
      convert (hasDerivAt_const θ (1 : ℝ)).sub (((Real.hasDerivAt_cos θ).pow 2).const_mul z) using 1 <;> ring
    have hdr : HasDerivAt r (z*Real.cos θ*Real.sin θ/r θ) θ := by
      convert hd.sqrt (hrad θ).ne' using 1
      · dsimp [r]
        ring
    have hh := (((Real.hasDerivAt_sin θ).const_mul s).add hdr).log hl.ne'
    convert hh.div_const s using 1
    simp only [Pi.add_apply]; field_simp [hs.ne', (hr θ).ne',hl.ne']
    linear_combination Real.cos θ*Real.sin θ*hsq
  change (∫ θ in (0 : ℝ)..Real.pi/2, Real.cos θ/r θ) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]; dsimp [f,r,s]
  simp only [Real.sin_pi_div_two,Real.cos_pi_div_two,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,
    Real.sqrt_one,mul_one,Real.sin_zero,zero_add,Real.cos_zero,one_pow]
  rw [Real.log_sqrt (by linarith : 0 ≤ 1-z),add_comm (Real.sqrt z) 1]
  ring
private theorem xuElliptic_correction_lim (z : ℕ → ℝ)
    (hz : ∀ n, z n ∈ Set.Ioo 0 1) (ht : Filter.Tendsto z Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => ∫ θ in (0 : ℝ)..Real.pi/2,
        (1-Real.cos θ)/Real.sqrt (1-z n*Real.cos θ^2)) Filter.atTop (nhds (Real.log 2)) := by
  have hpi : (0 : ℝ) ≤ Real.pi/2 := by positivity
  have hInt : (∫ θ in (0 : ℝ)..Real.pi/2, Real.sin θ/(1+Real.cos θ)) = Real.log 2 := by
    have hp (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) (Real.pi/2)) : 0 < 1+Real.cos θ := by
      rw [Set.uIcc_of_le hpi] at hθ
      have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [hθ.1,hθ.2])
      linarith
    have hd (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) (Real.pi/2)) :
      HasDerivAt (fun x : ℝ => -Real.log (1+Real.cos x)) (Real.sin θ/(1+Real.cos θ)) θ := by
      convert (((Real.hasDerivAt_cos θ).const_add 1).log (hp θ hθ).ne').neg using 1 <;> ring
    have hcont : ContinuousOn (fun θ : ℝ => Real.sin θ/(1+Real.cos θ)) (Set.uIcc 0 (Real.pi/2)) :=
      Real.continuous_sin.continuousOn.div (by fun_prop) (fun θ hθ => (hp θ hθ).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; norm_num
  rw [← hInt]; apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · filter_upwards [] with n
    exact (show Measurable (fun θ : ℝ => (1-Real.cos θ)/Real.sqrt (1-z n*Real.cos θ^2)) by fun_prop).aestronglyMeasurable
  · filter_upwards [] with n
    filter_upwards [] with θ hθ; rw [Set.uIoc_of_le hpi] at hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [hθ.1,hθ.2])
    have h₁ : Real.sin θ ≤ Real.sqrt (1-z n*Real.cos θ^2) := by
      have hle : Real.sin θ^2 ≤ 1-z n*Real.cos θ^2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg (sub_nonneg.mpr (hz n).2.le) (sq_nonneg (Real.cos θ))]
      rw [← Real.sqrt_sq hs.le]; exact Real.sqrt_le_sqrt hle
    have h₂ : 1-Real.cos θ ≤ Real.sin θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hs.le hc,
        Real.sin_le_one θ,Real.cos_le_one θ]
    rw [Real.norm_eq_abs,abs_of_nonneg (by
      exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) (Real.sqrt_nonneg _))]
    exact (div_le_one (hs.trans_le h₁)).mpr (h₂.trans h₁)
  · exact intervalIntegrable_const
  · filter_upwards [] with θ hθ
    rw [Set.uIoc_of_le hpi] at hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [hθ.1,hθ.2])
    have he : Real.sqrt (1-1*Real.cos θ^2) = Real.sin θ := by
      rw [one_mul,← Real.sin_sq,Real.sqrt_sq hs.le]
    have h := (tendsto_const_nhds (x := 1 - Real.cos θ)).div
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (ht.mul tendsto_const_nhds))) (by rw [he]; exact hs.ne')
    change Filter.Tendsto (fun n => (1-Real.cos θ)/Real.sqrt (1-z n*Real.cos θ^2))
      Filter.atTop (nhds ((1-Real.cos θ)/Real.sqrt (1-1*Real.cos θ^2))) at h
    rw [he] at h
    have heq : (1-Real.cos θ)/Real.sin θ = Real.sin θ/(1+Real.cos θ) := by
      field_simp [hs.ne',show 1+Real.cos θ ≠ 0 by linarith]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rwa [heq] at h
private theorem xuCorrected_series_rep (z : ℝ) (hz : 0 < z) (hz₁ : z < 1) :
    (∑' j : ℕ, ((((2*j).choose j : ℝ)/4^j)^2-1/(Real.pi*((j : ℝ)+1)))*z^j) =
      (2/Real.pi)*
      (Real.log (1+Real.sqrt z)/Real.sqrt z +
      (1-z)*Real.log (1-z)/(2*z*(1+Real.sqrt z)) +
      ∫ θ in (0 : ℝ)..Real.pi/2, (1-Real.cos θ)/Real.sqrt (1-z*Real.cos θ^2)) := by
  have h₁ := xuBinomial_generating z hz.le hz₁
  have h₂ := (Real.hasSum_pow_div_log_of_abs_lt_one (show |z| < 1 by rwa [abs_of_pos hz])).mul_left (1/(Real.pi*z))
  have h := h₁.sub h₂
  have he (j : ℕ) :
      (((2*j).choose j : ℝ)/4^j)^2*z^j -
        (1/(Real.pi*z))*(z^(j+1)/((j : ℝ)+1)) =
      ((((2*j).choose j : ℝ)/4^j)^2-1/(Real.pi*((j : ℝ)+1)))*z^j := by
    rw [pow_succ]; field_simp
    simp only [pow_succ]; ring
  simp_rw [he] at h; rw [h.tsum_eq]
  have hrad (θ : ℝ) : 0 < 1-z*Real.cos θ^2 := by
    have hcos : Real.cos θ^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)]
    nlinarith [mul_le_mul_of_nonneg_left hcos hz.le]
  have hne (θ : ℝ) : Real.sqrt (1-z*Real.cos θ^2) ≠ 0 := (Real.sqrt_pos.2 (hrad θ)).ne'
  have hcont : Continuous (fun θ : ℝ => Real.cos θ/Real.sqrt (1-z*Real.cos θ^2)) :=
    Real.continuous_cos.div (by fun_prop) hne
  have hcont' : Continuous (fun θ : ℝ => (1-Real.cos θ)/Real.sqrt (1-z*Real.cos θ^2)) :=
    (continuous_const.sub Real.continuous_cos).div (by fun_prop) hne
  rw [show (fun θ : ℝ => 1/Real.sqrt (1-z*Real.cos θ^2)) =
      fun θ => Real.cos θ/Real.sqrt (1-z*Real.cos θ^2) +
        (1-Real.cos θ)/Real.sqrt (1-z*Real.cos θ^2) from funext (fun θ => by ring),
    intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hcont'.intervalIntegrable _ _),
      xuElliptic_main z hz hz₁]
  have hs := Real.sqrt_pos.2 hz; have hsq := Real.sq_sqrt hz.le
  let A := ∫ θ in (0 : ℝ)..Real.pi/2, (1-Real.cos θ)/Real.sqrt (1-z*Real.cos θ^2)
  change (2/Real.pi)*((Real.log (1+Real.sqrt z)-Real.log (1-z)/2)/Real.sqrt z+A) -
      (1/(Real.pi*z))*(-Real.log (1-z)) =
    (2/Real.pi)*(Real.log (1+Real.sqrt z)/Real.sqrt z +
      (1-z)*Real.log (1-z)/(2*z*(1+Real.sqrt z))+A)
  field_simp [hs.ne',hz.ne',show 1+Real.sqrt z ≠ 0 by positivity]
  linear_combination Real.log (1-z)*hsq
open Filter in
private theorem xuCentral_binomial_corrected_sum :
    (∑' j : ℕ, ((((2*j).choose j : ℝ)/4^j)^2 -
      1/(Real.pi*((j : ℝ)+1)))) = 4*Real.log 2/Real.pi := by
  let d := fun j : ℕ => (((2*j).choose j : ℝ)/4^j)^2-1/(Real.pi*((j : ℝ)+1))
  let z := fun n : ℕ => 1-1/((n : ℝ)+2)
  have hz (n : ℕ) : z n ∈ Set.Ioo 0 1 := by
    dsimp [z]; constructor
    · rw [sub_pos,div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith [show 0 < 1/((n : ℝ)+2) by positivity]
  have ht : Filter.Tendsto z Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [z,Pi.sub_def,Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hs : Summable d := (xuSummable_quadratic_error d 4 (by norm_num) xuCentral_binomial_shifted).1
  have hlim : Filter.Tendsto (fun n => ∑' j, d j*(z n)^j) Filter.atTop (nhds (∑' j, d j)) := by
    apply tendsto_tsum_of_dominated_convergence hs.norm
    · intro j
      simpa using (tendsto_const_nhds (x := d j)).mul (ht.pow j)
    · filter_upwards [] with n j
      rw [norm_mul, norm_pow,Real.norm_eq_abs (z n),abs_of_pos (hz n).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hz n).1.le (hz n).2.le)
  have hS : Filter.Tendsto (fun n => Real.sqrt (z n)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hlog : Filter.Tendsto (fun n => Real.log (1+Real.sqrt (z n))) Filter.atTop (nhds (Real.log 2)) := by
    have h : Filter.Tendsto (fun n => 1+Real.sqrt (z n)) Filter.atTop (nhds 2) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).add hS using 1 <;> norm_num
    exact (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h
  have hA : Filter.Tendsto (fun n => Real.log (1+Real.sqrt (z n))/Real.sqrt (z n))
      Filter.atTop (nhds (Real.log 2)) := by
    simpa [Pi.div_def] using hlog.div hS one_ne_zero
  have hdelta : Filter.Tendsto (fun n => 1-z n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hml : Filter.Tendsto (fun n => (1-z n)*Real.log (1-z n)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using Real.continuous_mul_log.continuousAt.tendsto.comp hdelta
  have hden : Filter.Tendsto (fun n => 2*z n*(1+Real.sqrt (z n))) Filter.atTop (nhds 4) := by
    convert (((tendsto_const_nhds (x := (2 : ℝ))).mul ht).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hS)) using 1 <;> norm_num
  have hB : Filter.Tendsto (fun n => (1-z n)*Real.log (1-z n)/(2*z n*(1+Real.sqrt (z n))))
      Filter.atTop (nhds 0) := by
    simpa [Pi.div_def] using hml.div hden (by norm_num)
  have hC := xuElliptic_correction_lim z hz ht
  have hlim' : Filter.Tendsto (fun n => ∑' j, d j*(z n)^j)
      Filter.atTop (nhds (4*Real.log 2/Real.pi)) := by
    have h := (tendsto_const_nhds (x := 2/Real.pi)).mul ((hA.add hB).add hC)
    have he : 2/Real.pi*(Real.log 2+0+Real.log 2) = 4*Real.log 2/Real.pi := by ring
    rw [he] at h; apply h.congr'
    filter_upwards [] with n; exact (xuCorrected_series_rep (z n) (hz n).1 (hz n).2).symm
  exact tendsto_nhds_unique hlim hlim'
private theorem xuRegular_analytic_profile :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)) ∧
      ∀ θ ∈ Set.Ioo 0 (Real.pi/2), f θ = xuJStar (Real.cos θ) := by
  let U := fun θ : ℝ => -Real.log (Real.sinc (Real.pi/2-θ))
  let Z := fun θ : ℝ => -Real.sin θ*deriv U θ
  let g := fun θ : ℝ => deriv Z θ-2/Real.pi
  have hU : AnalyticOnNhd ℝ U (Set.Icc 0 Real.pi) := xuAngular_profile.1
  have hZ : AnalyticOnNhd ℝ Z (Set.Icc 0 Real.pi) := fun x hx =>
    Real.analyticAt_sin.neg.mul (hU.deriv x hx)
  have hg : AnalyticOnNhd ℝ g (Set.Icc 0 Real.pi) := fun x hx =>
    (hZ.deriv x hx).sub analyticAt_const
  have hU₀ : deriv U 0 = -2/Real.pi := by
    have he : U =ᶠ[nhds 0] fun s => Real.log (Real.pi/2-s)-Real.log (Real.cos s) := by
      filter_upwards [Ioo_mem_nhds (show -(Real.pi/2) < (0 : ℝ) by linarith [Real.pi_pos])
        (show (0 : ℝ) < Real.pi/2 by positivity)] with s hs
      have ht : 0 < Real.pi/2-s := by linarith [hs.2]
      have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo hs; dsimp [U]
      rw [Real.sinc_of_ne_zero ht.ne',Real.sin_pi_div_two_sub,Real.log_div hc.ne' ht.ne']; ring
    have h := (((hasDerivAt_const (0 : ℝ) (Real.pi/2)).sub (hasDerivAt_id 0)).log
      (by simp [Real.pi_ne_zero])).sub ((Real.hasDerivAt_cos 0).log (by simp))
    rw [(h.congr_of_eventuallyEq he).deriv]; simp
    ring
  have hZ₀ : deriv Z 0 = 2/Real.pi := by
    have h := (Real.hasDerivAt_sin 0).neg.mul
      (hU.deriv 0 ⟨le_rfl,Real.pi_pos.le⟩).differentiableAt.hasDerivAt
    change HasDerivAt Z (-Real.cos 0*deriv U 0+(-Real.sin 0)*deriv (deriv U) 0) 0 at h; rw [h.deriv]
    simp [hU₀,neg_div]
  have hg₀ : g 0 = 0 := by dsimp [g]; rw [hZ₀,sub_self]
  refine ⟨fun θ => dslope g 0 θ/Real.sinc θ, ?_,?_⟩
  · intro θ hθ
    have hθ' : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
    have hg' : AnalyticAt ℝ (dslope g 0) θ := (hg θ hθ').dslope 0
    have hs : AnalyticAt ℝ Real.sinc θ := by rw [Real.sinc_eq_dslope]; exact Real.analyticAt_sin.dslope 0
    have hp : 0 < Real.sinc θ := by
      apply Real.sinc_pos; rw [abs_of_nonneg hθ.1]
      linarith [hθ.2,Real.pi_pos]
    exact hg'.div hs hp.ne'
  · intro θ hθ
    have h := xuAngular_regular_derivative θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    change dslope g 0 θ/Real.sinc θ = _
    rw [dslope_of_ne _ hθ.1.ne',slope_def_field,hg₀,sub_zero,sub_zero,Real.sinc_of_ne_zero hθ.1.ne']
    change ((deriv Z θ-2/Real.pi)/θ)/(Real.sin θ/θ) = _
    change deriv Z θ = 2/Real.pi + Real.sin θ*xuJStar (Real.cos θ) at h; rw [h]
    field_simp [hθ.1.ne']; ring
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
private theorem xuLegendre_orthonormal (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n)) :
    ∃ p : ℕ → ℝ → ℝ,
      (∀ n, Continuous (p n)) ∧
      (∀ n x, (p n x)^2 = ((2*(n : ℝ)+1)/2)*((Q 0 n).eval x)^2/(Q 0 n).eval 1^2) ∧
      (∀ n x, p n (-x) = (-1 : ℝ)^n*p n x) ∧
      (∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, p i x*p j x ∂volume) = if i = j then 1 else 0) ∧
      (∀ n x, x*p (n+1) x =
        Real.sqrt (((n : ℝ)+2)^2/((2*(n : ℝ)+3)*(2*(n : ℝ)+5)))*p (n+2) x +
        Real.sqrt (((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3)))*p n x) := by
  let H := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (Q 0 n).eval x^2 ∂volume
  let a := fun n : ℕ => ((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3))
  let p := fun n x => (Q 0 n).eval x/Real.sqrt (H n)
  have hH (n : ℕ) : H n = 2*(Q 0 n).eval 1^2/(2*(n : ℝ)+1) :=
    xuLegendre_norm (hQ n) (hQ (n+1))
  have hH0 (n : ℕ) : 0 < H n := by
    rw [hH]; have := xuOrthogonal_endpoint_pos (hQ n)
    positivity
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hs (n : ℕ) : 0 < Real.sqrt (H n) := Real.sqrt_pos.2 (hH0 n)
  have hr (n : ℕ) : Real.sqrt (H (n+1)) = Real.sqrt (a n)*Real.sqrt (H n) := by
    rw [show H (n+1) = a n*H n from xuLegendre_norm_ratio (hQ n) (hQ (n+1)) (hQ (n+2)),
      Real.sqrt_mul (ha n).le]
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · intro n
    dsimp [p]
    fun_prop
  · intro n x
    dsimp [p]; rw [div_pow,Real.sq_sqrt (hH0 n).le,hH]
    have hP := xuOrthogonal_endpoint_pos (hQ n); field_simp
  · intro n x
    dsimp [p]; rw [xuOrthogonal_parity (hQ n)]
    ring
  · intro i j
    classical
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]; dsimp [p]
      rw [show (fun x : ℝ => (Q 0 i).eval x/Real.sqrt (H i)*((Q 0 i).eval x/Real.sqrt (H i))) =
        fun x => (Q 0 i).eval x^2/H i from funext (fun x => by rw [← mul_div_mul_comm,← pow_two,← pow_two,Real.sq_sqrt (hH0 i).le]),
        integral_div]
      change H i/H i = 1; exact div_self (hH0 i).ne'
    · rw [ite_eq_right hij]
      dsimp [p]
      rw [show (fun x : ℝ => (Q 0 i).eval x/Real.sqrt (H i)*((Q 0 j).eval x/Real.sqrt (H j))) =
        fun x => ((Q 0 i).eval x*(Q 0 j).eval x)/(Real.sqrt (H i)*Real.sqrt (H j))
        from funext (fun x => by ring),integral_div]
      have hzero : (∫ x in Set.Ioo (-1 : ℝ) 1, (Q 0 i).eval x*(Q 0 j).eval x ∂volume) = 0 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have h := xuOrthogonal_lower (hQ j).2.2 (Q 0 i) (by rw [(hQ i).2.1]; exact hlt)
          simpa only [xuWeight_zero,mul_one,one_mul,mul_comm] using h
        · have h := xuOrthogonal_lower (hQ i).2.2 (Q 0 j) (by rw [(hQ j).2.1]; exact hgt)
          simpa only [xuWeight_zero,mul_one] using h
      rw [hzero,zero_div]
  · intro n x
    have h := congrArg (Polynomial.eval x) (xuLegendre_three_term (hQ n) (hQ (n+1)) (hQ (n+2)))
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_add] at h
    change x*(Q 0 (n+1)).eval x = (Q 0 (n+2)).eval x+a n*(Q 0 n).eval x at h
    rw [show ((n : ℝ)+2)^2/((2*(n : ℝ)+3)*(2*(n : ℝ)+5)) = a (n+1) by
      dsimp [a]; push_cast; ring]
    change x*((Q 0 (n+1)).eval x/Real.sqrt (H (n+1))) =
      Real.sqrt (a (n+1))*((Q 0 (n+2)).eval x/Real.sqrt (H (n+2))) +
      Real.sqrt (a n)*((Q 0 n).eval x/Real.sqrt (H n))
    rw [hr (n+1),hr n]; have ha₁ := Real.sqrt_pos.2 (ha n)
    have ha₂ := Real.sqrt_pos.2 (ha (n+1)); field_simp [ha₁.ne',ha₂.ne',(hs n).ne']
    rwa [Real.sq_sqrt (ha n).le]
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
private theorem xuOrthonormal_abs_product (p : ℕ → ℝ → ℝ)
    (hc : ∀ n, Continuous (p n))
    (hnorm : ∀ n, (∫ x in Set.Ioo (-1 : ℝ) 1, (p n x)^2 ∂volume) = 1)
    (i j : ℕ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, |p i x*p j x| ∂volume) ≤ 1 := by
  calc
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, ((p i x)^2+(p j x)^2)/2 ∂volume := by
      apply integral_mono (xuIntegral_continuous _ ((hc i).mul (hc j)).abs)
        (xuIntegral_continuous _ ((((hc i).pow 2).add ((hc j).pow 2)).div_const 2))
      intro x; change |p i x*p j x| ≤ ((p i x)^2+(p j x)^2)/2
      rw [abs_mul]; nlinarith [sq_nonneg (|p i x|-|p j x|),sq_abs (p i x),sq_abs (p j x)]
    _ = 1 := by
      have hi : IntegrableOn (fun x => (p i x)^2) (Set.Ioo (-1 : ℝ) 1) volume :=
        xuIntegral_continuous _ ((hc i).pow 2)
      have hj : IntegrableOn (fun x => (p j x)^2) (Set.Ioo (-1 : ℝ) 1) volume :=
        xuIntegral_continuous _ ((hc j).pow 2)
      rw [integral_div,integral_add hi hj,hnorm,hnorm]; norm_num

private theorem xuOrthonormal_abs_combo (p : ℕ → ℝ → ℝ)
    (hc : ∀ n, Continuous (p n))
    (hnorm : ∀ n, (∫ x in Set.Ioo (-1 : ℝ) 1, (p n x)^2 ∂volume) = 1)
    (i : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (idx : ι → ℕ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, |p i x*(∑ k ∈ s, c k*p (idx k) x)| ∂volume) ≤
      ∑ k ∈ s, |c k| := by
  calc
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ k ∈ s, |c k| * |p i x*p (idx k) x| ∂volume := by
      apply integral_mono (xuIntegral_continuous _ (by fun_prop))
        (xuIntegral_continuous _ (by fun_prop))
      intro x; change |p i x*(∑ k ∈ s, c k*p (idx k) x)| ≤ ∑ k ∈ s, |c k| * |p i x*p (idx k) x|
      rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro k hk
      rw [show p i x*(c k*p (idx k) x) = c k*(p i x*p (idx k) x) by ring,abs_mul]
    _ = ∑ k ∈ s, |c k| *(∫ x in Set.Ioo (-1 : ℝ) 1, |p i x*p (idx k) x| ∂volume) := by
      rw [integral_finsetSum s (fun k _ => xuIntegral_continuous _ (by fun_prop))]
      simp_rw [integral_const_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro k hk
      exact mul_le_of_le_one_right (abs_nonneg _) (xuOrthonormal_abs_product p hc hnorm i (idx k))
private theorem xuChebyshev_residual_bound (p : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (hc : ∀ n, Continuous (p n))
    (hnorm : ∀ n, (∫ x in Set.Ioo (-1 : ℝ) 1, (p n x)^2 ∂volume) = 1)
    (hrec : ∀ n x, x*p (n+1) x = a (n+1)*p (n+2) x+a n*p n x)
    (ha : ∀ n, |a n-1/2| ≤ 1/(12*((n : ℝ)+1)^2))
    (n k : ℕ) (hn : 2 ≤ n) (hk : 2*k < n) :
    let v := fun j x => (p (n+j) x+p (n-j) x)/2
    let r := fun j x => if j = 0 then x*p n x-v 1 x else 2*x*v j x-v (j+1) x-v (j-1) x
    (∫ x in Set.Ioo (-1 : ℝ) 1, |p n x*r k x| ∂volume) ≤ 4/(n : ℝ)^2 := by
  intro v r
  have hcoef (i : ℕ) (hi : n ≤ 2*(i+1)) : |a i-1/2| ≤ 1/(n : ℝ)^2 := by
    refine (ha i).trans ?_
    have hin : (n : ℝ) ≤ 2*((i : ℝ)+1) := by exact_mod_cast hi
    have hn0 : 0 < (n : ℝ) := by positivity
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg ((i : ℝ)+1),mul_nonneg (sub_nonneg.mpr hin)
      (show 0 ≤ 2*((i : ℝ)+1)+(n : ℝ) by positivity)]
  have hb : 0 ≤ 1/(n : ℝ)^2 := by positivity
  by_cases hk0 : k = 0
  · subst k
    have he (x : ℝ) : r 0 x = (a n-1/2)*p (n+1) x+(a (n-1)-1/2)*p (n-1) x := by
      dsimp [r,v]; have h := hrec (n-1) x
      rw [show n-1+1=n by omega,show n-1+2=n+1 by omega] at h
      rw [h]; ring
    simp_rw [he]
    have h := xuOrthonormal_abs_combo p hc hnorm n (Finset.univ : Finset (Fin 2))
      ![a n-1/2,a (n-1)-1/2] ![n+1,n-1]
    simp [Fin.sum_univ_succ] at h; simp_rw [abs_mul,one_div]
    refine h.trans ?_; have h₁ := hcoef n (by omega)
    have h₂ := hcoef (n-1) (by omega)
    calc
      _ ≤ 1/(n : ℝ)^2+1/(n : ℝ)^2 := by simpa only [one_div] using add_le_add h₁ h₂
      _ ≤ _ := by rw [← add_div]; gcongr; norm_num
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk0
    have he (x : ℝ) : r k x = (a (n+k)-1/2)*p (n+k+1) x +
        (a (n+k-1)-1/2)*p (n+k-1) x+
        (a (n-k)-1/2)*p (n-k+1) x+
        (a (n-k-1)-1/2)*p (n-k-1) x := by
      dsimp [r,v]; rw [ite_eq_right hk0]
      have h₁ := hrec (n+k-1) x; have h₂ := hrec (n-k-1) x
      rw [show n+k-1+1=n+k by omega,show n+k-1+2=n+k+1 by omega] at h₁
      rw [show n-k-1+1=n-k by omega,show n-k-1+2=n-k+1 by omega] at h₂
      rw [show n+(k+1)=n+k+1 by omega,show n-(k+1)=n-k-1 by omega,
        show n+(k-1)=n+k-1 by omega,show n-(k-1)=n-k+1 by omega]
      linear_combination h₁+h₂
    simp_rw [he]
    have h := xuOrthonormal_abs_combo p hc hnorm n (Finset.univ : Finset (Fin 4))
      ![a (n+k)-1/2,a (n+k-1)-1/2,a (n-k)-1/2,a (n-k-1)-1/2]
      ![n+k+1,n+k-1,n-k+1,n-k-1]
    simp [Fin.sum_univ_succ] at h; have h₁ := hcoef (n+k) (by omega)
    have h₂ := hcoef (n+k-1) (by omega)
    have h₃ := hcoef (n-k) (by omega)
    have h₄ := hcoef (n-k-1) (by omega)
    have hsum :
        (∫ x in Set.Ioo (-1 : ℝ) 1, |p n x*((a (n+k)-1/2)*p (n+k+1) x+
          (a (n+k-1)-1/2)*p (n+k-1) x+(a (n-k)-1/2)*p (n-k+1) x+
          (a (n-k-1)-1/2)*p (n-k-1) x)| ∂volume) ≤
          |a (n+k)-1/2|+|a (n+k-1)-1/2|+|a (n-k)-1/2|+|a (n-k-1)-1/2| := by
        simpa only [add_assoc,abs_mul,one_div,Nat.add_assoc] using h
    refine hsum.trans ?_
    calc
      _ ≤ 1/(n : ℝ)^2+1/(n : ℝ)^2+1/(n : ℝ)^2+1/(n : ℝ)^2 :=
        add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
      _ = _ := by ring
open Polynomial in
private theorem xuChebyshev_central_bound (p : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (hc : ∀ n, Continuous (p n))
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, p i x*p j x ∂volume) = if i = j then 1 else 0)
    (hrec : ∀ n x, x*p (n+1) x = a (n+1)*p (n+2) x+a n*p n x)
    (ha : ∀ n, |a n-1/2| ≤ 1/(12*((n : ℝ)+1)^2))
    (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : 2*m ≤ n) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, (Chebyshev.T ℝ (m : ℤ)).eval x*(p n x)^2 ∂volume| ≤
      4*(m : ℝ)^2/(n : ℝ)^2 := by
  let v := fun j x => (p (n+j) x+p (n-j) x)/2
  let r := fun j x => if j = 0 then x*p n x-v 1 x else 2*x*v j x-v (j+1) x-v (j-1) x
  let e := fun (j : ℕ) x => (Chebyshev.T ℝ (j : ℤ)).eval x*p n x-v j x
  have hnorm (j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (p j x)^2 ∂volume) = 1 := by
    simpa [pow_two] using horth j j
  have hv (j : ℕ) : Continuous (v j) := by dsimp [v]; fun_prop
  have hr (j : ℕ) : Continuous (r j) := by
    dsimp [r]
    split <;> fun_prop
  have he (x : ℝ) : e m x = ∑ k ∈ Finset.range m, (Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x := by
    apply xuChebyshev_forced x (fun j => e j x) (fun j => r j x)
    · dsimp [e,v]
      simp [Chebyshev.T_zero] <;> ring
    · simp [e,r,Chebyshev.T_one]
    · intro j
      dsimp [e,r]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Chebyshev.T_add_two,
        eval_sub,eval_mul,eval_ofNat,eval_X]
      ring
  have hvzero : (∫ x in Set.Ioo (-1 : ℝ) 1, p n x*v m x ∂volume) = 0 := by
    dsimp [v]
    rw [show (fun x => p n x*((p (n+m) x+p (n-m) x)/2)) =
        (fun x => (p n x*p (n+m) x+p n x*p (n-m) x)/2) from funext (fun x => by ring),
        integral_div,integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
        horth,horth,ite_eq_right (show n ≠ n+m by omega),ite_eq_right (show n ≠ n-m by omega)]
    norm_num
  have hI : (∫ x in Set.Ioo (-1 : ℝ) 1, (Chebyshev.T ℝ (m : ℤ)).eval x*(p n x)^2 ∂volume) =
      ∑ k ∈ Finset.range m, ∫ x in Set.Ioo (-1 : ℝ) 1,
        p n x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x) ∂volume := by
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, (p n x*e m x+p n x*v m x) ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo; intro x hx
        dsimp [e]; ring
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, p n x*e m x ∂volume := by
        have hEc : Continuous (e m) := by dsimp [e]; fun_prop
        rw [integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
          hvzero,add_zero]
      _ = _ := by
        simp_rw [he,Finset.mul_sum]; rw [integral_finsetSum _ (fun k _ => xuIntegral_continuous _ (by fun_prop))]
  rw [hI]
  calc
    _ ≤ ∑ k ∈ Finset.range m, |∫ x in Set.Ioo (-1 : ℝ) 1,
        p n x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x) ∂volume| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, (m : ℝ)*(4/(n : ℝ)^2) := by
      apply Finset.sum_le_sum; intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hres := xuChebyshev_residual_bound p a hc hnorm hrec ha n k hn (by omega)
      change (∫ x in Set.Ioo (-1 : ℝ) 1, |p n x*r k x| ∂volume) ≤ 4/(n : ℝ)^2 at hres
      calc
        _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1,
            |p n x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x)| ∂volume :=
          abs_integral_le_integral_abs
        _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, (m : ℝ)*|p n x*r k x| ∂volume := by
          apply integral_mono_ae (xuIntegral_continuous _ (by fun_prop))
            (xuIntegral_continuous _ (by fun_prop))
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
          have hcast : ((m : ℤ)-1-k) = ((m-1-k : ℕ) : ℤ) := by omega
          have hb := xuChebyshev_U_bound (m-1-k) x hx
          have hpos : ((m-1-k : ℕ) : ℝ)+1 ≤ m := by
            exact_mod_cast (show m-1-k+1 ≤ m by omega)
          change |p n x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x)| ≤ (m : ℝ)*|p n x*r k x|
          rw [show p n x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x) =
            (Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*(p n x*r k x) by ring,abs_mul,hcast]
          exact mul_le_mul_of_nonneg_right (hb.trans hpos) (abs_nonneg _)
        _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hres (by positivity)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
private theorem xuChebyshev_series_bound (a M : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (ha : ∀ j, |a j| ≤ C/((j : ℝ)+1)^2)
    (hM0 : M 0 = 1) (hM : ∀ j, |M j| ≤ 1)
    (n : ℕ) (hn : 2 ≤ n)
    (hsmall : ∀ j, 1 ≤ j → 4*j ≤ n → |M j| ≤ 16*(j : ℝ)^2/(n : ℝ)^2) :
    |(∑' j, a j*M j)-a 0| ≤ 20*C/(n : ℝ) := by
  let J := n/4; let d := fun j => a j*M j
  have hnpos : 0 < (n : ℝ) := by positivity
  have hd (j : ℕ) : |d j| ≤ C/((j : ℝ)+1)^2 := by
    dsimp [d]; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hM j)).trans (ha j)
  obtain ⟨hs,ht⟩ := xuSummable_quadratic_error d C hC hd
  have htail : |(∑' j, d j)-∑ j ∈ Finset.range (J+1), d j| ≤ 4*C/(n : ℝ) := by
    refine (ht (J+1) (by omega)).trans ?_
    have hJ : (n : ℝ) ≤ 4*((J : ℝ)+1) := by
      dsimp [J]
      exact_mod_cast (show n ≤ 4*(n/4+1) by omega)
    push_cast; apply (div_le_div_iff₀ (by positivity) hnpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hJ hC]
  have hhead : |(∑ j ∈ Finset.range (J+1), d j)-a 0| ≤ 16*C/(n : ℝ) := by
    rw [Finset.sum_range_succ',show d 0 = a 0 by simp [d,hM0],add_sub_cancel_right]
    calc
      _ ≤ ∑ j ∈ Finset.range J, |d (j+1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J, 16*C/(n : ℝ)^2 := by
        apply Finset.sum_le_sum; intro j hj
        have hj' : j+1 ≤ J := Finset.mem_range.mp hj
        have hjn : 4*(j+1) ≤ n := by dsimp [J] at hj'; omega
        dsimp [d]; rw [abs_mul]
        calc
          _ ≤ (C/(((j+1 : ℕ) : ℝ)+1)^2)*(16*((j+1 : ℕ) : ℝ)^2/(n : ℝ)^2) :=
            mul_le_mul (ha _) (hsmall (j+1) (by omega) hjn) (abs_nonneg _) (by positivity)
          _ = (16*C/(n : ℝ)^2)*(((j+1 : ℕ) : ℝ)^2/(((j+1 : ℕ) : ℝ)+1)^2) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by gcongr; linarith))
      _ = (J : ℝ)*(16*C/(n : ℝ)^2) := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (n : ℝ)*(16*C/(n : ℝ)^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [J]
        exact_mod_cast Nat.div_le_self n 4
      _ = _ := by field_simp
  change |(∑' j, d j)-a 0| ≤ _
  calc
    _ ≤ |(∑' j, d j)-∑ j ∈ Finset.range (J+1), d j|+
        |(∑ j ∈ Finset.range (J+1), d j)-a 0| := abs_sub_le _ _ _
    _ ≤ 4*C/(n : ℝ)+16*C/(n : ℝ) := add_le_add htail hhead
    _ = _ := by ring
private theorem xuEven_half_integral (f : ℝ → ℝ) (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume) = 2*(∫ x in Set.Ioo (0 : ℝ) 1, f x ∂volume) := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f; simp only [he,neg_zero] at h
  simp_rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1),← h]
  ring

private theorem xuRegular_arcsine_integral (f : ℝ → ℝ)
    (hf : ∀ θ ∈ Set.Ioo 0 (Real.pi/2), f θ = xuJStar (Real.cos θ)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x/Real.sqrt (1-x^2) ∂volume) =
      ∫ θ in (0 : ℝ)..Real.pi/2, f θ := by
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbπ : b < Real.pi := by dsimp [b]; linarith [Real.pi_pos]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := b) (f := Real.cos) (f' := fun s => -Real.sin s)
    (g := fun x => xuJStar x/Real.sqrt (1-x^2)) Real.continuous_cos.continuousOn
    (fun s _ => Real.hasDerivAt_cos s) (fun s hs => by
      rw [min_eq_left hb.le,max_eq_right hb.le] at hs
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.trans hbπ).le))
  rw [Real.cos_zero,show Real.cos b = 0 by simp [b],intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at hsub
  rw [← neg_inj,← hsub,← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr_Ioo_of_le hb.le
  intro s hs; dsimp only [Function.comp_apply]
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq hs.1.le (hs.2.trans hbπ).le,hf s hs]
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans hbπ); field_simp
open Polynomial in
private theorem xuRegular_integral_bound (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      |(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(Q 0 n).eval x^2 ∂volume) / (Q 0 n).eval 1^2 -
        (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x/Real.sqrt (1-x^2) ∂volume)/(Real.pi*(n : ℝ))| ≤
      B/(n : ℝ)^2 := by
  obtain ⟨f,hf,hprofile⟩ := xuRegular_analytic_profile
  obtain ⟨a,C,hC,ha0,ha,hs,hexp⟩ := xuCosine_expansion f hf
  obtain ⟨p,hcont,hsq,hpar,horth,hrec⟩ := xuLegendre_orthonormal Q hQ
  let b := fun n : ℕ => Real.sqrt (((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3)))
  have hb (n : ℕ) : |b n-1/2| ≤ 1/(12*((n : ℝ)+1)^2) := xuLegendre_offdiag_bound n
  have hre (n : ℕ) (x : ℝ) : x*p (n+1) x = b (n+1)*p (n+2) x+b n*p n x := by
    rw [hrec]; congr 1
    dsimp [b]; push_cast
    ring_nf
  have hnorm (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (p n x)^2 ∂volume) = 1 := by
    simpa [pow_two] using horth n n
  let B := 20*C+|a 0|
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro n hn; let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; positivity
  let T := fun (j : ℕ) (x : ℝ) => (Chebyshev.T ℝ (2*(j : ℤ))).eval x
  let M := fun j => ∫ x in Set.Ioo (-1 : ℝ) 1, T j x*(p n x)^2 ∂volume
  have hTc (j : ℕ) : Continuous (T j) := Polynomial.continuous _
  have hTb (j : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) : |T j x| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  have hM0 : M 0 = 1 := by dsimp [M,T]; simpa [Chebyshev.T_zero] using hnorm n
  have hM (j : ℕ) : |M j| ≤ 1 := by
    dsimp [M]
    calc
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, |T j x*(p n x)^2| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, (p n x)^2 ∂volume := by
        apply integral_mono_ae (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        change |T j x*(p n x)^2| ≤ (p n x)^2; rw [abs_mul,abs_of_nonneg (sq_nonneg (p n x))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hTb j x hx)
      _ = 1 := hnorm n
  have hSmall (j : ℕ) (hj : 1 ≤ j) (hjn : 4*j ≤ n) : |M j| ≤ 16*(j : ℝ)^2/N^2 := by
    have h := xuChebyshev_central_bound p b hcont horth hre hb n (2*j) hn (by omega) (by omega)
    push_cast at h
    convert h using 1 <;> dsimp [M,T,N] <;> ring
  have hS := xuChebyshev_series_bound a M C hC.le ha hM0 hM n hn hSmall
  have hEven (j : ℕ) (x : ℝ) : T j (-x)*(p n (-x))^2 = T j x*(p n x)^2 := by
    dsimp [T]; rw [Chebyshev.T_eval_neg,Int.negOnePow_even _ ⟨j,by ring⟩,hpar]
    have hp : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul, Nat.mul_comm n 2,pow_mul]; norm_num
    simp [mul_pow,hp]
  have hHalf (j : ℕ) : M j = 2*(∫ x in Set.Ioo (0 : ℝ) 1, T j x*(p n x)^2 ∂volume) :=
    xuEven_half_integral _ (by fun_prop) (hEven j)
  have hExp (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : HasSum (fun j => a j*T j x) (xuJStar x) := by
    let θ := Real.arccos x
    have hθ : θ ∈ Set.Ioo 0 (Real.pi/2) := ⟨Real.arccos_pos.mpr hx.2,Real.arccos_lt_pi_div_two.mpr hx.1⟩
    have hcos : Real.cos θ = x := Real.cos_arccos (by linarith [hx.1]) hx.2.le
    have he (j : ℕ) : T j x = Real.cos (2*(j : ℝ)*θ) := by
      dsimp [T]; rw [← hcos,Chebyshev.T_real_cos]
      push_cast; ring_nf
    have hsum : Summable (fun j => a j*T j x) :=
      Summable.of_norm_bounded hs (fun j => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hTb j x ⟨by linarith [hx.1],hx.2⟩))
    have h := hexp θ (Set.Ioo_subset_Icc_self hθ); rw [hprofile θ hθ,hcos] at h
    simp_rw [← he] at h; rw [h]
    exact hsum.hasSum
  have hDCT : HasSum (fun j => ∫ x in Set.Ioo (0 : ℝ) 1, a j*(T j x*(p n x)^2) ∂volume)
      (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(p n x)^2 ∂volume) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun j x => |a j| *(p n x)^2)
    · intro j
      exact (show Continuous (fun x => a j*(T j x*(p n x)^2)) by fun_prop).aestronglyMeasurable
    · intro j
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (p n x))]
      calc
        _ ≤ |a j| *(1*(p n x)^2) := by gcongr; exact hTb j x ⟨by linarith [hx.1],hx.2⟩
        _ = _ := by ring
    · filter_upwards [] with x
      exact hs.mul_right _
    · simp_rw [tsum_mul_right]
      exact (xuIntegral_continuous _ (by fun_prop)).mono_set (fun x hx => ⟨by linarith [hx.1],hx.2⟩)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      simpa only [mul_assoc] using (hExp x hx).mul_right ((p n x)^2)
  have hE (j : ℕ) :
      (∫ x in Set.Ioo (0 : ℝ) 1, a j*(T j x*(p n x)^2) ∂volume) = (a j*M j)/2 := by
    rw [integral_const_mul,hHalf]; ring
  simp_rw [hE] at hDCT
  have hSum : (∑' j, a j*M j) = 2*(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(p n x)^2 ∂volume) := by
    have h := hDCT.mul_left 2
    have h' : HasSum (fun j => a j*M j)
        (2*(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(p n x)^2 ∂volume)) := by
      convert h using 1
      ext j; ring
    exact h'.tsum_eq
  have hI : a 0 = (2/Real.pi)*(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x/Real.sqrt (1-x^2) ∂volume) := by
    rw [ha0,← xuRegular_arcsine_integral f hprofile]
  have hR :
      (∑' j, a j*M j) =
        (2*N+1)*((∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(Q 0 n).eval x^2 ∂volume)/(Q 0 n).eval 1^2) := by
    rw [hSum]; simp_rw [hsq]
    rw [show (fun x => xuJStar x*(((2*(n : ℝ)+1)/2)*(Q 0 n).eval x^2/(Q 0 n).eval 1^2)) =
      (fun x => ((2*(n : ℝ)+1)/2)*(xuJStar x*(Q 0 n).eval x^2)/(Q 0 n).eval 1^2)
      from funext (fun x => by ring),integral_div,integral_const_mul]
    dsimp [N]; ring
  have hD : 0 < 2*N+1 := by positivity
  have hD' : N ≤ 2*N+1 := by linarith
  rw [show (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x*(Q 0 n).eval x^2 ∂volume)/(Q 0 n).eval 1^2 =
    (∑' j,a j*M j)/(2*N+1) by rw [hR]; field_simp,
    show (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x/Real.sqrt (1-x^2) ∂volume)/(Real.pi*N) =
      a 0/(2*N) by rw [hI]; ring]
  rw [show (∑' j,a j*M j)/(2*N+1)-a 0/(2*N) =
    ((∑' j,a j*M j)-a 0)/(2*N+1)-a 0/(2*N*(2*N+1)) by
      field_simp [hN.ne',hD.ne']; ring]
  calc
    _ ≤ |((∑' j,a j*M j)-a 0)/(2*N+1)| + |a 0/(2*N*(2*N+1))| := abs_sub _ _
    _ ≤ (20*C/N)/(2*N+1)+|a 0| /(2*N*(2*N+1)) := by
      rw [abs_div,abs_div,abs_of_pos hD,abs_of_pos (show 0 < 2*N*(2*N+1) by positivity)]
      exact add_le_add (div_le_div_of_nonneg_right hS hD.le) le_rfl
    _ ≤ (20*C/N)/N+|a 0| /N^2 := by
      apply add_le_add (div_le_div_of_nonneg_left (by positivity) hN hD')
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      nlinarith
    _ = _ := by dsimp [B,N]; ring
private theorem xuD_second_of_log_second (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n))
    (hfirst : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |deriv (fun q => xuD Q q n) 0 -
        ((Real.log (n : ℝ)/Real.pi^2+xuClin)/(n : ℝ)^2)| ≤
      A*Real.log (n : ℝ)/(n : ℝ)^3)
    (hsecond : ∀ q₀ : ℝ, 0 < q₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
        |deriv (deriv (fun v => Real.log (xuEndpointRatio Q v n))) q| ≤
          C*(Real.log (n : ℝ))^2/(n : ℝ)^3) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ B : ℝ, 0 < B ∧
      ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
      |deriv (deriv (fun v => xuD Q v n)) q| ≤ B*(Real.log (n : ℝ))^2/(n : ℝ)^3 := by
  obtain ⟨A,hA,hf⟩ := hfirst; intro q₀ hq₀
  obtain ⟨C,hC,hsec⟩ := hsecond q₀ hq₀; let K := A+1/Real.pi^2+|xuClin|/Real.log 2
  let M := K+C*q₀; have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨4*(M^2+C),by positivity,?_⟩
  intro q n hq hn; let N : ℝ := n
  let L := Real.log N; let r := fun v => xuEndpointRatio Q v n
  let d := fun v => xuD Q v n; let g := fun v => Real.log (r v)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by dsimp [N]; exact_mod_cast hn)
  have hLp : 0 < L := hl2.trans_le hL
  have hLN : L ≤ N := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hN]
  have hrp (v : ℝ) : 0 < r v :=
    div_pos (xuOrthogonal_endpoint_pos (hQ v (n+1))) (xuOrthogonal_endpoint_pos (hQ v n))
  have hrb (v : ℝ) : r v ≤ 2 :=
    xuEndpointRatio_le_two v n (Q v n) (Q v (n+1)) (hQ v n) (hQ v (n+1))
  have hrc : ContDiff ℝ 2 r := (xuEndpoint_smooth Q hQ (n+1)).div (xuEndpoint_smooth Q hQ n)
    (fun v => (xuOrthogonal_endpoint_pos (hQ v n)).ne')
  have hgc : ContDiff ℝ 2 g := hrc.log (fun v => (hrp v).ne')
  have hgd (v : ℝ) : HasDerivAt g (deriv r v/r v) v :=
    ((hrc.differentiable (by norm_num) v).hasDerivAt).log (hrp v).ne'
  have hrd (v : ℝ) : HasDerivAt r (r v*deriv g v) v := by
    rw [(hgd v).deriv,mul_div_cancel₀ _ (hrp v).ne']; exact (hrc.differentiable (by norm_num) v).hasDerivAt
  have hd' (v : ℝ) : deriv d v = -2*r v*deriv g v := by
    have h := (hasDerivAt_const v (1 : ℝ)).sub ((hrd v).const_mul 2); change HasDerivAt d _ v at h
    rw [h.deriv]; ring
  have hd₀ : |deriv d 0| ≤ K*L/N^2 := by
    have hm := hf n hn; change |deriv d 0-(L/Real.pi^2+xuClin)/N^2| ≤ A*L/N^3 at hm
    have hOne : 1 ≤ L/Real.log 2 := (le_div_iff₀ hl2).mpr (by simpa using hL)
    calc
      _ ≤ |deriv d 0-(L/Real.pi^2+xuClin)/N^2|+|(L/Real.pi^2+xuClin)/N^2| := by
        convert abs_add_le (deriv d 0-(L/Real.pi^2+xuClin)/N^2) ((L/Real.pi^2+xuClin)/N^2) using 2 <;> ring
      _ ≤ A*L/N^3+(L/Real.pi^2+|xuClin|)/N^2 := by
        rw [abs_div,abs_of_pos (by positivity : 0 < N^2)]
        apply add_le_add hm (div_le_div_of_nonneg_right _ (by positivity))
        have h := abs_add_le (L/Real.pi^2) xuClin; rw [abs_of_pos (show 0 < L/Real.pi^2 by positivity)] at h
        exact h
      _ ≤ A*L/N^2+(L/Real.pi^2+|xuClin| *(L/Real.log 2))/N^2 := by
        apply add_le_add
        · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hN1)]
        · gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) hOne
      _ = _ := by dsimp [K]; ring
  have hr₀ : 1 ≤ 2*r 0 := by
    have h := xuD_zero Q (hQ 0) n; change 1-2*r 0 = -1/(2*N+1) at h
    have hneg : -1/(2*N+1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  have hg₀ : |deriv g 0| ≤ K*L/N^2 := by
    rw [hd' 0,abs_mul,abs_mul,abs_of_nonneg (hrp 0).le,abs_neg,abs_of_pos (by norm_num : (0 : ℝ)<2)] at hd₀
    exact (le_mul_of_one_le_left (abs_nonneg _) hr₀).trans hd₀
  have hgdif : |deriv g q-deriv g 0| ≤ (C*L^2/N^3) * |q| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (fun v _ => hgc.differentiable_deriv_two v)
      (fun v hv => by
        rw [Real.norm_eq_abs]; apply hsec v n _ hn
        rcases Set.mem_uIcc.mp hv with h' | h'
        · rw [abs_of_nonneg h'.1]
          exact h'.2.trans ((le_abs_self q).trans hq)
        · rw [abs_of_nonpos h'.2]
          exact (neg_le_neg h'.1).trans ((neg_le_abs q).trans hq))
      (convex_uIcc (0 : ℝ) q) Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs] using h
  have hgq : |deriv g q| ≤ M*L/N^2 := by
    calc
      _ ≤ |deriv g q-deriv g 0|+|deriv g 0| := by
        convert abs_add_le (deriv g q-deriv g 0) (deriv g 0) using 2 <;> ring
      _ ≤ (C*L^2/N^3) * |q|+K*L/N^2 := add_le_add hgdif hg₀
      _ ≤ (C*L^2/N^3)*q₀+K*L/N^2 := by gcongr
      _ ≤ (C*L/N^2)*q₀+K*L/N^2 := by
        apply add_le_add _ le_rfl; apply mul_le_mul_of_nonneg_right _ hq₀.le
        rw [show C*L^2/N^3 = (C*L/N^2)*(L/N) by ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hN).mpr hLN)
      _ = _ := by dsimp [M]; ring
  have hd'' : deriv (deriv d) q = -2*r q*((deriv g q)^2+deriv (deriv g) q) := by
    rw [show deriv d = fun v => -2*r v*deriv g v from funext hd']
    have h := (((hrd q).const_mul (-2)).mul (hgc.differentiable_deriv_two q).hasDerivAt)
    change HasDerivAt (fun v => -2*r v*deriv g v) _ q at h; rw [h.deriv]
    ring
  change |deriv (deriv d) q| ≤ _
  rw [hd'',abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ)<2),abs_of_pos (hrp q)]
  calc
    _ ≤ (2*r q)*(|(deriv g q)^2|+|deriv (deriv g) q|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg (by norm_num) (hrp q).le)
    _ ≤ 4*((M*L/N^2)^2+C*L^2/N^3) := by
      rw [abs_pow]
      apply mul_le_mul (by linarith [hrb q]) (add_le_add _ (hsec q n hq hn))
        (by positivity) (by norm_num)
      gcongr
    _ ≤ 4*(M^2+C)*L^2/N^3 := by
      rw [show (M*L/N^2)^2 = M^2*L^2/N^4 by ring,
        show 4*(M^2+C)*L^2/N^3 = 4*(M^2*L^2/N^3+C*L^2/N^3) by ring]
      gcongr
      nlinarith [mul_nonneg (pow_nonneg hN.le 3) (sub_nonneg.mpr hN1)]
open Polynomial in
private theorem xuLogRatio_variation (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (n : ℕ) :
    ∃ R : ℝ → Polynomial ℝ,
      (∀ q, IsMonicOfDegree (R q) n ∧
        ∀ S : Polynomial ℝ, S.natDegree < n →
          ∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x*S.eval x*(1-x)*xuWeight q x ∂volume = 0) ∧
      ∀ q : ℝ, deriv (fun t => Real.log (xuEndpointRatio Q t n)) q =
          ((∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x^2*(1-x)*Real.log (xuWeight 1 x)*xuWeight q x ∂volume)/
            (∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x^2*(1-x)*xuWeight q x ∂volume) -
           (∫ x in Set.Ioo (-1 : ℝ) 1, (Q q n).eval x^2*Real.log (xuWeight 1 x)*xuWeight q x ∂volume)/
            (∫ x in Set.Ioo (-1 : ℝ) 1, (Q q n).eval x^2*xuWeight q x ∂volume)) := by
  obtain ⟨R,hR,hV⟩ := xuD_norm_variation Q hQ n; refine ⟨R,hR,?_⟩
  intro q; let r := fun t => xuEndpointRatio Q t n
  have hrp : 0 < r q :=
    div_pos (xuOrthogonal_endpoint_pos (hQ q (n+1))) (xuOrthogonal_endpoint_pos (hQ q n))
  have hrc : ContDiff ℝ 2 r := (xuEndpoint_smooth Q hQ (n+1)).div (xuEndpoint_smooth Q hQ n)
    (fun q => (xuOrthogonal_endpoint_pos (hQ q n)).ne')
  have hrd := (hrc.differentiable (by norm_num) q).hasDerivAt
  have hd := (hasDerivAt_const q (1 : ℝ)).sub (hrd.const_mul 2); change HasDerivAt (fun t => xuD Q t n) _ q at hd
  have hlog := hrd.log hrp.ne'; rw [hlog.deriv]
  have h := hV q; rw [hd.deriv] at h
  change _ = _ at h; apply (div_eq_iff hrp.ne').mpr
  linarith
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
open Polynomial in
private theorem xuAffine_eval_derivative (a b : ℝ)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hO : ∀ q (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x*R.eval x*(a+b*x)*xuWeight q x ∂volume = 0) :
    ∃ D : ℝ → Polynomial ℝ,
      (∀ q, D q = 0 ∨ (D q).natDegree < n) ∧
      Continuous (fun y : ℝ × ℝ => (P y.1).eval y.2) ∧
      Continuous (fun y : ℝ × ℝ => (D y.1).eval y.2) ∧
      (∀ q x : ℝ, HasDerivAt (fun t => (P t).eval x) ((D q).eval x) q) := by
  let c (i : ℕ) (q : ℝ) := (P q).coeff i
  let D (q : ℝ) := ∑ i ∈ Finset.range n, C (deriv (c i) q)*X^i
  have hc (i : ℕ) : ContDiff ℝ 2 (c i) := xuAffine_coeff_smooth a b hp n P hP hO i
  have he (q x : ℝ) : (P q).eval x = (∑ i ∈ Finset.range n, c i q*x^i)+x^n := by
    rw [(P q).eval_eq_sum_range,(hP q).natDegree_eq,Finset.sum_range_succ,
      ← (hP q).natDegree_eq,coeff_natDegree,(hP q).monic,(hP q).natDegree_eq,one_mul]
  have hD (q x : ℝ) : (D q).eval x = ∑ i ∈ Finset.range n, deriv (c i) q*x^i := by
    simp [D,eval_finsetSum]
  refine ⟨D,?_,?_,?_,?_⟩
  · intro q
    by_cases hn : n = 0
    · left; simp [D,hn]
    · right
      apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn); apply natDegree_sum_le_of_forall_le
      intro i hi; exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  · simp_rw [he]
    exact (continuous_finsetSum _ (fun i _ => ((hc i).continuous.comp continuous_fst).mul
      (continuous_snd.pow i))).add (continuous_snd.pow n)
  · simp_rw [hD]
    exact continuous_finsetSum _ (fun i _ => (((hc i).continuous_deriv (by norm_num)).comp
      continuous_fst).mul (continuous_snd.pow i))
  · intro q x
    simp_rw [he,hD]
    exact (HasDerivAt.fun_sum (u := Finset.range n) (fun i _ =>
      (((hc i).differentiable (by norm_num) q).hasDerivAt).mul_const (x^i))).add_const _
open Polynomial in
private theorem xuAffine_cross_derivative (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (P R D E : ℝ → Polynomial ℝ)
    (hPc : Continuous (fun y : ℝ × ℝ => (P y.1).eval y.2))
    (hRc : Continuous (fun y : ℝ × ℝ => (R y.1).eval y.2))
    (hDc : Continuous (fun y : ℝ × ℝ => (D y.1).eval y.2))
    (hEc : Continuous (fun y : ℝ × ℝ => (E y.1).eval y.2))
    (hPd : ∀ q x : ℝ, HasDerivAt (fun t => (P t).eval x) ((D q).eval x) q)
    (hRd : ∀ q x : ℝ, HasDerivAt (fun t => (R t).eval x) ((E q).eval x) q) (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1,
      f x*(P t).eval x*(R t).eval x*(a+b*x)*xuWeight t x ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1,
        f x*((D q).eval x*(R q).eval x+(P q).eval x*(E q).eval x+
          (P q).eval x*(R q).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x ∂volume) q := by
  let F := fun t x => f x*(P t).eval x*(R t).eval x*(a+b*x)*xuWeight t x
  let G := fun t x => f x*((D t).eval x*(R t).eval x+(P t).eval x*(E t).eval x+
          (P t).eval x*(R t).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight t x
  have hA : Continuous (fun y : ℝ × ℝ => a+b*y.2) := by fun_prop
  have hV : Continuous (fun y : ℝ × ℝ => Real.log (xuWeight 1 y.2)) :=
    ((xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')).comp continuous_snd
  apply xuIntegral_hasDerivAt F G
  · exact (((hf.comp continuous_snd).mul hPc).mul hRc).mul hA |>.mul xuWeight_joint_continuous
  · exact ((hf.comp continuous_snd).mul (((hDc.mul hRc).add (hPc.mul hEc)).add
      ((hPc.mul hRc).mul hV))).mul hA |>.mul xuWeight_joint_continuous
  · intro t x
    have h := ((((hPd t x).const_mul (f x)).mul (hRd t x)).mul_const (a+b*x)).mul
      (xuWeight_hasDerivAt t x)
    convert h using 1
    dsimp [F,G]; ring
open Polynomial in
private theorem xuWeighted_projection_pair (w f : ℝ → ℝ) (hw : Continuous w) (hf : Continuous f)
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
        exact integral_add (xuIntegral_continuous _ ((hg.mul R.continuous).mul hw))
          (xuIntegral_continuous _ ((hg.mul S.continuous).mul hw))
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
private theorem xuWeighted_parseval (w f : ℝ → ℝ) (hw : Continuous w) (hf : Continuous f)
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
      rw [integral_finsetSum _ (fun k _ => xuIntegral_continuous _ (by fun_prop)),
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
      integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
      integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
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
      integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
      integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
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
      apply integral_mono_ae (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))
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
private theorem xuAffine_diagonal_flow (a b : ℝ)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(a+b*x)*xuWeight q x ∂volume = 0)
    (q : ℝ) (n : ℕ) :
    let w := fun t x => (a+b*x)*xuWeight t x; let V := fun x => Real.log (xuWeight 1 x)
    let h := fun t j => ∫ x in Set.Ioo (-1 : ℝ) 1, (P t j).eval x^2*w t x ∂volume
    let H := fun t i j => (∫ x in Set.Ioo (-1 : ℝ) 1,
      V x*(P t i).eval x*(P t j).eval x*w t x ∂volume)/Real.sqrt (h t i*h t j)
    HasDerivAt (fun t => H t n n)
      ((∑' k : ℕ, H q n (n+k+1)^2)-(∑ k ∈ Finset.range n, H q n (n-k-1)^2)) q := by
  intro w V h H
  have hw (t : ℝ) : Continuous (w t) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul (xuWeight_continuous t)
  have hwp (t : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) : 0 < w t x :=
    mul_pos (hp x hx) (xuWeight_pos t x)
  have hVc : Continuous V := (xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')
  have hh (t : ℝ) (j : ℕ) : 0 < h t j := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (P t j) (hP t j).monic.ne_zero
    exact xuIntegral_pos _ (((P t j).continuous.pow 2).mul (hw t))
      (fun y hy => mul_nonneg (sq_nonneg _) (hwp t y hy).le)
      ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (hwp t x hx)⟩
  have hort (t : ℝ) (i j : ℕ) (hij : i ≠ j) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P t i).eval x*(P t j).eval x*w t x ∂volume) = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · have h := hO t j (P t i) (by rw [(hP t i).natDegree_eq]; exact hij)
      simpa only [w,← mul_assoc,mul_comm ((P t i).eval _)] using h
    · simpa only [w,← mul_assoc] using hO t i (P t j) (by rw [(hP t j).natDegree_eq]; exact hij)
  choose D hD hPc hDc hPd using fun j : ℕ =>
    xuAffine_eval_derivative a b hp j (fun t => P t j) (fun t => hP t j) (fun t => hO t j)
  let c := fun t i j => ∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P t i).eval x*(P t j).eval x*w t x ∂volume
  have hder (j : ℕ) (hj : j < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (D n q).eval x*(P q j).eval x*w q x ∂volume) = -c q n j := by
    have hd := xuAffine_cross_derivative a b (fun _ : ℝ => 1) continuous_const
      (fun t => P t n) (fun t => P t j) (D n) (D j) (hPc n) (hPc j) (hDc n) (hDc j)
      (hPd n) (hPd j) q
    have hzero : (fun t : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 : ℝ)*(P t n).eval x*(P t j).eval x*(a+b*x)*xuWeight t x ∂volume) = fun _ => 0 := by
      ext t; simpa only [one_mul,w,← mul_assoc] using hort t n j (ne_of_gt hj)
    rw [hzero] at hd; have hz := hd.unique (hasDerivAt_const q (0 : ℝ))
    have hz₂ : (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*(D j q).eval x*w q x ∂volume) = 0 := by
      rcases hD j q with hzero | hdeg
      · simp [hzero]
      · simpa only [w,← mul_assoc] using hO q n (D j q) (hdeg.trans hj)
    have he : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (1 : ℝ)*((D n q).eval x*(P q j).eval x+(P q n).eval x*(D j q).eval x+
        (P q n).eval x*(P q j).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x ∂volume) =
      (∫ x in Set.Ioo (-1 : ℝ) 1, (D n q).eval x*(P q j).eval x*w q x ∂volume)+
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*(D j q).eval x*w q x ∂volume)+c q n j := by
      rw [show (fun x : ℝ => (1 : ℝ)*((D n q).eval x*(P q j).eval x+(P q n).eval x*(D j q).eval x+
          (P q n).eval x*(P q j).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x) =
          fun x => (D n q).eval x*(P q j).eval x*w q x+
            (P q n).eval x*(D j q).eval x*w q x+V x*(P q n).eval x*(P q j).eval x*w q x
          from funext (fun x => by dsimp [V,w]; ring)]
      rw [integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
        integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))]
    rw [he,hz₂,add_zero] at hz; linarith
  have hproj : (∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P q n).eval x*(D n q).eval x*w q x ∂volume) =
      -(∑ j ∈ Finset.range n, (c q n j)^2/h q j) := by
    rw [xuWeighted_projection_pair (w q) (fun x => V x*(P q n).eval x) (hw q)
      (hVc.mul (P q n).continuous) (P q) (hP q) (hort q) (hh q) n (D n q) (hD n q)]
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl
    intro j hj
    rw [show (fun x : ℝ => (P q j).eval x*(D n q).eval x*w q x) =
      (fun x => (D n q).eval x*(P q j).eval x*w q x) from funext (fun x => by ring),
      hder j (Finset.mem_range.mp hj)]
    change c q n j/h q j*(-c q n j) = -(c q n j^2/h q j); ring
  let I := ∫ x in Set.Ioo (-1 : ℝ) 1, (V x*(P q n).eval x)^2*w q x ∂volume
  have hcd : HasDerivAt (fun t => c t n n) (I-2*(∑ j ∈ Finset.range n, (c q n j)^2/h q j)) q := by
    have hd := xuAffine_cross_derivative a b V hVc (fun t => P t n) (fun t => P t n) (D n) (D n)
      (hPc n) (hPc n) (hDc n) (hDc n) (hPd n) (hPd n) q
    have he : (∫ x in Set.Ioo (-1 : ℝ) 1,
      V x*((D n q).eval x*(P q n).eval x+(P q n).eval x*(D n q).eval x+
        (P q n).eval x*(P q n).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x ∂volume) =
      I-2*(∑ j ∈ Finset.range n, (c q n j)^2/h q j) := by
      rw [show (fun x : ℝ => V x*((D n q).eval x*(P q n).eval x+(P q n).eval x*(D n q).eval x+
          (P q n).eval x*(P q n).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x) =
          fun x => (V x*(P q n).eval x)^2*w q x+2*(V x*(P q n).eval x*(D n q).eval x*w q x)
          from funext (fun x => by dsimp [V,w]; ring),
        integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
        integral_const_mul,hproj]
      dsimp [I]; ring
    rw [he] at hd
    convert hd using 1
    ext t; dsimp [c,w]
    simp only [mul_assoc]
  have hhd : HasDerivAt (fun t => h t n) (c q n n) q := by
    convert xuAffine_norm_hasDerivAt a b hp n (fun t => P t n) (fun t => hP t n) (fun t => hO t n) q using 1
    · ext t
      dsimp [h,w]; simp only [mul_assoc]
    · dsimp [c,V,w]
      apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  have heH (t : ℝ) : H t n n = c t n n/h t n := by
    dsimp only [H,c]; rw [← pow_two,Real.sqrt_sq (hh t n).le]
  have hH := hcd.div hhd (hh q n).ne'
  have hpar := xuWeighted_parseval (w q) (fun x => V x*(P q n).eval x) (hw q) (hVc.mul (P q n).continuous)
    (fun x hx => (hwp q x hx).le) (P q) (hP q) (hort q) (hh q)
  change HasSum (fun j => (c q n j)^2/h q j) I at hpar
  have hsq (j : ℕ) : H q n j^2 = (c q n j)^2/(h q n*h q j) := by
    dsimp only [H,c]; rw [div_pow,Real.sq_sqrt (mul_nonneg (hh q n).le (hh q j).le)]
  have hsum : HasSum (fun j => H q n j^2) (I/h q n) := by
    convert hpar.mul_left (1/h q n) using 1
    · ext j
      rw [hsq]; ring
    · ring
  have he :
      I/h q n = (∑ k ∈ Finset.range n, H q n k^2)+H q n n^2+
        (∑' k : ℕ, H q n (n+k+1)^2) := by
    rw [← hsum.tsum_eq,← hsum.summable.sum_add_tsum_nat_add (n+1),Finset.sum_range_succ _ n]
    simp only [Nat.add_comm (n+1),Nat.add_assoc]; congr 1
    apply tsum_congr; intro k
    rw [show k+(n+1)=n+(k+1) by omega]
  have href : (∑ k ∈ Finset.range n, H q n (n-k-1)^2) =
      ∑ k ∈ Finset.range n, H q n k^2 := by
    rw [← Finset.sum_range_reflect (fun k => H q n k^2) n]; apply Finset.sum_congr rfl
    intro k hk; rw [show n-k-1=n-1-k by omega]
  simp_rw [heH]
  convert hH using 1
  rw [href]
  have hS : (∑ j ∈ Finset.range n, (c q n j)^2/h q j) =
      h q n*(∑ j ∈ Finset.range n, H q n j^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro j hj; rw [hsq]
    field_simp [(hh q n).ne',(hh q j).ne']
  rw [hS]
  rw [show ((I-2*(h q n*(∑ j ∈ Finset.range n, H q n j^2)))*h q n-
      c q n n*c q n n)/(h q n)^2 =
      I/h q n-2*(∑ j ∈ Finset.range n, H q n j^2)-(c q n n/h q n)^2 by
        field_simp [(hh q n).ne'] <;> ring,
      ← heH q,he]
  ring
open Polynomial in
private theorem xuAffine_diagonal_bound_of_matrix (a b : ℝ)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(a+b*x)*xuWeight q x ∂volume = 0)
    (H : ℝ → ℕ → ℕ → ℝ)
    (hH : ∀ t i j, H t i j =
      (∫ x in Set.Ioo (-1 : ℝ) 1, Real.log (xuWeight 1 x)*(P t i).eval x*(P t j).eval x*((a+b*x)*xuWeight t x) ∂volume)/
        Real.sqrt ((∫ x in Set.Ioo (-1 : ℝ) 1, (P t i).eval x^2*((a+b*x)*xuWeight t x) ∂volume)*
          (∫ x in Set.Ioo (-1 : ℝ) 1, (P t j).eval x^2*((a+b*x)*xuWeight t x) ∂volume)))
    (q₀ : ℝ) (C : ℝ) (hC : 0 < C)
    (hDecay : ∀ q i j, |q| ≤ q₀ →
      |H q i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2)
    (hDiff : ∀ q i j, |q| ≤ q₀ → i ≤ j →
      |H q (i+1) (j+1)-H q i j| ≤ C*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+1)^2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ q n, |q| ≤ q₀ → 2 ≤ n →
      DifferentiableAt ℝ (fun t => H t n n) q ∧
        |deriv (fun t => H t n n) q| ≤ B*(Real.log (n : ℝ))^2/(n : ℝ)^3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨62*C^2*(1+1/Real.log 2)^2,by positivity,?_⟩
  intro q n hq hn
  have hsym (i j : ℕ) : H q i j = H q j i := by
    rw [hH,hH]; congr 1
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    · congr 1; ring
  have hflow : HasDerivAt (fun t => H t n n)
      ((∑' k : ℕ, H q n (n+k+1)^2)-(∑ k ∈ Finset.range n, H q n (n-k-1)^2)) q := by
    simpa only [hH] using xuAffine_diagonal_flow a b hp P hP hO q n
  refine ⟨hflow.differentiableAt,?_⟩; rw [hflow.deriv]
  have h := xuDiagonal_signed_squares (H q) C hC.le hsym (fun i j => hDecay q i j hq)
    (fun i j hij => hDiff q i j hq hij) n hn
  refine h.trans ?_
  have hL : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hLp : 0 < Real.log (n : ℝ) := hl2.trans_le hL
  have hOne : 1 ≤ Real.log (n : ℝ)/Real.log 2 := (le_div_iff₀ hl2).mpr (by simpa using hL)
  have hLe : 1+Real.log (n : ℝ) ≤ (1+1/Real.log 2)*Real.log (n : ℝ) := by
    rw [show (1+1/Real.log 2)*Real.log (n : ℝ) = Real.log (n : ℝ)+Real.log (n : ℝ)/Real.log 2 by ring]
    linarith
  calc
    _ ≤ 62*C^2*((1+1/Real.log 2)*Real.log (n : ℝ))^2/(n : ℝ)^3 := by gcongr
    _ = _ := by ring
open Polynomial in
private theorem xuLogRatio_second_of_matrix (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n))
    (hMatrix : ∀ b : ℝ, (b = 0 ∨ b = -1) →
      ∀ P : ℝ → ℕ → Polynomial ℝ,
      (∀ q n, IsMonicOfDegree (P q n) n) →
      (∀ q n (R : Polynomial ℝ), R.natDegree < n →
        ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(1+b*x)*xuWeight q x ∂volume = 0) →
      let w := fun t x => (1+b*x)*xuWeight t x
      let H := fun t i j => (∫ x in Set.Ioo (-1 : ℝ) 1,
          Real.log (xuWeight 1 x)*(P t i).eval x*(P t j).eval x*w t x ∂volume)/
        Real.sqrt ((∫ x in Set.Ioo (-1 : ℝ) 1, (P t i).eval x^2*w t x ∂volume)*
          (∫ x in Set.Ioo (-1 : ℝ) 1, (P t j).eval x^2*w t x ∂volume))
      ∀ q₀ : ℝ, 0 < q₀ → ∃ C : ℝ, 0 < C ∧
        (∀ q i j, |q| ≤ q₀ → |H q i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2) ∧
        (∀ q i j, |q| ≤ q₀ → i ≤ j →
          |H q (i+1) (j+1)-H q i j| ≤ C*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+1)^2))) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
        |deriv (deriv (fun v => Real.log (xuEndpointRatio Q v n))) q| ≤
          C*(Real.log (n : ℝ))^2/(n : ℝ)^3 := by
  choose R hR hV using fun n => xuLogRatio_variation Q hQ n
  let P₁ := fun t n => R n t
  have hP₀ (q : ℝ) (n : ℕ) : IsMonicOfDegree (Q q n) n := ⟨(hQ q n).2.1,(hQ q n).1⟩
  have hP₁ (q : ℝ) (n : ℕ) : IsMonicOfDegree (P₁ q n) n := (hR n q).1
  have hO₀ (q : ℝ) (n : ℕ) (S : Polynomial ℝ) (hS : S.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (Q q n).eval x*S.eval x*(1+(0 : ℝ)*x)*xuWeight q x ∂volume) = 0 := by
    simpa using xuOrthogonal_lower (hQ q n).2.2 S hS
  have hO₁ (q : ℝ) (n : ℕ) (S : Polynomial ℝ) (hS : S.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P₁ q n).eval x*S.eval x*(1+(-1 : ℝ)*x)*xuWeight q x ∂volume) = 0 := by
    simpa only [neg_one_mul,← sub_eq_add_neg] using (hR n q).2 S hS
  let H := fun (b : ℝ) (P : ℝ → ℕ → Polynomial ℝ) =>
    fun (t : ℝ) (i j : ℕ) =>
      (∫ x in Set.Ioo (-1 : ℝ) 1, Real.log (xuWeight 1 x)*(P t i).eval x*(P t j).eval x*((1+b*x)*xuWeight t x) ∂volume)/
        Real.sqrt ((∫ x in Set.Ioo (-1 : ℝ) 1, (P t i).eval x^2*((1+b*x)*xuWeight t x) ∂volume)*
          (∫ x in Set.Ioo (-1 : ℝ) 1, (P t j).eval x^2*((1+b*x)*xuWeight t x) ∂volume))
  intro q₀ hq₀; obtain ⟨C₀,hC₀,hdec₀,hdif₀⟩ := hMatrix 0 (Or.inl rfl) Q hP₀ hO₀ q₀ hq₀
  obtain ⟨C₁,hC₁,hdec₁,hdif₁⟩ := hMatrix (-1) (Or.inr rfl) P₁ hP₁ hO₁ q₀ hq₀
  obtain ⟨B₀,hB₀,hdiag₀⟩ := xuAffine_diagonal_bound_of_matrix 1 0
    (fun x hx => by norm_num) Q hP₀ hO₀ (H 0 Q) (by intro; intros; rfl) q₀ C₀ hC₀ hdec₀ hdif₀
  obtain ⟨B₁,hB₁,hdiag₁⟩ := xuAffine_diagonal_bound_of_matrix 1 (-1)
    (fun x hx => by linarith [hx.2]) P₁ hP₁ hO₁ (H (-1) P₁) (by intro; intros; rfl) q₀ C₁ hC₁ hdec₁ hdif₁
  refine ⟨B₀+B₁,by positivity,?_⟩
  intro q n hq hn
  have hp0 (t : ℝ) : 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (Q t n).eval x^2*xuWeight t x ∂volume := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (Q t n) (hQ t n).1.ne_zero
    exact xuIntegral_pos _ (((Q t n).continuous.pow 2).mul (xuWeight_continuous t))
      (fun y _ => mul_nonneg (sq_nonneg _) (xuWeight_pos t y).le)
      ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (xuWeight_pos t x)⟩
  have hp1 (t : ℝ) : 0 < ∫ x in Set.Ioo (-1 : ℝ) 1, (R n t).eval x^2*(1-x)*xuWeight t x ∂volume := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (R n t) (hR n t).1.monic.ne_zero
    exact xuIntegral_pos _ ((((R n t).continuous.pow 2).mul (continuous_const.sub continuous_id)).mul (xuWeight_continuous t))
      (fun y hy => mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hy.2])) (xuWeight_pos t y).le)
      ⟨x,hx,mul_pos (mul_pos (sq_pos_of_ne_zero hxs) (by linarith [hx.2])) (xuWeight_pos t x)⟩
  have he (t : ℝ) : deriv (fun v => Real.log (xuEndpointRatio Q v n)) t =
      H (-1) P₁ t n n-H 0 Q t n n := by
    rw [hV n t]; dsimp [H,P₁]
    simp only [neg_one_mul,← sub_eq_add_neg,zero_mul,add_zero,one_mul,← mul_assoc,← pow_two]
    rw [Real.sqrt_sq (hp0 t).le,Real.sqrt_sq (hp1 t).le]
    congr 2 <;> apply integral_congr_ae <;> exact Filter.Eventually.of_forall (fun x => by ring)
  rw [funext he]; obtain ⟨hd₀,hb₀⟩ := hdiag₀ q n hq hn
  obtain ⟨hd₁,hb₁⟩ := hdiag₁ q n hq hn
  have h := hd₁.hasDerivAt.sub hd₀.hasDerivAt; change HasDerivAt (fun t => H (-1) P₁ t n n-H 0 Q t n n) _ q at h
  rw [h.deriv]
  calc
    _ ≤ |deriv (fun t => H (-1) P₁ t n n) q|+|deriv (fun t => H 0 Q t n n) q| := abs_sub _ _
    _ ≤ B₁*(Real.log (n : ℝ))^2/(n : ℝ)^3+B₀*(Real.log (n : ℝ))^2/(n : ℝ)^3 :=
      add_le_add hb₁ hb₀
    _ = _ := by ring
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
private theorem xuWeighted_cross_parseval (w f g : ℝ → ℝ) (hw : Continuous w)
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
    rw [integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))]
  have hI : I (fun x => f x+g x)-I f-I g =
      2*(∫ x in Set.Ioo (-1 : ℝ) 1, f x*g x*w x ∂volume) := by
    dsimp [I]
    rw [show (fun x => (f x+g x)^2*w x) =
      fun x => f x^2*w x+g x^2*w x+2*(f x*g x*w x) from funext (fun x => by ring),
      integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
      integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
      integral_const_mul]
    ring
  have hsum := (((hs (fun x => f x+g x) (hf.add hg)).sub (hs f hf)).sub (hs g hg)).mul_left (1/2 : ℝ)
  change HasSum (fun j => c f j*c g j/h j) _; rw [hI] at hsum
  convert hsum using 1
  · ext j
    rw [hc]; ring
  · ring
open Polynomial in
private theorem xuAffine_matrix_flow (a b : ℝ)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(a+b*x)*xuWeight q x ∂volume = 0)
    (q : ℝ) (i j : ℕ) :
    let w := fun t x => (a+b*x)*xuWeight t x; let V := fun x => Real.log (xuWeight 1 x)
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
  have hw (t : ℝ) : Continuous (w t) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul (xuWeight_continuous t)
  have hwp (t : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) : 0 < w t x :=
    mul_pos (hp x hx) (xuWeight_pos t x)
  have hVc : Continuous V := (xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')
  have hh (t : ℝ) (j : ℕ) : 0 < h t j := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (P t j) (hP t j).monic.ne_zero
    exact xuIntegral_pos _ (((P t j).continuous.pow 2).mul (hw t))
      (fun y hy => mul_nonneg (sq_nonneg _) (hwp t y hy).le)
      ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (hwp t x hx)⟩
  have hort (t : ℝ) (i j : ℕ) (hij : i ≠ j) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P t i).eval x*(P t j).eval x*w t x ∂volume) = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · have h := hO t j (P t i) (by rw [(hP t i).natDegree_eq]; exact hij)
      simpa only [w,← mul_assoc,mul_comm ((P t i).eval _)] using h
    · simpa only [w,← mul_assoc] using hO t i (P t j) (by rw [(hP t j).natDegree_eq]; exact hij)
  choose D hD hPc hDc hPd using fun j : ℕ =>
    xuAffine_eval_derivative a b hp j (fun t => P t j) (fun t => hP t j) (fun t => hO t j)
  let c := fun t i j => ∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P t i).eval x*(P t j).eval x*w t x ∂volume
  have hder (n j : ℕ) (hj : j < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (D n q).eval x*(P q j).eval x*w q x ∂volume) = -c q n j := by
    have hd := xuAffine_cross_derivative a b (fun _ : ℝ => 1) continuous_const
      (fun t => P t n) (fun t => P t j) (D n) (D j) (hPc n) (hPc j) (hDc n) (hDc j)
      (hPd n) (hPd j) q
    have hzero : (fun t : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 : ℝ)*(P t n).eval x*(P t j).eval x*(a+b*x)*xuWeight t x ∂volume) = fun _ => 0 := by
      ext t; simpa only [one_mul,w,← mul_assoc] using hort t n j (ne_of_gt hj)
    rw [hzero] at hd; have hz := hd.unique (hasDerivAt_const q (0 : ℝ))
    have hz₂ : (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*(D j q).eval x*w q x ∂volume) = 0 := by
      rcases hD j q with hzero | hdeg
      · simp [hzero]
      · simpa only [w,← mul_assoc] using hO q n (D j q) (hdeg.trans hj)
    have he : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (1 : ℝ)*((D n q).eval x*(P q j).eval x+(P q n).eval x*(D j q).eval x+
        (P q n).eval x*(P q j).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x ∂volume) =
      (∫ x in Set.Ioo (-1 : ℝ) 1, (D n q).eval x*(P q j).eval x*w q x ∂volume)+
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*(D j q).eval x*w q x ∂volume)+c q n j := by
      rw [show (fun x : ℝ => (1 : ℝ)*((D n q).eval x*(P q j).eval x+(P q n).eval x*(D j q).eval x+
          (P q n).eval x*(P q j).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x) =
          fun x => (D n q).eval x*(P q j).eval x*w q x+
            (P q n).eval x*(D j q).eval x*w q x+V x*(P q n).eval x*(P q j).eval x*w q x
          from funext (fun x => by dsimp [V,w]; ring)]
      rw [integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
        integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))]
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
    have hd := xuAffine_cross_derivative a b V hVc (fun t => P t i) (fun t => P t j) (D i) (D j)
      (hPc i) (hPc j) (hDc i) (hDc j) (hPd i) (hPd j) q
    have he : (∫ x in Set.Ioo (-1 : ℝ) 1,
      V x*((D i q).eval x*(P q j).eval x+(P q i).eval x*(D j q).eval x+
        (P q i).eval x*(P q j).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x ∂volume) =
      I-S i-S j := by
      rw [show (fun x : ℝ => V x*((D i q).eval x*(P q j).eval x+(P q i).eval x*(D j q).eval x+
          (P q i).eval x*(P q j).eval x*Real.log (xuWeight 1 x))*(a+b*x)*xuWeight q x) =
          fun x => (V x*(P q i).eval x)*(V x*(P q j).eval x)*w q x+
            V x*(P q j).eval x*(D i q).eval x*w q x+
            V x*(P q i).eval x*(D j q).eval x*w q x
          from funext (fun x => by dsimp [V,w]; ring),
        integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
        integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
        hproj j i,hproj i j]
      have hS : (∑ k ∈ Finset.range i, c q j k*c q i k/h q k) = S i := by
        dsimp [S]; apply Finset.sum_congr rfl
        intro k hk; ring
      rw [hS]; dsimp [I,S]
      ring
    rw [he] at hd
    convert hd using 1
    ext t; dsimp [c,w]
    simp only [mul_assoc]
  have hhd (l : ℕ) : HasDerivAt (fun t => h t l) (c q l l) q := by
    convert xuAffine_norm_hasDerivAt a b hp l (fun t => P t l) (fun t => hP t l) (fun t => hO t l) q using 1
    · ext t
      dsimp [h,w]; simp only [mul_assoc]
    · dsimp [c,V,w]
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
  <;> ring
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
private theorem xuJacobi_norm_ratio (Q R : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n))
    (hR : ∀ n, IsMonicOfDegree (R n) n)
    (hO : ∀ (n : ℕ) (S : Polynomial ℝ), S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x*S.eval x*(1-x) ∂volume = 0)
    (n : ℕ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, (R (n+1)).eval x^2*(1-x) ∂volume) =
      (((n : ℝ)+1)*((n : ℝ)+2)/(2*(n : ℝ)+3)^2)*
      (∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x^2*(1-x) ∂volume) := by
  have hn (k : ℕ) := xuChristoffel_norm_of_orthogonal (hQ k) (hQ (k+1)) (hR k)
    (fun S hS => by simpa only [xuWeight_zero,mul_one] using hO k S hS)
  simp only [xuWeight_zero,mul_one] at hn
  have hstep (k : ℕ) : (Q (k+1)).eval 1/(Q k).eval 1 = ((k : ℝ)+1)/(2*(k : ℝ)+1) := by
    have h := xuLegendre_endpoint_step (hQ k) (hQ (k+1)); field_simp [(xuOrthogonal_endpoint_pos (hQ k)).ne']
    linarith
  rw [hn,hn,hstep,hstep,xuLegendre_norm_ratio (hQ n) (hQ (n+1)) (hQ (n+2))]; push_cast
  field_simp; ring

open Polynomial in
private theorem xuJacobi_christoffel_poly (Q R : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n))
    (hR : ∀ n, IsMonicOfDegree (R n) n)
    (hO : ∀ (n : ℕ) (S : Polynomial ℝ), S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x*S.eval x*(1-x) ∂volume = 0)
    (n : ℕ) :
    (X-1)*R n = Q (n+1)-C (((n : ℝ)+1)/(2*(n : ℝ)+1))*Q n := by
  apply Polynomial.funext; intro x
  have h := congrArg (eval x) (xuLegendre_raise (hQ n) (hQ (n+1)))
  simp only [eval_sub,eval_mul,eval_X,eval_C,eval_one,eval_pow] at h
  simp only [eval_sub,eval_mul,eval_X,eval_C,eval_one]
  rw [xuLegendre_christoffel_eval (hQ n) (hQ (n+1)) (hR n)
    (fun S hS => by simpa only [xuWeight_zero,mul_one] using hO n S hS)]
  field_simp; nlinarith

open Polynomial in
private theorem xuJacobi_three_term (Q R : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n))
    (hR : ∀ n, IsMonicOfDegree (R n) n)
    (hO : ∀ (n : ℕ) (S : Polynomial ℝ), S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x*S.eval x*(1-x) ∂volume = 0)
    (n : ℕ) :
    X*R (n+1) = R (n+2)+C (-1/((2*(n : ℝ)+3)*(2*(n : ℝ)+5)))*R (n+1)+
      C (((n : ℝ)+1)*((n : ℝ)+2)/(2*(n : ℝ)+3)^2)*R n := by
  let N : ℝ := (n : ℝ)+1; let r := N/(2*N-1)
  let s := (N+1)/(2*N+1); let t := (N+2)/(2*N+3)
  let a := N^2/((2*N-1)*(2*N+1)); let b := (N+1)^2/((2*N+1)*(2*N+3))
  let β := -1/((2*N+1)*(2*N+3)); let γ := N*(N+1)/(2*N+1)^2
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 0 < 2*N-1 := by linarith
  have h₀ : (X-1)*R n = Q (n+1)-C r*Q n := by
    convert xuJacobi_christoffel_poly Q R hQ hR hO n using 2 <;> dsimp [r,N] <;> ring
  have h₁ : (X-1)*R (n+1) = Q (n+2)-C s*Q (n+1) := by
    convert xuJacobi_christoffel_poly Q R hQ hR hO (n+1) using 2 <;> dsimp [s,N] <;> push_cast <;> ring
  have h₂ : (X-1)*R (n+2) = Q (n+3)-C t*Q (n+2) := by
    convert xuJacobi_christoffel_poly Q R hQ hR hO (n+2) using 2 <;> dsimp [t,N] <;> push_cast <;> ring
  have h₃ : X*Q (n+1) = Q (n+2)+C a*Q n := by
    convert xuLegendre_three_term (hQ n) (hQ (n+1)) (hQ (n+2)) using 2 <;> dsimp [a,N] <;> ring
  have h₄ : X*Q (n+2) = Q (n+3)+C b*Q (n+1) := by
    convert xuLegendre_three_term (hQ (n+1)) (hQ (n+2)) (hQ (n+3)) using 2 <;> dsimp [b,N] <;> push_cast <;> ring
  have hβ : β = t-s := by dsimp [β,t,s]; field_simp <;> ring
  have hγ : γ*r = s*a := by dsimp [γ,r,s,a]; field_simp <;> ring
  have hγ' : γ-β*s = b := by dsimp [γ,β,s,b]; field_simp <;> ring
  have he : (X-1)*(X*R (n+1)) =
      (X-1)*(R (n+2)+C β*R (n+1)+C γ*R n) := by
    rw [show (X-1)*(X*R (n+1)) = X*((X-1)*R (n+1)) by ring,h₁,
      mul_sub,show X*(C s*Q (n+1)) = C s*(X*Q (n+1)) by ring,h₄,h₃]
    simp only [mul_add]
    rw [show (X-1)*(C β*R (n+1)) = C β*((X-1)*R (n+1)) by ring,
      show (X-1)*(C γ*R n) = C γ*((X-1)*R n) by ring,h₂,h₁,h₀]
    have he₁ : C β = C t-C s := by rw [hβ,map_sub]
    have he₂ : C γ*C r = C s*C a := by rw [← map_mul,← map_mul,hγ]
    have he₃ : C γ-C β*C s = C b := by rw [← map_mul,← map_sub,hγ']
    linear_combination -Q (n+2)*he₁ - Q (n+1)*he₃ + Q n*he₂
  have hn := mul_left_cancel₀ (show (X-1 : Polynomial ℝ) ≠ 0 by
    simpa only [C_1] using (X_sub_C_ne_zero (1 : ℝ))) he
  convert hn using 2 <;> dsimp [β,γ,N] <;> ring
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

private theorem xuResolvent_integrable (f : ℝ → ℝ) (hf : Continuous f) (z : ℝ) (hz : 1 < z) :
    IntegrableOn (fun x => f x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hc : ContinuousOn (fun x : ℝ => z-x) (Set.Icc (-1) 1) := by fun_prop
  exact ((hf.continuousOn.div hc (fun x hx => by linarith [hx.2])).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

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

open Polynomial in
private theorem xuResolvent_offdiag (w : ℝ → ℝ) (hw : Continuous w)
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
        rw [integral_add (xuResolvent_integrable _ (by fun_prop) z hz)
          (xuIntegral_continuous _ (by fun_prop)),hzero,add_zero]
  let f := fun x : ℝ => T.eval x*(P i).eval x*(P j).eval x*w x/(z-x)
  have hA : |∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume| ≤ C/t := by
    calc
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, |f x| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, ((P i).eval x^2*w x/(z-x)+(P j).eval x^2*w x/(z-x))/2 ∂volume := by
        have hi := xuResolvent_integrable _ (((P i).continuous.pow 2).mul hw) z hz
        have hj := xuResolvent_integrable _ (((P j).continuous.pow 2).mul hw) z hz
        have hf : IntegrableOn f (Set.Ioo (-1 : ℝ) 1) volume :=
          xuResolvent_integrable _ (by fun_prop) z hz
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
          xuResolvent_integrable _ (((P i).continuous.pow 2).mul hw) z hz
        have hj' : IntegrableOn (fun x => (P j).eval x^2*w x/(z-x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          xuResolvent_integrable _ (((P j).continuous.pow 2).mul hw) z hz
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
open Polynomial in
private theorem xuLegendre_center_derivative (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n)) (n : ℕ) :
    (Q n).derivative.eval 0/(Q n).eval 1 =
      -((n : ℝ)+1)*((Q (n+1)).eval 0/(Q (n+1)).eval 1) := by
  have h := congrArg (eval 0) (xuLegendre_raise (hQ n) (hQ (n+1)))
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    mul_zero,zero_mul,sub_zero,one_mul,zero_sub] at h
  have he := xuLegendre_endpoint_step (hQ n) (hQ (n+1))
  field_simp [(xuOrthogonal_endpoint_pos (hQ n)).ne',(xuOrthogonal_endpoint_pos (hQ (n+1))).ne']
  linear_combination -(Q (n+1)).eval 1*h-(Q (n+1)).eval 0*he
open Polynomial in
private theorem xuLegendre_center_even (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n)) (k : ℕ) :
    (Q (2*k)).eval 0/(Q (2*k)).eval 1 =
      (-1 : ℝ)^k*(((2*k).choose k : ℝ)/4^k) := by
  induction k with
  | zero =>
    have h : Q 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hQ 0).1 (hQ 0).2.1; simp [h]
  | succ k ih =>
    have hr := xuLegendre_normalized_recurrence (hQ (2*k)) (hQ (2*k+1)) (hQ (2*k+2)) 0
    simp only [mul_zero,zero_mul,ih] at hr; have ht := xuBinomial_step k
    have hn : 0 < 2*(k : ℝ)+2 := by positivity
    rw [show 2*(k+1) = 2*k+2 by omega,pow_succ]

    rw [show 2*(k+1) = 2*k+2 by omega] at ht
    apply mul_left_cancel₀ hn.ne'; push_cast at hr
    have ht' := congrArg ((-1 : ℝ)^k * ·) ht
    linear_combination hr + ht'

open Polynomial in
private theorem xuLegendre_center_bound (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n)) (n : ℕ) :
    ((Q n).eval 0/(Q n).eval 1)^2 ≤ 4/((n : ℝ)+1) := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k,rfl⟩ := hn
    rw [show k+k=2*k by omega,xuLegendre_center_even Q hQ]
    rw [mul_pow,← pow_mul,show k*2=2*k by omega,pow_mul]
    norm_num
    by_cases hk : k=0
    · subst k; norm_num
    · have hk' : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk'
      have hc := (xuCentral_binomial_bounds k hk').1; push_cast
      calc
        _ ≤ 1/(Real.pi*(k : ℝ)) := by linarith
        _ ≤ 4/(2*(k : ℝ)+1) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hp := Real.pi_gt_three; have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
          nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) hk0.le]
  · obtain ⟨k,rfl⟩ := hn
    have h := xuOrthogonal_parity (hQ (2*k+1)) 0; simp only [neg_zero,pow_succ,pow_mul] at h
    norm_num at h; have hz : (Q (2*k+1)).eval 0 = 0 := by linarith
    rw [hz,zero_div,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    positivity

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem xuMatrix_entry_le_l2_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j (1 : ℝ)
  have h := A.l2_opNorm_mulVec e; have he : ‖e‖ = 1 := by simp [e,PiLp.norm_single]
  rw [he,mul_one] at h
  have h' := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec A e)) i).trans h
  simpa [e,Matrix.mulVec_single_one,Real.norm_eq_abs] using h'
open Polynomial in
private theorem xuLegendre_center_energy (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n)) (n : ℕ) :
    ((Q n).eval 0/(Q n).eval 1)^2+
      ((Q n).derivative.eval 0/(Q n).eval 1)^2/((n : ℝ)*((n : ℝ)+1)+1/2) ≤
      12/((n : ℝ)+1) := by
  have h₀ := xuLegendre_center_bound Q hQ n
  have h₁ := xuLegendre_center_bound Q hQ (n+1); push_cast at h₁
  rw [xuLegendre_center_derivative Q hQ]; have hden : ((n : ℝ)+1)^2/2 ≤ (n : ℝ)*((n : ℝ)+1)+1/2 := by nlinarith
  calc
    _ ≤ 4/((n : ℝ)+1) + (2*((Q (n+1)).eval 0/(Q (n+1)).eval 1)^2) := by
      apply add_le_add h₀
      calc
        _ ≤ (-((n : ℝ)+1)*((Q (n+1)).eval 0/(Q (n+1)).eval 1))^2/(((n : ℝ)+1)^2/2) := by gcongr
        _ = _ := by field_simp <;> ring
    _ ≤ 4/((n : ℝ)+1)+2*(4/((n : ℝ)+1+1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    _ ≤ _ := by
      have h : 4/((n : ℝ)+1+1) ≤ 4/((n : ℝ)+1) := by gcongr <;> linarith
      calc
        _ ≤ 4/((n : ℝ)+1)+2*(4/((n : ℝ)+1)) := by linarith
        _ = _ := by ring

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
open Polynomial in
private theorem xuLegendre_energy_decay (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n)) (n : ℕ) :
    let y := fun x => (Q n).eval x/(Q n).eval 1
    let p := fun x => (Q n).derivative.eval x/(Q n).eval 1; let D := fun x : ℝ => 1-x^2
    let Z := fun x : ℝ => x*y x-2*D x*p x
    let B := fun x : ℝ => 1+(2*(n : ℝ)+1)^2*D x
    let E := fun x => Real.sqrt (D x)*(y x^2+Z x^2/B x)
    ∀ x ∈ Set.Ico (0 : ℝ) 1, E x ≤ 12/((n : ℝ)+1) := by
  intro y p D Z B E
  have hD (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : 0 < D x := by
    dsimp [D]; nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
  have hB (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : 0 < B x := by
    have h := hD x hx; dsimp [B]
    positivity
  have hP := xuOrthogonal_endpoint_pos (hQ n)
  have hODE (x : ℝ) : D x*((Q n).derivative.derivative.eval x/(Q n).eval 1) =
      2*x*p x-(n : ℝ)*((n : ℝ)+1)*y x := by
    have h := congrArg (eval x) (xuLegendre_equation (hQ n))
    rw [derivative_mul,derivative_sub,derivative_one,derivative_pow,derivative_X] at h
    simp only [zero_sub,eval_add,eval_mul,eval_sub,eval_neg,eval_C,eval_X,eval_pow,eval_one,
      eval_natCast,one_mul,mul_one] at h
    norm_num at h; dsimp [D,p,y]
    field_simp [hP.ne']; linarith
  have hder (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      HasDerivAt E (-2*x*Z x^2/(Real.sqrt (D x)*B x^2)) x := by
    have hy : HasDerivAt y (p x) x := ((Q n).hasDerivAt x).div_const _
    have hp : HasDerivAt p ((Q n).derivative.derivative.eval x/(Q n).eval 1) x :=
      ((Q n).derivative.hasDerivAt x).div_const _
    have hDd : HasDerivAt D (-2*x) x := by
      convert ((hasDerivAt_id x).pow 2).const_sub 1 using 1 <;> simp [D,Pi.pow_apply] <;> ring
    have hSd := hDd.sqrt (hD x hx).ne'
    have hZd : HasDerivAt Z ((1+2*(n : ℝ)*((n : ℝ)+1))*y x+x*p x) x := by
      convert ((hasDerivAt_id x).mul hy).sub ((hDd.mul hp).const_mul 2) using 1
      · ext t
        simp [Z,mul_assoc]
      · dsimp [id]
        linarith [hODE x]
    have hBd : HasDerivAt B (-(2*(n : ℝ)+1)^2*2*x) x := by
      convert (hDd.const_mul ((2*(n : ℝ)+1)^2)).const_add 1 using 1 <;> ring
    have he := hSd.mul ((hy.pow 2).add ((hZd.pow 2).div hBd (hB x hx).ne'))
    convert he using 1
    have hs : 0 < Real.sqrt (D x) := Real.sqrt_pos.2 (hD x hx)
    have hs2 : Real.sqrt (D x)^2 = D x := Real.sq_sqrt (hD x hx).le

    simp only [Pi.add_apply,Pi.div_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one]
    field_simp [(hB x hx).ne',hs.ne']

    rw [hs2]; dsimp [Z,B,D]
    ring
  have hm : AntitoneOn E (Set.Ico (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro x hx
      exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx; exact (hder x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx; rw [(hder x hx').deriv]
      have hpos : 0 ≤ x := hx'.1
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hpos (sq_nonneg (Z x))]) (by positivity)
  intro x hx; have h := hm (show (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num) hx hx.1
  have he : E 0 = y 0^2+p 0^2/((n : ℝ)*((n : ℝ)+1)+1/2) := by
    dsimp [E,D,Z,B]; norm_num
    field_simp; ring
  rw [he] at h; exact h.trans (xuLegendre_center_energy Q hQ n)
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
private theorem xuLegendre_angular_elementary (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n)) (n : ℕ) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    |(Q 0 n).eval (Real.cos θ)/(Q 0 n).eval 1| ≤ 1 ∧
    |(Q 0 n).derivative.eval (Real.cos θ)/(Q 0 n).eval 1| ≤ (n : ℝ)^2 := by
  let t := fun j : ℕ => ((2*j).choose j : ℝ)/4^j; let a := fun j => t j*t (n-j)
  let f := fun θ : ℝ => (Q 0 n).eval (Real.cos θ)/(Q 0 n).eval 1
  have hexp (u : ℝ) : f u = ∑ j ∈ Finset.range (n+1), a j*Real.cos (((n : ℝ)-2*j)*u) :=
    xuLegendre_cosine_expansion Q hQ u n
  have ha (j : ℕ) : 0 ≤ a j := by dsimp [a,t]; positivity
  have hs : (∑ j ∈ Finset.range (n+1), a j) = 1 := by
    have h := hexp 0; dsimp only [f] at h
    simp only [Real.cos_zero,mul_zero,mul_one,div_self (xuOrthogonal_endpoint_pos (hQ n)).ne'] at h; exact h.symm
  constructor
  · rw [show (Q 0 n).eval (Real.cos θ)/(Q 0 n).eval 1=f θ by rfl,hexp]
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), |a j*Real.cos (((n : ℝ)-2*j)*θ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n+1), a j := by
        apply Finset.sum_le_sum; intro j hj
        rw [abs_mul,abs_of_nonneg (ha j)]; exact mul_le_of_le_one_right (ha j) (Real.abs_cos_le_one _)
      _ = _ := hs
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hder : HasDerivAt f ((Q 0 n).derivative.eval (Real.cos θ)*(-Real.sin θ)/(Q 0 n).eval 1) θ :=
      (((Q 0 n).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).div_const _
    have hd : HasDerivAt f (∑ j ∈ Finset.range (n+1),
        a j*(-Real.sin (((n : ℝ)-2*j)*θ))*((n : ℝ)-2*j)) θ := by
      rw [show f = (fun u : ℝ => ∑ j ∈ Finset.range (n+1), a j*Real.cos (((n : ℝ)-2*j)*u)) from funext hexp]
      apply HasDerivAt.fun_sum; intro j hj
      have hangle : HasDerivAt (fun u : ℝ => ((n : ℝ)-2*j)*u) ((n : ℝ)-2*j) θ :=
        by simpa only [id_eq,mul_one] using ((hasDerivAt_id θ).const_mul ((n : ℝ)-2*j))
      convert (((Real.hasDerivAt_cos _).comp θ hangle).const_mul (a j)) using 1 <;> simp [Function.comp_def] <;> ring
    have h := hder.unique hd
    have hfreq (j : ℕ) (hj : j < n+1) : |(n : ℝ)-2*j| ≤ n := by
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hj
      exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
    have hsinmul (j : ℕ) (hj : j < n+1) : |Real.sin (((n : ℝ)-2*j)*θ)| ≤ |(n : ℝ)-2*j| *Real.sin θ := by
      by_cases hj' : 2*j ≤ n
      · have he : (n : ℝ)-2*j = ((n-2*j : ℕ) : ℝ) := by rw [Nat.cast_sub hj',Nat.cast_mul,Nat.cast_ofNat]
        rw [he,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n-2*j))]
        simpa only [abs_of_pos hsin] using xuSin_nat_mul_bound (n-2*j) θ
      · have hji : n ≤ 2*j := by omega
        have he : (n : ℝ)-2*j = -((2*j-n : ℕ) : ℝ) := by rw [Nat.cast_sub hji,Nat.cast_mul,Nat.cast_ofNat]; ring
        rw [he,neg_mul,Real.sin_neg,abs_neg,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*j-n))]
        simpa only [abs_of_pos hsin] using xuSin_nat_mul_bound (2*j-n) θ
    have hb : |∑ j ∈ Finset.range (n+1), a j*(-Real.sin (((n : ℝ)-2*j)*θ))*((n : ℝ)-2*j)| ≤
        (n : ℝ)^2*Real.sin θ := by
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1), |a j*(-Real.sin (((n : ℝ)-2*j)*θ))*((n : ℝ)-2*j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (n+1), a j*((n : ℝ)^2*Real.sin θ) := by
          apply Finset.sum_le_sum; intro j hj
          rw [abs_mul,abs_mul,abs_of_nonneg (ha j),abs_neg]; have hs' := hsinmul j (Finset.mem_range.mp hj)
          have hf' := hfreq j (Finset.mem_range.mp hj)
          calc
            _ ≤ a j*(|(n : ℝ)-2*j| *Real.sin θ)* |(n : ℝ)-2*j| := by gcongr
            _ ≤ a j*((n : ℝ)*Real.sin θ)*(n : ℝ) := by gcongr
            _ = _ := by ring
        _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
    apply (mul_le_mul_iff_of_pos_right hsin).1; rw [← abs_of_pos hsin,← abs_mul,div_mul_eq_mul_div,← abs_neg]
    rw [show -((Q 0 n).derivative.eval (Real.cos θ)*Real.sin θ/(Q 0 n).eval 1) =
      (Q 0 n).derivative.eval (Real.cos θ)*(-Real.sin θ)/(Q 0 n).eval 1 by ring,h,abs_of_pos hsin]
    exact hb
open Polynomial in
private theorem xuGram_quadratic (w : ℝ → ℝ) (hw : Continuous w) (P : ℕ → Polynomial ℝ)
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
      rw [integral_finsetSum _ (fun j _ => xuIntegral_continuous _ (by fun_prop))]
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin n, ∑ j : Fin n,
        (c i*(P i).eval x)*(c j*(P j).eval x)*w x ∂volume := by
      rw [integral_finsetSum _ (fun i _ => xuIntegral_continuous _ (by fun_prop))]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm])

open Polynomial in
private theorem xuLegendre_density_bounds (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n)) (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    let y := (Q n).eval x/(Q n).eval 1; let p := (Q n).derivative.eval x/(Q n).eval 1
    let s := Real.sqrt (1-x^2)
    y^2 ≤ 12/(((n : ℝ)+1)*s) ∧
      (1-x^2)*p^2 ≤ 36*((n : ℝ)+1)/s := by
  have hpos (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      let y := (Q n).eval x/(Q n).eval 1; let p := (Q n).derivative.eval x/(Q n).eval 1
      let s := Real.sqrt (1-x^2)
      y^2 ≤ 12/(((n : ℝ)+1)*s) ∧ (1-x^2)*p^2 ≤ 36*((n : ℝ)+1)/s := by
    intro y p s; let N : ℝ := (n : ℝ)+1
    let D := 1-x^2; let Z := x*y-2*D*p
    let B := 1+(2*(n : ℝ)+1)^2*D
    have hN : 0 < N := by dsimp [N]; positivity
    have hD : 0 < D := by
      dsimp [D]; nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
    have hs : 0 < s := Real.sqrt_pos.2 hD; have hs2 : s^2 = D := Real.sq_sqrt hD.le
    have hB : 0 < B := by dsimp [B]; positivity
    have hE := xuLegendre_energy_decay Q hQ n x hx; change s*(y^2+Z^2/B) ≤ 12/N at hE
    have hE' : y^2+Z^2/B ≤ 12/(N*s) := by
      rw [div_mul_eq_div_div]; apply (le_div_iff₀ hs).2
      rw [mul_comm]; exact hE
    have hy : y^2 ≤ 12/(N*s) := (le_add_of_nonneg_right (by positivity)).trans hE'
    have hZ : Z^2 ≤ 12*B/(N*s) := by
      have h : Z^2/B ≤ 12/(N*s) := (le_add_of_nonneg_left (sq_nonneg _)).trans hE'
      have h' := (div_le_iff₀ hB).1 h
      convert h' using 1 <;> ring
    refine ⟨hy,?_⟩; change D*p^2 ≤ 36*N/s
    by_cases hlarge : 1 ≤ N^2*D
    · have hBbound : 1+B ≤ 6*N^2*D := by
        have h := (show (2*(n : ℝ)+1)^2 ≤ 4*N^2 by dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
        have h' := mul_le_mul_of_nonneg_right h hD.le; dsimp [B]
        nlinarith
      have hxs : x^2 ≤ 1 := by nlinarith [hD]
      have hdiff : D*p^2 ≤ (y^2+Z^2)/(2*D) := by
        apply (le_div_iff₀ (by positivity : 0 < 2*D)).2
        have h := sq_nonneg (x*y+Z)
        have he : (x*y-Z)^2 = (2*D*p)^2 := by dsimp [Z]; ring
        have hv : x^2*y^2 ≤ y^2 := by nlinarith [mul_le_mul_of_nonneg_right hxs (sq_nonneg y)]
        nlinarith
      calc
        _ ≤ _ := hdiff
        _ ≤ (12/(N*s)+12*B/(N*s))/(2*D) := div_le_div_of_nonneg_right (add_le_add hy hZ) (by positivity)
        _ = 6*(1+B)/(N*s*D) := by ring
        _ ≤ 6*(6*N^2*D)/(N*s*D) := by gcongr
        _ = _ := by field_simp <;> ring
    · let θ := Real.arccos x
      have hθ : θ ∈ Set.Ioo 0 Real.pi := ⟨Real.arccos_pos.2 hx.2,Real.arccos_lt_pi.2 (by linarith [hx.1])⟩
      have hcos : Real.cos θ = x := Real.cos_arccos (by linarith [hx.1]) hx.2.le
      have ha := (xuLegendre_angular_elementary (fun _ n => Q n) hQ n θ hθ).2; rw [hcos] at ha
      change |p| ≤ (n : ℝ)^2 at ha
      have hp : p^2 ≤ N^4 := by
        rw [← sq_abs]
        have h : |p| ≤ N^2 := ha.trans (by dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
        calc
          _ ≤ (N^2)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = _ := by ring
      have hNs : N*s ≤ 1 := by
        have he : (N*s)^2 = N^2*D := by rw [mul_pow,hs2]
        have hh : (N*s)^2 ≤ (1 : ℝ)^2 := by rw [he]; norm_num; linarith [not_le.mp hlarge]
        exact (sq_le_sq₀ (by positivity) (by norm_num)).1 hh
      calc
        _ ≤ D*N^4 := mul_le_mul_of_nonneg_left hp hD.le
        _ = (N^2*D)*N^2 := by ring
        _ ≤ 1*N^2 := mul_le_mul_of_nonneg_right (not_le.mp hlarge).le (by positivity)
        _ ≤ 36*N/s := by
          apply (le_div_iff₀ hs).2; have h := mul_le_mul_of_nonneg_left hNs hN.le
          nlinarith
  rcases le_total 0 x with hp | hn
  · exact hpos x ⟨hp,hx.2⟩
  · have h := hpos (-x) ⟨by linarith,by linarith [hx.1]⟩
    dsimp only at h ⊢; rw [xuOrthogonal_parity (hQ n),xuOrthogonal_derivative_parity (hQ n),neg_sq] at h
    have he (k : ℕ) (a b : ℝ) : (((-1 : ℝ)^k*a)/b)^2 = (a/b)^2 := by
      rw [div_pow,mul_pow,← pow_mul,show k*2=2*k by omega,pow_mul]
      norm_num [div_pow]
    simp only [he] at h; exact h

open Polynomial in
private theorem xuGram_psd_bounds (w₀ w₁ : ℝ → ℝ) (hw₀ : Continuous w₀) (hw₁ : Continuous w₁)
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
    constructor <;> apply integral_mono_ae (xuIntegral_continuous _ (by fun_prop))
      (xuIntegral_continuous _ (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h := (hcomp x hx).1
      calc
        _ = (∑ i : Fin n, c i*(P i).eval x)^2*(L*w₀ x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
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
private theorem xuClassical_density_jacobi (Q R : ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q n))
    (hR : ∀ n, IsMonicOfDegree (R n) n)
    (hO : ∀ (n : ℕ) (S : Polynomial ℝ), S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x*S.eval x*(1-x) ∂volume = 0)
    (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (Q n).eval x^2/(∫ u in Set.Ioo (-1 : ℝ) 1, (Q n).eval u^2 ∂volume) ≤
      12/Real.sqrt (1-x^2) ∧
    ((R n).eval x)^2*(1-x)/(∫ u in Set.Ioo (-1 : ℝ) 1, (R n).eval u^2*(1-u) ∂volume) ≤
      96/Real.sqrt (1-x^2) := by
  let N : ℝ := (n : ℝ)+1; let s := Real.sqrt (1-x^2)
  let y := (Q n).eval x/(Q n).eval 1; let p := (Q n).derivative.eval x/(Q n).eval 1
  let h := (Q n).eval 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hh : 0 < h := xuOrthogonal_endpoint_pos (hQ n)
  have hh' : (Q n).eval 1 ≠ 0 := (xuOrthogonal_endpoint_pos (hQ n)).ne'
  have hx1 : 0 ≤ 1-x := by linarith [hx.2]
  have hxD : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg hx1 (by linarith [hx.1] : 0 ≤ 1+x)]
  have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)])
  obtain ⟨hy,hp⟩ := xuLegendre_density_bounds Q hQ n x hx; change y^2 ≤ 12/(N*s) at hy
  change (1-x^2)*p^2 ≤ 36*N/s at hp; have hnorm := xuLegendre_norm (hQ n) (hQ (n+1))
  have hstep := xuLegendre_endpoint_step (hQ n) (hQ (n+1))
  have hratio : (Q (n+1)).eval 1/(Q n).eval 1 = N/(2*(n : ℝ)+1) := by
    dsimp [N]; exact (div_eq_div_iff hh' (by positivity)).2 (by linarith)
  have hnorm' := xuChristoffel_norm_of_orthogonal (hQ n) (hQ (n+1)) (hR n)
    (fun S hS => by simpa only [xuWeight_zero,mul_one] using hO n S hS)
  simp only [xuWeight_zero,mul_one] at hnorm'; rw [hratio,hnorm] at hnorm'
  have heR := xuLegendre_christoffel_eval (hQ n) (hQ (n+1)) (hR n)
    (fun S hS => by simpa only [xuWeight_zero,mul_one] using hO n S hS) x
  constructor
  · rw [hnorm]
    change _ ≤ 12/s
    calc
      _ = y^2*((2*(n : ℝ)+1)/2) := by dsimp [y,h]; field_simp [hh'] <;> ring
      _ ≤ (12/(N*s))*((2*(n : ℝ)+1)/2) := mul_le_mul_of_nonneg_right hy (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ (12/(N*s))*N := mul_le_mul_of_nonneg_left (by dsimp [N]; linarith) (by positivity)
          _ = _ := by field_simp
  · rw [hnorm',heR]
    change _ ≤ 96/s
    have he : (((n : ℝ)+1)*(Q n).eval x+(1+x)*(Q n).derivative.eval x)/(2*(n : ℝ)+1) =
        h*(N*y+(1+x)*p)/(2*(n : ℝ)+1) := by dsimp [y,p,h,N]; field_simp [hh'] <;> ring
    rw [he]
    calc
      _ = (1-x)*(N*y+(1+x)*p)^2/(2*N) := by dsimp [h]; field_simp [hh'] <;> ring
      _ ≤ (1-x)*(2*(N*y)^2+2*((1+x)*p)^2)/(2*N) := by
        gcongr
        nlinarith [sq_nonneg (N*y-(1+x)*p)]
      _ = (1-x)*N*y^2+(1+x)*(1-x^2)*p^2/N := by field_simp <;> ring
      _ ≤ 2*N*y^2+2*(36*N/s)/N := by
        apply add_le_add
        · gcongr <;> linarith [hx.1]
        · rw [mul_assoc]
          apply div_le_div_of_nonneg_right _ hN.le
          exact mul_le_mul (by linarith [hx.2]) hp (by positivity : 0 ≤ (1-x^2)*p^2) (by norm_num)
      _ ≤ 2*N*(12/(N*s))+2*(36*N/s)/N := add_le_add (mul_le_mul_of_nonneg_left hy (by positivity)) le_rfl
      _ = _ := by field_simp <;> ring
open Polynomial in
private theorem xuBasis_change_decay (w₀ : ℝ → ℝ) (hw₀ : Continuous w₀)
    (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, (P n).natDegree = n ∧ P n ≠ 0)
    (horth : ∀ i j : ℕ,
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w₀ x ∂volume) = if i=j then 1 else 0)
    (L U D : ℝ) (hL : 0 < L) (hU : L < U) (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w₁ : ℝ → ℝ),
    Continuous w₁ →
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
        apply integral_mono_ae (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; rw [abs_mul,abs_of_nonneg (hw₁0 x hx)]
        apply mul_le_mul_of_nonneg_right _ (hw₁0 x hx); rw [abs_mul]
        nlinarith [sq_nonneg (|(P n).eval x|-|(R n).eval x|),sq_abs ((P n).eval x),sq_abs ((R n).eval x)]
      _ ≤ _ := by
        rw [show (fun x => ((P n).eval x^2+(R n).eval x^2)/2*w₁ x) =
          fun x => ((P n).eval x^2*w₁ x+(R n).eval x^2*w₁ x)/2 from funext (fun x => by ring),
          integral_div,integral_add (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
          hRn n]
        linarith
  have hvec : Matrix.mulVec G c = Pi.single (Fin.last n) τ := by
    ext k
    have hs : (Matrix.mulVec G c) k = ∫ x in Set.Ioo (-1 : ℝ) 1,
        (P k).eval x*(R n).eval x*w₁ x ∂volume := by
      change ∑ j : Fin (n+1), (∫ x in Set.Ioo (-1 : ℝ) 1, (P k).eval x*(P j).eval x*w₁ x ∂volume)*c j = _
      rw [hc]; simp only [eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,Finset.sum_mul]
      rw [integral_finsetSum _ (fun j _ => xuIntegral_continuous _ (by fun_prop))]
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
private theorem xuArcsine_resolvent_bound (t : ℝ) (ht : 0 < t) :
    let f := fun x : ℝ => 1/(Real.sqrt (1-x^2)*(Real.cosh t-x))
    IntegrableOn f (Set.Ioo (-1 : ℝ) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume) ≤ 16/t := by
  intro f; let z := Real.cosh t
  have hz : 1 < z := Real.one_lt_cosh.mpr ht.ne'
  have hi : IntegrableOn (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) (Set.Ioo (-1 : ℝ) 1) volume := by
    refine (show IntegrableOn (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) (Set.Ioc (-1) 1) volume from ?_).mono_set Set.Ioo_subset_Ioc_self
    simpa only [Real.sqrt_inv] using Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.1
  refine ⟨?_,?_⟩
  · refine (hi.const_mul (1/(z-1))).mono' (by apply Measurable.aestronglyMeasurable; dsimp [f]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.2 (by
      nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)])
    have hzx : 0 < z-x := by linarith [hx.2]
    rw [Real.norm_eq_abs]; change |1/(Real.sqrt (1-x^2)*(z-x))| ≤ _
    rw [abs_of_nonneg (by positivity),← one_div_mul_one_div]
    rw [mul_comm (1/Real.sqrt (1-x^2)),one_div (Real.sqrt (1-x^2))]
    gcongr <;> linarith [hx.2]
  · have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun s => -Real.sin s)
      (g := f) Real.continuous_cos.continuousOn (fun s _ => Real.hasDerivAt_cos s)
      (fun s hs => by rw [min_eq_left Real.pi_pos.le,max_eq_right Real.pi_pos.le] at hs
                      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le hs.2.le))
    rw [Real.cos_zero,Real.cos_pi,intervalIntegral.integral_symm (a := (-1 : ℝ)) (b := 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at hsub
    have he : (∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume) =
        ∫ θ in (0 : ℝ)..Real.pi, 1/(z-Real.cos θ) := by
      rw [← neg_inj,← hsub,← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le; intro θ hθ
      dsimp only [Function.comp_apply,f]; rw [← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1.le hθ.2.le]
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hden : 0 < z-Real.cos θ := by linarith [Real.cos_le_one θ]
      change 1/(Real.sin θ*(z-Real.cos θ))*(-Real.sin θ) = -(1/(z-Real.cos θ)); field_simp
    have hcosh : 1+t^2/2 ≤ z := by
      have h := Real.self_le_sinh_iff.2 (show 0 ≤ t/2 by positivity)
      have hs := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) h 2
      have he := Real.cosh_sq_sub_sinh_sq (t/2); dsimp [z]
      rw [show t=2*(t/2) by ring,Real.cosh_two_mul]
      nlinarith
    have hθ (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) : (t+θ)^2/16 ≤ z-Real.cos θ := by
      have hc := Real.cos_le_one_sub_mul_cos_sq (show |θ| ≤ Real.pi by rw [abs_of_nonneg hθ.1]; exact hθ.2)
      have hp := Real.pi_lt_four
      have hconst : (1 : ℝ)/8 ≤ 2/Real.pi^2 := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith [Real.pi_pos]
      have hθc := mul_le_mul_of_nonneg_right hconst (sq_nonneg θ); nlinarith [sq_nonneg (t-θ)]
    have hm : ∫ θ in (0 : ℝ)..Real.pi, 16/(t+θ)^2 ≤ 16/t := by
      have hder (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
          HasDerivAt (fun x => -16/(t+x)) (16/(t+θ)^2) θ := by
        have hpos : 0 < t+θ := by linarith [hθ.1]
        convert (hasDerivAt_const θ (-16 : ℝ)).div ((hasDerivAt_id θ).const_add t) hpos.ne' using 1
        · ext u
          simp [id,Pi.div_apply]
        · simp [id] <;> ring
      have hc : ContinuousOn (fun θ : ℝ => 16/(t+θ)^2) (Set.Icc 0 Real.pi) :=
        continuous_const.continuousOn.div ((continuous_const.add continuous_id).pow 2).continuousOn
          (fun θ hθ => pow_ne_zero 2 (by linarith [hθ.1]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ => hder θ (by rwa [Set.uIcc_of_le Real.pi_pos.le] at hθ))
        (hc.intervalIntegrable_of_Icc Real.pi_pos.le)]
      simp only [add_zero,neg_div,sub_neg_eq_add]
      have h := div_nonneg (by norm_num : 0 ≤ (16 : ℝ)) (by positivity : 0 ≤ t+Real.pi)
      linarith
    rw [he]
    calc
      _ ≤ ∫ θ in (0 : ℝ)..Real.pi, 16/(t+θ)^2 := by
        have hc₁ : Continuous (fun θ : ℝ => 1/(z-Real.cos θ)) :=
          continuous_const.div (continuous_const.sub Real.continuous_cos) (fun θ => by linarith [Real.cos_le_one θ])
        have hc₂ : ContinuousOn (fun θ : ℝ => 16/(t+θ)^2) (Set.Icc 0 Real.pi) :=
          continuous_const.continuousOn.div ((continuous_const.add continuous_id).pow 2).continuousOn
            (fun θ hθ => pow_ne_zero 2 (by linarith [hθ.1]))
        apply intervalIntegral.integral_mono_on Real.pi_pos.le (hc₁.intervalIntegrable _ _)
          (hc₂.intervalIntegrable_of_Icc Real.pi_pos.le)
        intro θ hθ'
        calc
          _ ≤ 1/((t+θ)^2/16) := one_div_le_one_div_of_le
            (by
              have h : 0 < t+θ := by linarith [hθ'.1]
              exact div_pos (pow_pos h 2) (by norm_num)) (hθ θ hθ')
          _ = _ := by field_simp [(show t+θ ≠ 0 by linarith [hθ'.1])] <;> ring
      _ ≤ _ := hm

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

private theorem xuDiagonal_resolvent_of_density (p w : ℝ → ℝ) (hp : Continuous p) (hw : Continuous w)
    (C : ℝ) (hC : 0 ≤ C)
    (hρ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, p x^2*w x ≤ C/Real.sqrt (1-x^2))
    (t : ℝ) (ht : 0 < t) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, p x^2*w x/(Real.cosh t-x) ∂volume) ≤ 16*C/t := by
  obtain ⟨hi,hb⟩ := xuArcsine_resolvent_bound t ht
  have hz : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht.ne'
  calc
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, C*(1/(Real.sqrt (1-x^2)*(Real.cosh t-x))) ∂volume := by
      apply integral_mono_ae (xuResolvent_integrable _ ((hp.pow 2).mul hw) _ hz) (hi.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      calc
        _ ≤ (C/Real.sqrt (1-x^2))/(Real.cosh t-x) :=
          div_le_div_of_nonneg_right (hρ x hx) (by linarith [hx.2])
        _ = _ := by rw [div_mul_eq_div_div]; ring
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ C*(16/t) := mul_le_mul_of_nonneg_left hb hC
        _ = _ := by ring
open Polynomial in
private theorem xuTransformed_entry_decay (w : ℝ → ℝ) (hw : Continuous w)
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
        rw [integral_finsetSum _ (fun k _ => xuIntegral_continuous _ (by fun_prop))]
        apply Finset.sum_congr rfl; intro k hk
        rw [integral_finsetSum _ (fun l _ => xuIntegral_continuous _ (by fun_prop))]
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
private theorem xuAffine_classical_density (b : ℝ) (hb : b=0 ∨ b = -1)
    (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*(1+b*x) ∂volume = 0)
    (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (P n).eval x^2*(1+b*x)/(∫ u in Set.Ioo (-1 : ℝ) 1, (P n).eval u^2*(1+b*u) ∂volume) ≤
      96/Real.sqrt (1-x^2) := by
  rcases hb with rfl | rfl
  · have hQ (n : ℕ) : xuMonicOrthogonal 0 n (P n) := by
      refine ⟨(hP n).monic,(hP n).natDegree_eq,?_⟩; intro k hk
      refine ⟨xuIntegral_continuous _ (((P n).continuous.mul (continuous_id.pow k)).mul (xuWeight_continuous 0)),?_⟩
      have h := hO n (X^k) (by simpa using hk)
      simpa only [eval_pow,eval_X,zero_mul,add_zero,mul_one,xuWeight_zero] using h
    simp only [zero_mul,add_zero,mul_one]; rw [xuLegendre_norm (hQ n) (hQ (n+1))]
    have hh := xuOrthogonal_endpoint_pos (hQ n)
    have hy := (xuLegendre_density_bounds P hQ n x hx).1
    have hs : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.2 (by
      nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)])
    calc
      _ = ((P n).eval x/(P n).eval 1)^2*((2*(n : ℝ)+1)/2) := by field_simp [hh.ne'] <;> ring
      _ ≤ (12/(((n : ℝ)+1)*Real.sqrt (1-x^2)))*((2*(n : ℝ)+1)/2) :=
        mul_le_mul_of_nonneg_right hy (by positivity)
      _ ≤ (12/(((n : ℝ)+1)*Real.sqrt (1-x^2)))*((n : ℝ)+1) := by gcongr <;> linarith
      _ = 12/Real.sqrt (1-x^2) := by field_simp
      _ ≤ _ := by gcongr <;> norm_num
  · choose Q hQ using xuOrthogonal_exists
    have h := (xuClassical_density_jacobi (Q 0) P (hQ 0) hP
      (fun n S hS => by simpa only [neg_one_mul,← sub_eq_add_neg] using hO n S hS) n x hx).2
    simpa only [neg_one_mul,← sub_eq_add_neg] using h

open Polynomial in
private theorem xuAffine_decay_of_frozen_profiles (b : ℝ)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < 1+b*x)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(1+b*x)*xuWeight q x ∂volume = 0)
    (q₀ : ℝ) (hq₀ : 0 < q₀) :
    let w := fun q x => (1+b*x)*xuWeight q x; let V := fun x => Real.log (xuWeight 1 x)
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
  have hw (q : ℝ) : Continuous (w q) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul (xuWeight_continuous q)
  have hV : Continuous V :=
    (xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')
  have hwp (q : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < w q x := mul_pos (hp x hx) (xuWeight_pos q x)
  have hh (q : ℝ) (n : ℕ) : 0 < h q n := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (P q n) (hP q n).monic.ne_zero
    exact xuIntegral_pos _ (((P q n).continuous.pow 2).mul (hw q))
      (fun y hy => mul_nonneg (sq_nonneg _) (hwp q y hy).le)
      ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (hwp q x hx)⟩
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
      fun x => (P q n).eval x*R.eval x*(1+b*x)*xuWeight q x/Real.sqrt (h q n) from funext (fun x => by dsimp [w]; ring),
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
    have he : xuWeight q x = Real.exp (q*V x) := by
      dsimp [V]
      by_cases hx : x=0 <;> simp [xuWeight,hx,Real.log_exp]
    dsimp [w,L,U]; rw [xuWeight_zero,mul_one,he]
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
  have htrans := xuTransformed_entry_decay (fun x => V x*w q x) (hV.mul (hw q)) (S 0) (S q) A D hA.le hD.le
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

private theorem xuCosine_smooth_coefficient (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)))
    (h0 : deriv f 0 = 0) (h1 : deriv f (Real.pi/2) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
      |∫ θ in (0 : ℝ)..Real.pi/2, f θ*Real.cos (2*(j : ℝ)*θ)| ≤ C/(j : ℝ)^3 := by
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hU : Set.uIcc (0 : ℝ) b = Set.Icc 0 b := Set.uIcc_of_le hb.le
  have hd := hf.deriv; have hd2 := hd.deriv
  have hd3 := hd2.deriv
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hd3.continuousOn.norm
  have hM' (x : ℝ) (hx : x ∈ Set.Icc 0 b) : |deriv (deriv (deriv f)) x| ≤ M := by
    rw [← Real.norm_eq_abs]; exact hM (Set.mem_image_of_mem _ hx)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨le_rfl,hb.le⟩)
  refine ⟨M*b+1,by positivity,?_⟩
  intro j hj; let k : ℝ := 2*j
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
  have hp'' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := b) (u := deriv (deriv f)) (v := fun θ => Real.sin (k*θ))
      (u' := deriv (deriv (deriv f))) (v' := fun θ => k*Real.cos (k*θ))
      (by rw [hU]; exact hd2.continuousOn) (by fun_prop)
      (fun θ hθ => (hd2 θ (hinc θ hθ)).differentiableAt.hasDerivAt)
      (fun θ _ => hs θ)
      (by apply ContinuousOn.intervalIntegrable; rw [hU]; exact hd3.continuousOn)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [hsin,mul_zero,Real.sin_zero,zero_sub] at hp''
  rw [show (fun θ : ℝ => deriv (deriv f) θ*(k*Real.cos (k*θ))) =
    fun θ => k*(deriv (deriv f) θ*Real.cos (k*θ))
    from funext (fun θ => by ring),intervalIntegral.integral_const_mul] at hp''
  have he : k^3*(∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)) =
      ∫ θ in (0 : ℝ)..b, deriv (deriv (deriv f)) θ*Real.sin (k*θ) := by
    linear_combination k^2*hp+k*hp'-hp''
  have hi : |∫ θ in (0 : ℝ)..b, deriv (deriv (deriv f)) θ*Real.sin (k*θ)| ≤ M*b := by
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun θ =>
      deriv (deriv (deriv f)) θ*Real.sin (k*θ)) (a := 0) (b := b) (C := M)
      (fun θ hθ => by
        rw [Real.norm_eq_abs,abs_mul]
        calc
          _ ≤ M*1 := mul_le_mul (hM' θ (by rw [← hU]; exact Set.uIoc_subset_uIcc hθ))
            (Real.abs_sin_le_one _) (abs_nonneg _) hM0
          _ = _ := mul_one _)
    simpa [abs_of_pos hb] using h
  have hbound : k^3*|∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)| ≤ M*b := by
    rw [← abs_of_pos (show 0 < k^3 by positivity),← abs_mul,he]
    exact hi
  apply (le_div_iff₀ (by positivity)).mpr
  have hk' : (j : ℝ)^3 ≤ k^3 := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ k^3*|∫ θ in (0 : ℝ)..b, f θ*Real.cos (k*θ)| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
    _ ≤ M*b := hbound
    _ ≤ _ := by linarith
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
private theorem xuSqrt_kernel_integral (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫ t in Set.Ioi (0 : ℝ), a*Real.cosh t/(a+Real.sinh t^2) ∂volume) =
      Real.sqrt a*(Real.pi/2) := by
  let s := Real.sqrt a; have hs : 0 < s := Real.sqrt_pos.2 ha
  have hs2 : s^2 = a := Real.sq_sqrt ha.le
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => s*Real.arctan (Real.sinh u/s))
      (a*Real.cosh t/(a+Real.sinh t^2)) t := by
    have h := ((Real.hasDerivAt_arctan (Real.sinh t/s)).comp t
      ((Real.hasDerivAt_sinh t).div_const s)).const_mul s
    convert h using 1
    · rfl
    · rw [← hs2]
      field_simp [hs.ne', (show s^2+Real.sinh t^2 ≠ 0 by positivity)] <;> ring
  have hi : IntegrableOn (fun t => a*Real.cosh t/(a+Real.sinh t^2)) (Set.Ioi 0) volume := by
    apply ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul 2).mono'
    · exact (show Measurable (fun t => a*Real.cosh t/(a+Real.sinh t^2)) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (xuSqrt_kernel_bound a t ha ha1 ht.le).1,neg_one_mul]
      exact (xuSqrt_kernel_bound a t ha ha1 ht.le).2
  have ht : Filter.Tendsto (fun t : ℝ => Real.sinh t/s) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr; intro b
    filter_upwards [Filter.eventually_ge_atTop (max 0 (b*s))] with t ht; apply (le_div_iff₀ hs).2
    exact (le_max_right _ _).trans (ht.trans (Real.self_le_sinh_iff.2 ((le_max_left _ _).trans ht)))
  have hlim := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ht).const_mul s
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi hlim
  simpa [s,Real.sinh_zero,Real.arctan_zero] using h
open Polynomial in
private theorem xuReflected_resolvent (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x) (P : ℕ → Polynomial ℝ)
    (hd : ∀ i, (P i).natDegree = i)
    (hO : ∀ i (R : Polynomial ℝ), R.natDegree < i →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*R.eval x*w x ∂volume = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hρ : ∀ i x, x ∈ Set.Ioo (-1 : ℝ) 1 →
      (P i).eval x^2*w x ≤ C/Real.sqrt (1-x^2))
    (t : ℝ) (ht : 0 < t) (i j : ℕ) (hij : i ≤ j) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x/(Real.cosh t+x) ∂volume| ≤
      32*C/t*Real.exp (-t*((j : ℝ)-(i : ℝ))) := by
  let w' := fun x : ℝ => w (-x); let S := fun i => (P i).comp (-X)
  have hw' : Continuous w' := hw.comp continuous_neg
  have hmem (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : -x ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hw0' (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 ≤ w' x := hw0 _ (hmem x hx)
  have hd' (i : ℕ) : (S i).natDegree = i := by simp [S,natDegree_comp,hd]
  have hS (i : ℕ) (x : ℝ) : (S i).eval x = (P i).eval (-x) := by simp [S]
  have hO' (i : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < i) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*R.eval x*w' x ∂volume) = 0 := by
    simp_rw [hS,w']; have h := xuIntegral_reflect (fun x => (P i).eval x*(R.comp (-X)).eval x*w x)
    simp only [eval_comp,eval_neg,eval_X,neg_neg] at h; rw [h]
    simpa only [eval_comp,eval_neg,eval_X] using hO i (R.comp (-X)) (by simpa [natDegree_comp] using hR)
  have hdiag (i : ℕ) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w' x/(Real.cosh t-x) ∂volume) ≤ 16*C/t := by
    apply xuDiagonal_resolvent_of_density _ _ (S i).continuous hw' C hC _ t ht; intro x hx
    rw [hS]; simpa [w',neg_sq] using hρ i (-x) (hmem x hx)
  have h := xuResolvent_offdiag w' hw' hw0' S hd' hO' t (16*C) ht (by positivity) hdiag i j hij
  simp_rw [hS,w'] at h; have he := xuIntegral_reflect (fun x => (P i).eval x*(P j).eval x*w x/(Real.cosh t+x))
  simp only [← sub_eq_add_neg] at he; rw [he] at h
  convert h using 1 <;> ring
private theorem xuSqrt_matrix_entry (g : ℝ → ℝ) (hg : Continuous g)
    (hg0 : (∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume) = 0)
    (C d : ℝ) (hC : 0 ≤ C) (hd : 4 ≤ d)
    (hR : ∀ t : ℝ, 0 < t →
      |∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t-x) ∂volume| ≤ C/t*Real.exp (-t*d))
    (hR' : ∀ t : ℝ, 0 < t →
      |∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t+x) ∂volume| ≤ C/t*Real.exp (-t*d)) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, g x*Real.sqrt (1-x^2) ∂volume| ≤
      32*C/Real.pi/(d-2)^2 := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let f : ℝ → ℝ → ℝ := fun x t => g x*((1-x^2)*Real.cosh t/(1-x^2+Real.sinh t^2))
  have hgi : Integrable g μ := xuIntegral_continuous _ hg
  have hei : Integrable (fun t : ℝ => 2*Real.exp (-t)) ν := (integrableOn_exp_neg_Ioi 0).const_mul 2
  have hfi : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (hgi.norm.mul_prod hei).mono'
    · exact (show Measurable (Function.uncurry f) by dsimp [Function.uncurry,f]; fun_prop).aestronglyMeasurable
    · rw [Measure.ae_prod_iff_ae_ae (by dsimp [Function.uncurry,f]; measurability)]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ha : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)]
      have ha1 : 1-x^2 ≤ 1 := by nlinarith
      have h := xuSqrt_kernel_bound (1-x^2) t ha ha1 ht.le
      change ‖g x*((1-x^2)*Real.cosh t/(1-x^2+Real.sinh t^2))‖ ≤ ‖g x‖*(2*Real.exp (-t))
      rw [norm_mul,Real.norm_eq_abs ((1-x^2)*Real.cosh t/(1-x^2+Real.sinh t^2)),abs_of_nonneg h.1]
      exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)
  have hrep : (∫ t, ∫ x, f x t ∂μ ∂ν) =
      (Real.pi/2)*(∫ x, g x*Real.sqrt (1-x^2) ∂μ) := by
    rw [← integral_integral_swap hfi,← integral_const_mul]; apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have ha : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)]
    have ha1 : 1-x^2 ≤ 1 := by nlinarith
    dsimp [f]; rw [integral_const_mul,xuSqrt_kernel_integral _ ha ha1]
    ring
  have hinner (t : ℝ) (ht : 0 < t) :
      |∫ x, f x t ∂μ| ≤ C*t*Real.exp (-(d-2)*t) := by
    let z := Real.cosh t; let s := Real.sinh t
    have hz : 1 < z := Real.one_lt_cosh.mpr ht.ne'
    have hcs : z^2-s^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hplus : Integrable (fun x => g x/(z+x)) μ := by
      apply IntegrableOn.mono_set _ Set.Ioo_subset_Icc_self
      exact (hg.continuousOn.div (by fun_prop) (fun x hx => by linarith [hx.1])).integrableOn_Icc
    have hminus : Integrable (fun x => g x/(z-x)) μ := xuResolvent_integrable _ hg z hz
    have he : (∫ x, f x t ∂μ) =
        -(s^2/2)*((∫ x, g x/(z-x) ∂μ)+(∫ x, g x/(z+x) ∂μ)) := by
      rw [← integral_add hminus hplus,← integral_const_mul]
      have hgzero : (∫ x, z*g x ∂μ) = 0 := by rw [integral_const_mul,hg0,mul_zero]
      have hsumint : Integrable (fun x => -(s^2/2)*(g x/(z-x)+g x/(z+x))) μ := (hminus.add hplus).const_mul _
      rw [← zero_add (∫ x, -(s^2/2)*(g x/(z-x)+g x/(z+x)) ∂μ),← hgzero,
        ← integral_add (hgi.const_mul z) hsumint]
      apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      have h1 : 0 < z-x := by linarith [hx.2]
      have h2 : 0 < z+x := by linarith [hx.1]
      have h3 : 1-x^2+s^2 = (z-x)*(z+x) := by nlinarith
      change g x*((1-x^2)*z/(1-x^2+s^2)) =
        z*g x+ -(s^2/2)*(g x/(z-x)+g x/(z+x))
      rw [h3]; field_simp [h1.ne',h2.ne']
      ring_nf; nlinarith only [congrArg (fun v : ℝ => g x*z*v) hcs]
    rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ s^2/2)]
    calc
      _ ≤ (s^2/2)*(|∫ x, g x/(z-x) ∂μ|+|∫ x, g x/(z+x) ∂μ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (s^2/2)*(C/t*Real.exp (-t*d)+C/t*Real.exp (-t*d)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hR t ht) (hR' t ht)) (by positivity)
      _ = s^2*(C/t*Real.exp (-t*d)) := by ring
      _ ≤ (t^2*Real.exp (2*t))*(C/t*Real.exp (-t*d)) :=
        mul_le_mul_of_nonneg_right (xuSinh_bound t ht.le) (by positivity)
      _ = _ := by
        rw [show t^2*Real.exp (2*t)*(C/t*Real.exp (-t*d)) =
          (C*t)*(Real.exp (2*t)*Real.exp (-t*d)) by field_simp <;> ring,← Real.exp_add]
        congr 1; ring
  let k := (d-2)/2
  have hk : 0 < k := by dsimp [k]; linarith
  have hm (t : ℝ) (ht : 0 < t) :
      C*t*Real.exp (-(d-2)*t) ≤ C/k*Real.exp (-k*t) := by
    have he := Real.add_one_le_exp (k*t)
    have h : t ≤ Real.exp (k*t)/k := (le_div_iff₀ hk).2 (by nlinarith)
    calc
      _ ≤ C*(Real.exp (k*t)/k)*Real.exp (-(d-2)*t) := by gcongr
      _ = _ := by
        rw [show C*(Real.exp (k*t)/k)*Real.exp (-(d-2)*t) =
          C/k*(Real.exp (k*t)*Real.exp (-(d-2)*t)) by ring,← Real.exp_add]
        congr 2; dsimp [k]
        ring
  have hmajor : Integrable (fun t : ℝ => C/k*Real.exp (-k*t)) ν :=
    (integrableOn_exp_mul_Ioi (a := -k) (neg_lt_zero.mpr hk) 0).const_mul (C/k)
  have hbound : |∫ t, ∫ x, f x t ∂μ ∂ν| ≤ C/k^2 := by
    calc
      _ ≤ ∫ t, |∫ x, f x t ∂μ| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ t, C/k*Real.exp (-k*t) ∂ν := by
        apply integral_mono_ae hfi.integral_prod_right.abs hmajor
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht; exact (hinner t ht).trans (hm t ht)
      _ = _ := by
        rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]; simp
        field_simp
  rw [hrep,abs_mul,abs_of_pos (by positivity : 0 < Real.pi/2)] at hbound
  change _ ≤ _; have hd2 : 0 < d-2 := by linarith
  apply (le_div_iff₀ (by positivity : 0 < (d-2)^2)).2
  have h := (le_div_iff₀ (by positivity : 0 < k^2)).1 hbound
  have he : k^2 = (d-2)^2/4 := by dsimp [k]; ring
  rw [he] at h; apply (le_div_iff₀ Real.pi_pos).2
  nlinarith
private theorem xuCosine_smooth_expansion (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)))
    (h0 : deriv f 0 = 0) (h1 : deriv f (Real.pi/2) = 0) :
    ∃ (a : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ j, |a j| ≤ C/((j : ℝ)+1)^3) ∧ Summable (fun j => |a j|) ∧
      (∀ θ ∈ Set.Icc 0 (Real.pi/2), f θ = ∑' j : ℕ, a j*Real.cos (2*(j : ℝ)*θ)) := by
  obtain ⟨a,C₀,hC₀,ha₀,ha,hs,hexp⟩ := xuCosine_expansion f hf
  obtain ⟨B,hB,hdec⟩ := xuCosine_smooth_coefficient f hf h0 h1; let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  let C := 8*(4/Real.pi)*B+|a 0|+1
  refine ⟨a,C,by dsimp [C]; positivity,?_,hs,hexp⟩
  intro l
  by_cases hl : l=0
  · subst l
    simp only [Nat.cast_zero,zero_add,one_pow,div_one,C]; linarith [show 0 ≤ 8*(4/Real.pi)*B by positivity]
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
      _ ≤ (4/Real.pi)*(B/(l : ℝ)^3) := mul_le_mul_of_nonneg_left hdec' (by positivity)
      _ ≤ 8*(4/Real.pi)*B/((l : ℝ)+1)^3 := by
        have hpos : 0 < (l : ℝ) := by positivity
        have hpow : ((l : ℝ)+1)^3 ≤ 8*(l : ℝ)^3 := by
          calc
            _ ≤ (2*(l : ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
            _ = _ := by ring
        field_simp; nlinarith [mul_nonneg (show 0 ≤ (4/Real.pi)*B by positivity) (sub_nonneg.mpr hpow)]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [C]; linarith [abs_nonneg (a 0)]
  · intro j hj
    simp [hj]
private theorem xuCubic_tail (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j, |a j| ≤ C/((j : ℝ)+1)^3) (hs : Summable (fun j => |a j|)) (n : ℕ) (hn : 1 ≤ n) :
    (∑' j, |a (j+n)|) ≤ C/(n : ℝ)^2 := by
  have hnpos : 0 < (n : ℝ) := by positivity
  have htail := (summable_nat_add_iff n).mpr hs; apply le_of_tendsto htail.hasSum.tendsto_sum_nat
  filter_upwards [] with k
  calc
    _ ≤ ∑ j ∈ Finset.range k, (C/((j : ℝ)+n)^2-C/((j : ℝ)+n+1)^2) := by
      apply Finset.sum_le_sum; intro j hj
      have h := ha (j+n); push_cast at h
      refine h.trans ?_; let x : ℝ := (j : ℝ)+n
      have hx : 0 < x := by dsimp [x]; positivity
      change C/(x+1)^3 ≤ C/x^2-C/(x+1)^2; have hpos : 0 < x+1 := by positivity
      field_simp
      nlinarith [mul_nonneg hC (sq_nonneg x),mul_nonneg hC hx.le,
        mul_nonneg hC (sq_nonneg (x+1))]
    _ = C/(n : ℝ)^2-C/((k : ℝ)+n)^2 := by
      have h := Finset.sum_range_sub' (fun j : ℕ => C/((j : ℝ)+n)^2) k; push_cast at h
      simpa [add_assoc,add_comm,add_left_comm] using h
    _ ≤ _ := sub_le_self _ (by positivity)

open Polynomial in
private theorem xuNormalized_product (w : ℝ → ℝ) (hw : Continuous w)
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

private theorem xuBounded_cross_entry (g F : ℝ → ℝ) (hg : Continuous g) (hF : Continuous F)
    (M : ℝ) (hM : 0 ≤ M) (hF' : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, |F x| ≤ M)
    (hg' : (∫ x in Set.Ioo (-1 : ℝ) 1, |g x| ∂volume) ≤ 1) :
    |∫ x in Set.Ioo (-1 : ℝ) 1, F x*g x ∂volume| ≤ M := by
  calc
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, |F x*g x| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, M*|g x| ∂volume := by
      apply integral_mono_ae (xuIntegral_continuous _ (hF.mul hg).abs)
        (xuIntegral_continuous _ (hg.abs.const_mul M))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; change |F x*g x| ≤ M*|g x|
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF' x hx) (abs_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; nlinarith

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
private theorem xuClassical_normalized (b : ℝ) (hb : b=0 ∨ b = -1)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*(1+b*x) ∂volume = 0) :
    let w := fun x : ℝ => 1+b*x
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let S := fun n => C (1/Real.sqrt (h n))*P n
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x) ∧
    (∀ n, 0 < h n) ∧
    (∀ i j, i ≠ j → (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume) = 0) ∧
    (∀ n, (S n).natDegree = n) ∧
    (∀ n, (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x ∂volume) = 1) ∧
    (∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0) ∧
    (∀ n x, x ∈ Set.Ioo (-1 : ℝ) 1 → (S n).eval x^2*w x ≤ 96/Real.sqrt (1-x^2)) := by
  intro w h S
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hp (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < w x := by
    rcases hb with rfl | rfl
    · simp [w]
    · dsimp [w]
      linarith [hx.2]
  have hh (n : ℕ) : 0 < h n := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (P n) (hP n).monic.ne_zero
    exact xuIntegral_pos _ (((P n).continuous.pow 2).mul hw)
      (fun y hy => mul_nonneg (sq_nonneg _) (hp y hy).le)
      ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (hp x hx)⟩
  have hs (n : ℕ) : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh n)
  have heS (n : ℕ) (x : ℝ) : (S n).eval x = (P n).eval x/Real.sqrt (h n) := by
    simp only [S,eval_mul,eval_C,one_div,div_eq_mul_inv]; ring
  have hS (n : ℕ) : (S n).natDegree = n := by
    dsimp [S]; rw [natDegree_C_mul (one_div_ne_zero (hs n).ne'),(hP n).natDegree_eq]
  have hSo (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume) = 0 := by
    simp_rw [heS]
    rw [show (fun x => (P n).eval x/Real.sqrt (h n)*R.eval x*w x) =
      fun x => (P n).eval x*R.eval x*w x/Real.sqrt (h n) from funext (fun x => by ring),
      integral_div]
    change (∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*(1+b*x) ∂volume)/_ = 0; rw [hO n R hR,zero_div]
  refine ⟨hp,hh,?_,hS,?_,hSo,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · have h := hO j (P i) (by rw [(hP i).natDegree_eq]; exact hij)
      simpa only [w,mul_comm ((P i).eval _)] using h
    · exact hO i (P j) (by rw [(hP j).natDegree_eq]; exact hij)
  · intro n
    simp_rw [heS,div_pow,Real.sq_sqrt (hh n).le]
    rw [show (fun x => (P n).eval x^2/h n*w x) = fun x => (P n).eval x^2*w x/h n from funext (fun x => by ring),
      integral_div]
    exact div_self (hh n).ne'
  · intro i x hx
    rw [heS,div_pow,Real.sq_sqrt (hh i).le]; rw [show (P i).eval x^2/h i*w x = (P i).eval x^2*w x/h i by ring]
    exact xuAffine_classical_density b hb P hP hO i x hx

private theorem xuCross_abs_norm (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (hU : (∫ x in Set.Ioo (-1 : ℝ) 1, u x^2*w x ∂volume) = 1)
    (hV : (∫ x in Set.Ioo (-1 : ℝ) 1, v x^2*w x ∂volume) = 1) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, |u x*v x*w x| ∂volume) ≤ 1 := by
  calc
    _ ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, (u x^2*w x+v x^2*w x)/2 ∂volume := by
      apply integral_mono_ae (xuIntegral_continuous _ (((hu.mul hv).mul hw).abs))
        (xuIntegral_continuous _ (by fun_prop))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h := sq_nonneg (|u x|-|v x|)
      have he : |u x| * |v x| ≤ (u x^2+v x^2)/2 := by
        nlinarith [sq_abs (u x),sq_abs (v x)]
      change |u x*v x*w x| ≤ _; rw [abs_mul,abs_mul,abs_of_nonneg (hw0 x hx)]
      calc
        _ ≤ (u x^2+v x^2)/2*w x := mul_le_mul_of_nonneg_right he (hw0 x hx)
        _ = _ := by ring
    _ = _ := by rw [integral_div,integral_add (xuIntegral_continuous _ (by fun_prop))
      (xuIntegral_continuous _ (by fun_prop)),hU,hV]; norm_num
private theorem xuAngular_log_correction :
    let V := fun x => Real.log (xuWeight 1 x)
    let W := fun θ : ℝ => -Real.log (Real.sinc (Real.pi/2-θ))
    let f := fun θ : ℝ => W θ-deriv W 0*Real.sin θ
    AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)) ∧
    deriv f 0 = 0 ∧ deriv f (Real.pi/2) = 0 ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, V x = f (Real.arccos |x|)+deriv W 0*Real.sqrt (1-x^2)) := by
  intro V W f; have hW : AnalyticOnNhd ℝ W (Set.Icc 0 Real.pi) := xuAngular_profile.1
  have hW' : AnalyticOnNhd ℝ W (Set.Icc 0 (Real.pi/2)) :=
    hW.mono (fun x hx => ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩)
  have hsin : AnalyticOnNhd ℝ Real.sin (Set.Icc 0 (Real.pi/2)) := fun x _ => Real.analyticAt_sin
  have hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)) :=
    hW'.sub (analyticOnNhd_const.mul hsin)
  have hWcenter : deriv W (Real.pi/2) = 0 := by
    have he : ∀ t : ℝ, W (Real.pi/2+t) = W (Real.pi/2-t) := by
      intro t; dsimp [W]
      rw [show Real.pi/2-(Real.pi/2+t) = -t by ring,
        show Real.pi/2-(Real.pi/2-t) = t by ring,Real.sinc_neg]
    have hD := (hW' (Real.pi/2) ⟨by positivity,le_rfl⟩).differentiableAt.hasDerivAt
    have hp : HasDerivAt W (deriv W (Real.pi/2)) (Real.pi/2+(0 : ℝ)) := by simpa using hD
    have hm : HasDerivAt W (deriv W (Real.pi/2)) (Real.pi/2-(0 : ℝ)) := by simpa using hD
    have hP : HasDerivAt (fun t : ℝ => W (Real.pi/2+t)) (deriv W (Real.pi/2)) 0 := by
      simpa [Function.comp_def,id] using hp.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (Real.pi/2))
    have hM : HasDerivAt (fun t : ℝ => W (Real.pi/2-t)) (-deriv W (Real.pi/2)) 0 := by
      simpa [Function.comp_def,id] using hm.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub (Real.pi/2))
    have hh : (fun t : ℝ => W (Real.pi/2+t)) = fun t => W (Real.pi/2-t) := funext he; rw [hh] at hP
    linarith [hP.deriv,hM.deriv]
  have hder (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (Real.pi/2)) :
      deriv f θ = deriv W θ-deriv W 0*Real.cos θ := by
    exact (((hW' θ hθ).differentiableAt.hasDerivAt).sub ((Real.hasDerivAt_sin θ).const_mul (deriv W 0))).deriv
  refine ⟨hf,?_,?_,?_⟩
  · rw [hder 0 ⟨le_rfl,by positivity⟩,Real.cos_zero,mul_one,sub_self]
  · rw [hder (Real.pi/2) ⟨by positivity,le_rfl⟩,hWcenter,Real.cos_pi_div_two,mul_zero,sub_zero]
  · intro x hx
    let θ := Real.arccos |x|
    have hθ : θ ∈ Set.Icc 0 (Real.pi/2) := ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩
    have hθ' : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
    have hcos : Real.cos θ = |x| := Real.cos_arccos (by linarith [abs_nonneg x]) (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
    have hs : Real.sin θ = Real.sqrt (1-x^2) := by
      rw [Real.sin_eq_sqrt_one_sub_cos_sq hθ'.1 hθ'.2,hcos,sq_abs]
    have h := xuAngular_profile.2 1 θ hθ'
    rw [hcos,one_mul,show -Real.log (Real.sinc (Real.pi/2-θ)) = W θ from rfl] at h
    have hv : xuWeight 1 |x| = xuWeight 1 x := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx,xuWeight_even]
    rw [hv] at h; change Real.log (xuWeight 1 x) = W θ-deriv W 0*Real.sin θ+deriv W 0*Real.sqrt (1-x^2)
    rw [h,Real.log_exp,hs]; ring
open Polynomial in
private theorem xuSmooth_profile_entry (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (P : ℕ → Polynomial ℝ) (hd : ∀ i, (P i).natDegree = i)
    (hO : ∀ i (R : Polynomial ℝ), R.natDegree < i →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*R.eval x*w x ∂volume = 0)
    (hN : ∀ i, (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x^2*w x ∂volume) = 1)
    (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)))
    (h0 : deriv f 0 = 0) (h1 : deriv f (Real.pi/2) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ,
      |∫ x in Set.Ioo (-1 : ℝ) 1, f (Real.arccos |x|)*(P i).eval x*(P j).eval x*w x ∂volume| ≤
        C/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
  obtain ⟨a,C,hC,ha,hs,hexp⟩ := xuCosine_smooth_expansion f hf h0 h1
  let T := fun (k : ℕ) => Chebyshev.T ℝ (2*(k : ℤ))
  let G := fun x : ℝ => f (Real.arccos |x|)
  have hT (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : |(T k).eval x| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  have hExp (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : HasSum (fun k => a k*(T k).eval x) (G x) := by
    let θ := Real.arccos |x|
    have hθ : θ ∈ Set.Icc 0 (Real.pi/2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩
    have hcos : Real.cos θ = |x| := Real.cos_arccos (by linarith [abs_nonneg x]) (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
    have he (k : ℕ) : (T k).eval x = Real.cos (2*(k : ℝ)*θ) := by
      have h : (T k).eval x = (T k).eval |x| := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h]
          dsimp [T]; rw [Chebyshev.T_eval_neg,Int.negOnePow_even _ ⟨k,by ring⟩]
          simp
      rw [h,← hcos]; dsimp [T]
      rw [Chebyshev.T_real_cos]; push_cast
      ring_nf
    have h := hexp θ hθ; simp_rw [← he] at h
    change HasSum (fun k => a k*(T k).eval x) (f θ); rw [h]
    exact (Summable.of_norm_bounded hs (fun k => by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hT k x hx))).hasSum
  let D := 16*(C+(∑' k, |a k|)+1)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  have hd' (i j : ℕ) (hij : i ≤ j) :
      |∫ x in Set.Ioo (-1 : ℝ) 1, G x*((P i).eval x*(P j).eval x*w x) ∂volume| ≤
        D/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
    let g := fun x => (P i).eval x*(P j).eval x*w x
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hgN : (∫ x in Set.Ioo (-1 : ℝ) 1, |g x| ∂volume) ≤ 1 := by
      exact xuCross_abs_norm _ _ _ (P i).continuous (P j).continuous hw hw0 (hN i) (hN j)
    let L := fun k => ∫ x in Set.Ioo (-1 : ℝ) 1, (T k).eval x*g x ∂volume
    have hL (k : ℕ) : |L k| ≤ 1 := xuBounded_cross_entry g (T k).eval hg (T k).continuous 1 (by norm_num) (hT k) hgN
    have hL0 (k : ℕ) (hk : 2*k < j-i) : L k = 0 := by
      have ht : (T k).natDegree = 2*k := by
        dsimp [T]; rw [Chebyshev.natDegree_T]
        omega
      have h := hO j (P i*T k) (by
        apply natDegree_mul_le.trans_lt; rw [hd,ht]
        omega)
      dsimp [L,g]; rw [← h]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by simp only [eval_mul]; ring)
    have hsum : HasSum (fun k => a k*L k) (∫ x in Set.Ioo (-1 : ℝ) 1, G x*g x ∂volume) := by
      have h := MeasureTheory.hasSum_integral_of_dominated_convergence
        (F := fun k x => a k*((T k).eval x*g x)) (f := fun x => G x*g x)
        (fun k x => |a k| * |g x|)
        (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        (fun k => (show Continuous (fun x => a k*((T k).eval x*g x)) by fun_prop).aestronglyMeasurable)
        (fun k => by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; rw [Real.norm_eq_abs,abs_mul,abs_mul]
          have h := mul_le_mul_of_nonneg_right (hT k x hx) (abs_nonneg (g x))
          simpa only [one_mul] using mul_le_mul_of_nonneg_left h (abs_nonneg (a k)))
        (Filter.Eventually.of_forall (fun x => hs.mul_right _))
        (by simp_rw [tsum_mul_right]; exact (xuIntegral_continuous _ hg.abs).const_mul _)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            simpa only [mul_assoc] using (hExp x hx).mul_right (g x))
      simpa only [integral_const_mul,L] using h
    have hsa : Summable (fun k => |a k*L k|) := Summable.of_norm_bounded hs (fun k => by
      rw [Real.norm_eq_abs,abs_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hL k))
    rw [← hsum.tsum_eq]
    have hbase : |(∑' k, a k*L k)| ≤ ∑' k, |a k| := by
      calc
        _ ≤ ∑' k, |a k*L k| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => a k*L k) hsa
        _ ≤ _ := hsa.tsum_le_tsum (fun k => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hL k)) hs
    have habs : |(i : ℝ)-(j : ℝ)| = ((j-i : ℕ) : ℝ) := by
      have hr : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      rw [abs_of_nonpos (sub_nonpos.mpr hr),Nat.cast_sub hij]; ring
    rw [habs]
    by_cases hsmall : j-i ≤ 2
    · have hd2 : (1+((j-i : ℕ) : ℝ))^2 ≤ 9 := by
        have hh : ((j-i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hsmall
        nlinarith
      refine hbase.trans ((le_div_iff₀ (by positivity)).2 ?_)
      have hn : 0 ≤ ∑' k, |a k| := tsum_nonneg (fun _ => abs_nonneg _); dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_left hd2 hn]
    · let n := (j-i+1)/2
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hzero : (∑ k ∈ Finset.range n, a k*L k) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [hL0 k (by dsimp [n] at hk; have := Finset.mem_range.mp hk; omega),mul_zero]
      rw [← hsum.summable.sum_add_tsum_nat_add n,hzero,zero_add]
      have htail : Summable (fun k => |a (k+n)|) := (summable_nat_add_iff n).mpr hs
      have htail' : Summable (fun k => |a (k+n)*L (k+n)|) := (summable_nat_add_iff n).mpr hsa
      calc
        _ ≤ ∑' k, |a (k+n)*L (k+n)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => a (k+n)*L (k+n)) htail'
        _ ≤ ∑' k, |a (k+n)| := htail'.tsum_le_tsum (fun k => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hL _)) htail
        _ ≤ C/(n : ℝ)^2 := xuCubic_tail a C hC.le ha hs n hn
        _ ≤ _ := by
          have hn' : j-i+1 ≤ 4*n := by dsimp [n]; omega
          have hn'' : 1+((j-i : ℕ) : ℝ) ≤ 4*(n : ℝ) := by exact_mod_cast (show 1+(j-i) ≤ 4*n by omega)
          have hp : (1+((j-i : ℕ) : ℝ))^2 ≤ 16*(n : ℝ)^2 := by nlinarith
          have hn0 : 0 ≤ ∑' k, |a k| := tsum_nonneg (fun _ => abs_nonneg _)
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          dsimp [D]; nlinarith [mul_le_mul_of_nonneg_left hp hC.le, mul_nonneg hn0 (sq_nonneg (n : ℝ))]
  intro i j; rcases le_total i j with hij | hij
  · convert hd' i j hij using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  · rw [abs_sub_comm (i : ℝ) (j : ℝ)]
    convert hd' j i hij using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
open Polynomial in
private theorem xuSqrt_profile_entry (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (P : ℕ → Polynomial ℝ) (hd : ∀ i, (P i).natDegree = i)
    (hO : ∀ i (R : Polynomial ℝ), R.natDegree < i →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*R.eval x*w x ∂volume = 0)
    (hN : ∀ i, (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x^2*w x ∂volume) = 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hρ : ∀ i x, x ∈ Set.Ioo (-1 : ℝ) 1 → (P i).eval x^2*w x ≤ C/Real.sqrt (1-x^2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ i j : ℕ,
      |∫ x in Set.Ioo (-1 : ℝ) 1, Real.sqrt (1-x^2)*(P i).eval x*(P j).eval x*w x ∂volume| ≤
        D/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
  let D := 16+288*(32*C)/Real.pi
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  have hordered (i j : ℕ) (hij : i ≤ j) :
      |∫ x in Set.Ioo (-1 : ℝ) 1, Real.sqrt (1-x^2)*((P i).eval x*(P j).eval x*w x) ∂volume| ≤
        D/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
    let g := fun x => (P i).eval x*(P j).eval x*w x
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hgN := xuCross_abs_norm (P i).eval (P j).eval w (P i).continuous (P j).continuous hw hw0 (hN i) (hN j)
    have hr : (i : ℝ) ≤ j := by exact_mod_cast hij
    let d := (j : ℝ)-(i : ℝ); have hd0 : 0 ≤ d := sub_nonneg.mpr hr
    rw [abs_of_nonpos (sub_nonpos.mpr hr),neg_sub]
    by_cases hs : j-i < 4
    · have hsmall : d ≤ 3 := by
        dsimp [d]; rw [← Nat.cast_sub hij]
        exact_mod_cast (show j-i ≤ 3 by omega)
      have h := xuBounded_cross_entry g (fun x => Real.sqrt (1-x^2)) hg (by fun_prop)
        1 (by norm_num) (fun x hx => by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (Real.sqrt_le_sqrt (by nlinarith : 1-x^2 ≤ 1)).trans (by simp)) hgN
      refine h.trans ((le_div_iff₀ (by positivity)).2 ?_)
      have hpow : (1+d)^2 ≤ 16 := by nlinarith
      dsimp [D]; linarith [show 0 ≤ 288*(32*C)/Real.pi by positivity]
    · have hd4 : 4 ≤ d := by
        dsimp [d]; rw [← Nat.cast_sub hij]
        exact_mod_cast (show 4 ≤ j-i by omega)
      have hg0 : (∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume) = 0 := by
        have h := hO j (P i) (by rw [hd]; omega)
        simpa only [g,mul_comm ((P i).eval _)] using h
      have hR (t : ℝ) (ht : 0 < t) :
          |∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t-x) ∂volume| ≤ 32*C/t*Real.exp (-t*d) := by
        have hdiag (l : ℕ) := xuDiagonal_resolvent_of_density (P l).eval w (P l).continuous hw C hC (hρ l) t ht
        have h := xuResolvent_offdiag w hw hw0 P hd hO t (16*C) ht (by positivity) hdiag i j hij
        convert h using 1 <;> dsimp [g,d] <;> ring
      have hR' (t : ℝ) (ht : 0 < t) :=
        xuReflected_resolvent w hw hw0 P hd hO C hC hρ t ht i j hij
      have h := xuSqrt_matrix_entry g hg hg0 (32*C) d (by positivity) hd4 hR hR'
      have he : (∫ x in Set.Ioo (-1 : ℝ) 1, Real.sqrt (1-x^2)*g x ∂volume) =
          ∫ x in Set.Ioo (-1 : ℝ) 1, g x*Real.sqrt (1-x^2) ∂volume := by
        apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
      rw [he]; refine h.trans ?_
      have hd2 : 0 < d-2 := by linarith
      have hpow : (1+d)^2 ≤ 9*(d-2)^2 := by nlinarith
      change 32*(32*C)/Real.pi/(d-2)^2 ≤ D/(1+d)^2; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      dsimp [D]; have ha := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 32*(32*C)/Real.pi by positivity)
      refine ha.trans ?_; rw [show 32*(32*C)/Real.pi*(9*(d-2)^2) = (288*(32*C)/Real.pi)*(d-2)^2 by ring]
      gcongr
      linarith
  intro i j; rcases le_total i j with hij | hij
  · convert hordered i j hij using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  · rw [abs_sub_comm (i : ℝ) (j : ℝ)]
    convert hordered j i hij using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
open Polynomial in
private theorem xuFrozen_log_decay (b : ℝ) (hb : b=0 ∨ b = -1)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*(1+b*x) ∂volume = 0) :
    let w := fun x : ℝ => 1+b*x; let V := fun x => Real.log (xuWeight 1 x)
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let S := fun n => C (1/Real.sqrt (h n))*P n
    ∃ D : ℝ, 0 < D ∧ ∀ i j : ℕ,
      |∫ x in Set.Ioo (-1 : ℝ) 1, V x*(S i).eval x*(S j).eval x*w x ∂volume| ≤
        D/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
  intro w V h S; obtain ⟨hp,hh,horth,hd,hN,hSo,hρ⟩ := xuClassical_normalized b hb P hP hO
  have hw : Continuous w := by dsimp [w]; fun_prop
  let W := fun θ : ℝ => -Real.log (Real.sinc (Real.pi/2-θ))
  let f := fun θ : ℝ => W θ-deriv W 0*Real.sin θ
  obtain ⟨hf,h0,h1,hrep⟩ := xuAngular_log_correction
  have hf' : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)) := hf
  obtain ⟨A,hA,hA'⟩ := xuSmooth_profile_entry w hw (fun x hx => (hp x hx).le) S hd hSo hN f hf' h0 h1
  obtain ⟨B,hB,hB'⟩ := xuSqrt_profile_entry w hw (fun x hx => (hp x hx).le) S hd hSo hN 96 (by norm_num) hρ
  refine ⟨A+|deriv W 0| *B,by positivity,?_⟩
  intro i j; let g := fun x => (S i).eval x*(S j).eval x*w x
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfc : Continuous (fun x : ℝ => f (Real.arccos |x|)) :=
    hf'.continuousOn.comp_continuous (by fun_prop)
      (fun x => ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩)
  have he : (∫ x in Set.Ioo (-1 : ℝ) 1, V x*(S i).eval x*(S j).eval x*w x ∂volume) =
      (∫ x in Set.Ioo (-1 : ℝ) 1, f (Real.arccos |x|)*(S i).eval x*(S j).eval x*w x ∂volume) +
      deriv W 0*(∫ x in Set.Ioo (-1 : ℝ) 1, Real.sqrt (1-x^2)*(S i).eval x*(S j).eval x*w x ∂volume) := by
    have hi : IntegrableOn (fun x => f (Real.arccos |x|)*(S i).eval x*(S j).eval x*w x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegral_continuous _ (((hfc.mul (S i).continuous).mul (S j).continuous).mul hw)
    have hs : IntegrableOn (fun x => deriv W 0*(Real.sqrt (1-x^2)*(S i).eval x*(S j).eval x*w x)) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegral_continuous _ (by fun_prop)
    rw [← integral_const_mul,← integral_add hi hs]; apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; have h := hrep x hx
    change V x = f (Real.arccos |x|)+deriv W 0*Real.sqrt (1-x^2) at h; rw [h]
    ring
  rw [he]
  calc
    _ ≤ |∫ x in Set.Ioo (-1 : ℝ) 1, f (Real.arccos |x|)*(S i).eval x*(S j).eval x*w x ∂volume| +
        |deriv W 0| *|∫ x in Set.Ioo (-1 : ℝ) 1, Real.sqrt (1-x^2)*(S i).eval x*(S j).eval x*w x ∂volume| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ A/(1+|(i : ℝ)-(j : ℝ)|)^2+|deriv W 0| *(B/(1+|(i : ℝ)-(j : ℝ)|)^2) :=
      add_le_add (hA' i j) (mul_le_mul_of_nonneg_left (hB' i j) (abs_nonneg _))
    _ = _ := by ring
open Polynomial in
private theorem xuFrozen_exp_decay (w : ℝ → ℝ) (hw : Continuous w)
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
    have hg : Continuous g := by dsimp [g]; fun_prop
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
        (fun n => (show Continuous (fun x => a n*(V x^(n+r)*g x)) by fun_prop).aestronglyMeasurable)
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
          exact (xuIntegral_continuous _ hg.abs).const_mul (B^r) |>.const_mul _)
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
private theorem xuAffine_frozen_profiles (b : ℝ) (hb : b=0 ∨ b = -1)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(1+b*x)*xuWeight q x ∂volume = 0)
    (q₀ : ℝ) (hq₀ : 0 < q₀) :
    let w := fun q x => (1+b*x)*xuWeight q x; let V := fun x => Real.log (xuWeight 1 x)
    let h := fun q n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x^2*w q x ∂volume
    let S := fun q n => C (1/Real.sqrt (h q n))*P q n
    ∃ D : ℝ, 0 < D ∧
      (∀ q i j, |q| ≤ q₀ →
        |∫ x in Set.Ioo (-1 : ℝ) 1, (S 0 i).eval x*(S 0 j).eval x*w q x ∂volume| ≤
          D/(1+|(i : ℝ)-(j : ℝ)|)^2) ∧
      (∀ q i j, |q| ≤ q₀ →
        |∫ x in Set.Ioo (-1 : ℝ) 1, (S 0 i).eval x*(S 0 j).eval x*(V x*w q x) ∂volume| ≤
          D/(1+|(i : ℝ)-(j : ℝ)|)^2) := by
  intro w V h S; let w₀ := fun x : ℝ => 1+b*x
  have hw₀ : Continuous w₀ := by dsimp [w₀]; fun_prop
  have hO₀ (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P 0 n).eval x*R.eval x*(1+b*x) ∂volume) = 0 := by
    simpa only [xuWeight_zero,mul_one] using hO 0 n R hR
  obtain ⟨hp,hh,hort,hd,hN,hSo,hρ⟩ := xuClassical_normalized b hb (P 0) (hP 0) hO₀
  have hV : Continuous V := (xuWeight_continuous 1).log (fun x => (xuWeight_pos 1 x).ne')
  obtain ⟨D,hD,hG,hK⟩ := xuFrozen_exp_decay w₀ hw₀ (fun x hx => (hp x hx).le)
    (P 0) (hP 0) hort hh V hV q₀ hq₀.le (xuFrozen_log_decay b hb (P 0) (hP 0) hO₀)
  let S₀ := fun n => C (1/Real.sqrt (∫ x in Set.Ioo (-1 : ℝ) 1, (P 0 n).eval x^2*w₀ x ∂volume))*P 0 n
  have hS (n : ℕ) : S 0 n = S₀ n := by
    dsimp [S,S₀,h,w,w₀]; simp only [xuWeight_zero,mul_one]
  have hW (q x : ℝ) : w q x = w₀ x*Real.exp (q*V x) := by
    by_cases hx : x=0
    · subst x
      simp [w,w₀,V,xuWeight]
    · simp [w,w₀,V,xuWeight,hx]
  refine ⟨D,hD,?_,?_⟩
  · intro q i j hq
    simp_rw [hS,hW]; have h := hG q i j hq
    change |∫ x in Set.Ioo (-1 : ℝ) 1, Real.exp (q*V x)*(S₀ i).eval x*(S₀ j).eval x*w₀ x ∂volume| ≤ _ at h
    convert h using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  · intro q i j hq
    simp_rw [hS,hW]; have h := hK q i j hq
    change |∫ x in Set.Ioo (-1 : ℝ) 1, (V x*Real.exp (q*V x))*(S₀ i).eval x*(S₀ j).eval x*w₀ x ∂volume| ≤ _ at h
    convert h using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
private theorem xuClassical_coefficient_bounds (e : ℝ) (he : e=0 ∨ e=1) (n : ℕ) :
    let r := (n : ℝ)+1
    let u := if e=0 then r^2/((2*r-1)*(2*r+1)) else r*(r+1)/(2*r+1)^2
    let v := if e=0 then (0 : ℝ) else -1/((2*r+1)*(2*r+3))
    let u' := if e=0 then (r+1)^2/((2*r+1)*(2*r+3)) else (r+1)*(r+2)/(2*r+3)^2
    let v' := if e=0 then (0 : ℝ) else -1/((2*r+3)*(2*r+5))
    1/3 ≤ Real.sqrt u ∧ Real.sqrt u ≤ 1 ∧
    |Real.sqrt u-1/2| ≤ 1/r^2 ∧ |v| ≤ 1/r^2 ∧
    |Real.sqrt u'-Real.sqrt u| ≤ 2/r^3 ∧ |v'-v| ≤ 2/r^3 := by
  intro r u v u' v'
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr0 : 0 < r := by linarith
  have h1 : 0 < 2*r-1 := by linarith
  have h1' : -1+2*r ≠ 0 := by linarith
  have h2 : 0 < 2*r+1 := by positivity
  have h3 : 0 < 2*r+3 := by positivity
  have h5 : 0 < 2*r+5 := by positivity
  have hu : 1/9 ≤ u ∧ u ≤ 1 := by
    rcases he with rfl | rfl
    · dsimp [u]
      simp only [ite_true]; constructor
      · apply (le_div_iff₀ (by positivity)).2
        nlinarith
      · apply (div_le_iff₀ (by positivity)).2
        nlinarith
    · dsimp [u]
      norm_num; constructor
      · apply (le_div_iff₀ (by positivity)).2
        nlinarith
      · apply (div_le_iff₀ (by positivity)).2
        nlinarith
  have hu' : 1/9 ≤ u' ∧ u' ≤ 1 := by
    rcases he with rfl | rfl
    · dsimp [u']
      simp only [ite_true]; constructor
      · apply (le_div_iff₀ (by positivity)).2
        nlinarith
      · apply (div_le_iff₀ (by positivity)).2
        nlinarith
    · dsimp [u']
      norm_num; constructor
      · apply (le_div_iff₀ (by positivity)).2
        nlinarith
      · apply (div_le_iff₀ (by positivity)).2
        nlinarith
  have hs : 1/3 ≤ Real.sqrt u := by
    have h := Real.sqrt_le_sqrt hu.1; norm_num at h
    exact h
  have hs' : 1/3 ≤ Real.sqrt u' := by
    have h := Real.sqrt_le_sqrt hu'.1; norm_num at h
    exact h
  have hs2 := Real.sq_sqrt (show 0 ≤ u by linarith [hu.1])
  have hs2' := Real.sq_sqrt (show 0 ≤ u' by linarith [hu'.1])
  have huerr : |u-1/4| ≤ 1/(2*r^2) := by
    rcases he with rfl | rfl
    · have he : u-1/4 = 1/(4*((2*r-1)*(2*r+1))) := by
        dsimp [u]; simp only [ite_true]
        field_simp [h1.ne',h2.ne']; ring_nf
        have hh : (-1+2*r)*(-1+2*r)⁻¹ = 1 := mul_inv_cancel₀ h1'
        linear_combination (2*r+1)*hh
      rw [he,abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    · have he : u-1/4 = -1/(4*(2*r+1)^2) := by
        dsimp [u]; norm_num
        field_simp [h1.ne',h1',h2.ne',h3.ne',h5.ne'] <;> ring_nf <;> field_simp [h1'] <;> ring
      rw [he,neg_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/(4*(2*r+1)^2))]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
  have hudiff : |u'-u| ≤ 1/r^3 := by
    rcases he with rfl | rfl
    · have he : u'-u = -(2*r+1)/( ((2*r-1)*(2*r+1))*((2*r+1)*(2*r+3))) := by
        dsimp [u,u']; simp only [ite_true]
        field_simp [h1.ne',h2.ne',h3.ne']; ring_nf
        have hh : (-1+2*r)*(-1+2*r)⁻¹ = 1 := mul_inv_cancel₀ h1'
        linear_combination -(r+1)^2*hh
      rw [he,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*r+1),abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hr' : 0 ≤ r-1 := by linarith
      nlinarith [mul_nonneg hr' (by positivity : 0 ≤ r^3),mul_nonneg hr' (sq_nonneg r),mul_nonneg hr' hr0.le,
        mul_nonneg (sq_nonneg r) (sq_nonneg r)]
    · have he : u'-u = (2*r+2)/((2*r+1)^2*(2*r+3)^2) := by
        dsimp [u,u']; norm_num
        field_simp [h1.ne',h1',h2.ne',h3.ne',h5.ne'] <;> ring_nf <;> field_simp [h1'] <;> ring
      rw [he,abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [sq_nonneg r,mul_nonneg hr0.le (sq_nonneg r)]
  refine ⟨hs,by simpa using Real.sqrt_le_sqrt hu.2,?_,?_,?_,?_⟩
  · have he : |u-1/4| = |Real.sqrt u-1/2| *(Real.sqrt u+1/2) := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt u+1/2),← abs_mul]
      congr 1; nlinarith
    rw [he] at huerr; apply (le_of_mul_le_mul_right ?_ (show 0 < (1 : ℝ)/2 by norm_num))
    calc
      _ ≤ |Real.sqrt u-1/2| *(Real.sqrt u+1/2) := by gcongr <;> linarith [Real.sqrt_nonneg u]
      _ ≤ _ := huerr.trans (by ring_nf; rfl)
  · rcases he with rfl | rfl
    · simp [v] <;> positivity
    · have hv : v = -(1/((2*r+1)*(2*r+3))) := by dsimp [v]; norm_num only [one_ne_zero,ite_false,neg_div]
      rw [hv,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/((2*r+1)*(2*r+3)))]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
  · have he : |u'-u| = |Real.sqrt u'-Real.sqrt u| *(Real.sqrt u'+Real.sqrt u) := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt u'+Real.sqrt u),← abs_mul]
      congr 1; nlinarith
    rw [he] at hudiff; apply (le_of_mul_le_mul_right ?_ (show 0 < (1 : ℝ)/2 by norm_num))
    calc
      _ ≤ |Real.sqrt u'-Real.sqrt u| *(Real.sqrt u'+Real.sqrt u) := by gcongr <;> linarith
      _ ≤ _ := hudiff.trans (by ring_nf; exact le_rfl)
  · rcases he with rfl | rfl
    · simp [v,v'] <;> positivity
    · have he : v'-v = 4/((2*r+1)*(2*r+3)*(2*r+5)) := by
        dsimp [v,v']; norm_num
        field_simp [h1.ne',h1',h2.ne',h3.ne',h5.ne'] <;> ring_nf <;> field_simp [h1'] <;> ring
      rw [he,abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg hr0.le (sq_nonneg r)]
open Polynomial in
private theorem xuClassical_normalized_recurrence (b : ℝ) (hb : b=0 ∨ b = -1)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*(1+b*x) ∂volume = 0) :
    let w := fun x : ℝ => 1+b*x
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let S := fun n => C (1/Real.sqrt (h n))*P n
    let u := fun n : ℕ => if b=0 then ((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3))
      else ((n : ℝ)+1)*((n : ℝ)+2)/(2*(n : ℝ)+3)^2
    let v := fun n : ℕ => if b=0 then (0 : ℝ) else -1/((2*(n : ℝ)+3)*(2*(n : ℝ)+5))
    ∀ n x, x*(S (n+1)).eval x =
      Real.sqrt (u n)*(S n).eval x+v n*(S (n+1)).eval x+Real.sqrt (u (n+1))*(S (n+2)).eval x := by
  intro w h S u v; obtain ⟨hp,hh,horth,hd,hN,hSo,hρ⟩ := xuClassical_normalized b hb P hP hO
  have heS (n : ℕ) (x : ℝ) : (S n).eval x = (P n).eval x/Real.sqrt (h n) := by
    simp only [S,eval_mul,eval_C,one_div,div_eq_mul_inv]; ring
  have hratio (n : ℕ) : h (n+1) = u n*h n := by
    rcases hb with rfl | rfl
    · have hQ (k : ℕ) : xuMonicOrthogonal 0 k (P k) := by
        refine ⟨(hP k).monic,(hP k).natDegree_eq,?_⟩; intro l hl
        refine ⟨xuIntegral_continuous _ (((P k).continuous.mul (continuous_id.pow l)).mul (xuWeight_continuous 0)),?_⟩
        simpa only [eval_pow,eval_X,zero_mul,add_zero,mul_one,xuWeight_zero] using hO k (X^l) (by simpa using hl)
      simpa only [h,w,u,ite_true,zero_mul,add_zero,mul_one] using xuLegendre_norm_ratio (hQ n) (hQ (n+1)) (hQ (n+2))
    · choose Q hQ using xuOrthogonal_exists
      have hJac := xuJacobi_norm_ratio (Q 0) P (hQ 0) hP
        (fun n R hR => by simpa only [neg_one_mul,← sub_eq_add_neg] using hO n R hR) n
      simpa only [h,w,u,neg_one_mul,← sub_eq_add_neg,neg_eq_zero,one_ne_zero,ite_false] using hJac
  have hrec (n : ℕ) : X*P (n+1) = P (n+2)+C (v n)*P (n+1)+C (u n)*P n := by
    rcases hb with rfl | rfl
    · have hQ (k : ℕ) : xuMonicOrthogonal 0 k (P k) := by
        refine ⟨(hP k).monic,(hP k).natDegree_eq,?_⟩; intro l hl
        refine ⟨xuIntegral_continuous _ (((P k).continuous.mul (continuous_id.pow l)).mul (xuWeight_continuous 0)),?_⟩
        simpa only [eval_pow,eval_X,zero_mul,add_zero,mul_one,xuWeight_zero] using hO k (X^l) (by simpa using hl)
      simpa [u,v] using xuLegendre_three_term (hQ n) (hQ (n+1)) (hQ (n+2))
    · choose Q hQ using xuOrthogonal_exists
      simpa only [u,v,neg_eq_zero,one_ne_zero,ite_false] using xuJacobi_three_term (Q 0) P (hQ 0) hP
        (fun n R hR => by simpa only [neg_one_mul,← sub_eq_add_neg] using hO n R hR) n
  have hu (n : ℕ) : 0 < u n := by
    have hpos : 0 < h (n+1) := hh (n+1); rw [hratio] at hpos
    exact pos_of_mul_pos_left hpos (hh n).le
  have hs (n : ℕ) : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh n)
  have hr (n : ℕ) : Real.sqrt (h (n+1)) = Real.sqrt (u n)*Real.sqrt (h n) := by
    rw [hratio,Real.sqrt_mul (hu n).le]
  intro n x; have h := congrArg (eval x) (hrec n)
  simp only [eval_mul,eval_X,eval_add,eval_C] at h; simp_rw [heS]
  rw [hr (n+1),hr n]; have hsu := Real.sqrt_pos.2 (hu n)
  have hsu' := Real.sqrt_pos.2 (hu (n+1)); field_simp [hsu.ne',hsu'.ne',(hs n).ne']
  rw [Real.sq_sqrt (hu n).le]; linarith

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
open Polynomial in
private theorem xuResolvent_recurrence (w : ℝ → ℝ) (hw : Continuous w)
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
      xuResolvent_integrable _ (by fun_prop) z hz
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
private theorem xuLocal_resolvent_shift (R : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (z t C : ℝ) (ht : 0 < t) (hC : 0 ≤ C)
    (hz : |z-1| ≤ 2*t^2)
    (ha : ∀ n, |a n-1/2| ≤ 1/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ 1/((n : ℝ)+1)^2)
    (hR : ∀ i j, |R i j| ≤ C/t*Real.exp (-t*|(i : ℝ)-(j : ℝ)|))
    (hsym : ∀ i j, R i j = R j i)
    (hrec : ∀ n j, z*R (n+1) j-a n*R n j-b n*R (n+1) j-a (n+1)*R (n+2) j =
      if n+1=j then 1 else 0) (i j : ℕ) (hij : i ≤ j) :
    |R (i+1) (j+1)-R i j| ≤ 100*(t+1/((i : ℝ)+1))*(C/t*Real.exp (-t*((j : ℝ)-(i : ℝ)))) := by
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
        2*M/(L : ℝ)+(L : ℝ)*(28*η^2*M) ≤ 50*η*M := by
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
      have hhigh : (L : ℝ)*(28*η^2*M) ≤ 14*η*M := by
        nlinarith [mul_le_mul_of_nonneg_right hLη₂ (show 0 ≤ 28*η*M by positivity)]
      nlinarith [mul_nonneg hη.le hM]
    have hcoef (n : ℕ) (hn : i-N ≤ n) :
        |a n-1/2| ≤ 4*η^2 ∧ |b n| ≤ 4*η^2 := by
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
      exact ⟨(ha n).trans hs,(hb n).trans hs⟩
    have hz' : |z-1| ≤ 2*η^2 := by
      have htη : t ≤ η := by dsimp [η]; linarith [show 0 ≤ 1/m by positivity]
      exact hz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htη 2) (by norm_num))
    have hsec (n l : ℕ) (hn : i-N ≤ n) (hnl : n+1 ≠ l)
        (h0 : |R n l| ≤ M) (h1 : |R (n+1) l| ≤ M) (h2 : |R (n+2) l| ≤ M) :
        |(R (n+2) l-R (n+1) l)-(R (n+1) l-R n l)| ≤ 28*η^2*M := by
      have hr := hrec n l; rw [if_neg hnl] at hr
      have he := xuRecurrence_second_difference (a n) (a (n+1)) (b n) z (R n l) (R (n+1) l) (R (n+2) l)
        (4*η^2) (2*η^2) M (by positivity) (by positivity) hM (hcoef n hn).1
        (hcoef (n+1) (by omega)).1 (hcoef n hn).2 hz' h0 h1 h2 (by linarith)
      convert he using 1 <;> ring_nf
    let y := fun k : ℕ => R (i-N+k) (j+1)
    have hy (k : ℕ) (hk : k ≤ N+1) : |y k| ≤ M := hM' _ _ (by omega) (by omega)
    have hyd (k : ℕ) (hk : k+1 < N+1) :
        |(y (k+2)-y (k+1))-(y (k+1)-y k)| ≤ 28*η^2*M := by
      have h := hsec (i-N+k) (j+1) (by omega) (by omega) (hy k (by omega))
        (hy (k+1) (by omega)) (hy (k+2) (by omega))
      simpa only [y,Nat.add_assoc] using h
    have hleft := (xuDiscrete_increment_average y (N+1) (by omega) M (28*η^2*M) hM (by positivity) hy hyd N (by omega)).trans
      (hNe (N+1) (Or.inr rfl))
    have hleft' : |R (i+1) (j+1)-R i (j+1)| ≤ 50*η*M := by
      simpa only [y,show i-N+(N+1)=i+1 by omega,show i-N+N=i by omega] using hleft
    let y' := fun k : ℕ => R (j+k) i
    have hy' (k : ℕ) (hk : k ≤ N) : |y' k| ≤ M := by
      dsimp [y']; rw [hsym]
      exact hM' _ _ (by omega) (by omega)
    have hyd' (k : ℕ) (hk : k+1 < N) :
        |(y' (k+2)-y' (k+1))-(y' (k+1)-y' k)| ≤ 28*η^2*M := by
      have h := hsec (j+k) i (by omega) (by omega) (hy' k (by omega))
        (hy' (k+1) (by omega)) (hy' (k+2) (by omega))
      simpa only [y',Nat.add_assoc] using h
    have hright := (xuDiscrete_increment_average y' N (by omega) M (28*η^2*M) hM (by positivity) hy' hyd' 0 (by omega)).trans
      (hNe N (Or.inl rfl))
    have hright' : |R i (j+1)-R i j| ≤ 50*η*M := by
      simpa only [y',zero_add,Nat.add_zero,hsym (j+1) i,hsym j i] using hright
    change _ ≤ 100*η*M
    calc
      _ ≤ |R (i+1) (j+1)-R i (j+1)|+|R i (j+1)-R i j| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · have hη' : 1/8 ≤ η := by linarith
    change _ ≤ 100*η*M
    calc
      _ ≤ |R (i+1) (j+1)|+|R i j| := abs_sub _ _
      _ ≤ M+M := add_le_add (hM' _ _ (by omega) (by omega)) (hM' _ _ le_rfl hij)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hη' hM]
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

private theorem xuTruncated_sqrt_matrix (g : ℝ → ℝ) (hg : Continuous g)
    (hg0 : (∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume) = 0) :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
      g x*(Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))) ∂volume) =
    ∫ t in Set.Ioo (0 : ℝ) 1, -(Real.sinh t^2/2)*
      ((∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t-x) ∂volume)+
       (∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t+x) ∂volume)) ∂volume := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  let ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let f : ℝ → ℝ → ℝ := fun x t => g x*((1-x^2)*Real.cosh t/(1-x^2+Real.sinh t^2))
  have hgi : Integrable g μ := xuIntegral_continuous _ hg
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
    apply IntegrableOn.mono_set _ Set.Ioo_subset_Icc_self
    exact (hg.continuousOn.div (by fun_prop) (fun x hx => by linarith [hx.1])).integrableOn_Icc
  have hminus : Integrable (fun x => g x/(z-x)) μ := xuResolvent_integrable _ hg z hz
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
private theorem xuOrthogonal_expansion (w : ℝ → ℝ) (hw : Continuous w)
    (S : ℕ → Polynomial ℝ) (hS : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (R : Polynomial ℝ) (N : ℕ) (hR : R.natDegree ≤ N) :
    R = ∑ l ∈ Finset.range (N+1), C (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*(S l).eval x*w x ∂volume)*S l := by
  classical
  obtain ⟨c,hc⟩ := xuFinite_polynomial_expansion S hS N R hR
  have he (l : Fin (N+1)) : (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*(S l).eval x*w x ∂volume) = c l := by
    rw [hc]; simp only [eval_finsetSum,eval_mul,eval_C]
    simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ (fun k _ => xuIntegral_continuous _ (by fun_prop))]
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

private theorem xuTail_resolvent_shift (R : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (t C : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 < C)
    (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, |a n-1/2| ≤ 1/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ 1/((n : ℝ)+1)^2)
    (had : ∀ n, |a (n+1)-a n| ≤ 2/((n : ℝ)+1)^3)
    (hbd : ∀ n, |b (n+1)-b n| ≤ 2/((n : ℝ)+1)^3)
    (hR : ∀ i j, |R i j| ≤ C/t*Real.exp (-t*|(i : ℝ)-(j : ℝ)|))
    (hsym : ∀ i j, R i j = R j i)
    (hrec : ∀ n j, Real.cosh t*R (n+1) j-a n*R n j-b n*R (n+1) j-a (n+1)*R (n+2) j =
      if n+1=j then 1 else 0) (i j : ℕ) (hij : i ≤ j)
    (hi : 2 ≤ i) (hlarge : 16 ≤ ((i : ℝ)+1)*t) :
    |R (i+1) (j+1)-R i j| ≤ 1000000*C/(((i : ℝ)+1)*t)^3 := by
  let m := (i : ℝ)+1; let L := i/2
  let z := Real.cosh t; let D := fun n => R (n+1) (j+1)-R n j
  let A := 200*C/(m*t)^3; let B := 200*C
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
  have ht2 : 256/m^2 ≤ t^2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (16 : ℝ)) hlarge 2
    rw [mul_pow] at h; apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have ht4 : 4/m^2 ≤ t^2/64 := by
    rw [show 4/m^2 = (256/m^2)/64 by ring]
    exact div_le_div_of_nonneg_right ht2 (by norm_num)
  have hcoeff (n : ℕ) (hn : L ≤ n) : 1/((n : ℝ)+1)^2 ≤ 4/m^2 ∧ 2/((n : ℝ)+1)^3 ≤ 16/m^3 := by
    have h := hL n hn; have h2 : m^2 ≤ 4*((n : ℝ)+1)^2 := by nlinarith
    have h3 : m^3 ≤ 8*((n : ℝ)+1)^3 := by
      have hm' : m ≤ 2*((n : ℝ)+1) := by linarith
      have he := pow_le_pow_left₀ hm.le hm' 3; nlinarith
    constructor
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa only [one_mul] using h2
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith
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
    have he₁ := mul_le_mul_of_nonneg_left hep (by positivity : 0 ≤ 4/m^2)
    have he₂ := mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ 4/m^2)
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
      |z*D (n+1)-a (n+1)*D n-b (n+1)*D (n+1)-a (n+2)*D (n+2)| ≤ 48*C/(m^3*t) := by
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
      _ ≤ (16/m^3)*(C/t)+(16/m^3)*(C/t)+(16/m^3)*(C/t) := by
        simp_rw [abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul ((had n).trans (hcoeff n hn).2) (hR0 n j) (abs_nonneg _) (by positivity))
          (mul_le_mul ((hbd n).trans (hcoeff n hn).2) (hR0 (n+1) j) (abs_nonneg _) (by positivity)))
          (mul_le_mul ((had (n+1)).trans (hcoeff (n+1) (by omega)).2) (hR0 (n+2) j) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hv (n : ℕ) (hn : L ≤ n) :
      48*C/(m^3*t) ≤ z*v (n+1)-a (n+1)*v n-b (n+1)*v (n+1)-a (n+2)*v (n+2) := by
    have he : z*v (n+1)-a (n+1)*v n-b (n+1)*v (n+1)-a (n+2)*v (n+2) =
      (z-b (n+1)-a (n+1)-a (n+2))*A +
      B*(z*E (n+1)-a (n+1)*E n-b (n+1)*E (n+1)-a (n+2)*E (n+2)) := by
        try dsimp [v]; ring
    rw [he]
    calc
      _ ≤ (t^2/4)*A := by
        try dsimp [A]
        field_simp; nlinarith [mul_nonneg hC.le (sq_nonneg t)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (hrows n hn) hA.le; linarith [mul_nonneg hB.le (hexp n hn)]
  have hleft : |D L| ≤ v L := by
    have hl := xuLocal_resolvent_shift R a b z t C ht hC.le hz1 ha hb hR hsym hrec L j (hL'.trans hij)
    have hl2 := hL L le_rfl
    have htL : 1 ≤ ((L : ℝ)+1)*t := by
      nlinarith [mul_le_mul_of_nonneg_right hl2 ht.le]
    have hsmall : 1/((L : ℝ)+1) ≤ t := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hExp : Real.exp (-t*((j : ℝ)-(L : ℝ))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr; have hr : (L : ℝ) ≤ j := by exact_mod_cast hL'.trans hij
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sub_nonneg.mpr hr)
    change |D L| ≤ _; refine hl.trans ?_
    calc
      _ ≤ 100*(2*t)*(C/t*1) := by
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
    have hsign : -(48*C/(m^3*t)) ≤ s*(z*D (n+1)-a (n+1)*D n-b (n+1)*D (n+1)-a (n+2)*D (n+2)) := by
      apply (abs_le.mp (show |s*(z*D (n+1)-a (n+1)*D n-b (n+1)*D (n+1)-a (n+2)*D (n+2))| ≤ 48*C/(m^3*t) by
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
  change |D i| ≤ 1000000*C/(m*t)^3; refine hD.trans ?_
  try dsimp [v,A,B]
  have hh := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 200*C)
  calc
    _ ≤ 200*C/(m*t)^3+200*C*(1296/(m*t)^3) := add_le_add le_rfl hh
    _ = 259400*C/(m*t)^3 := by ring
    _ ≤ _ := by gcongr <;> norm_num
open Polynomial in
private theorem xuShift_cross_residual (w : ℝ → ℝ) (hw : Continuous w)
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
  rw [integral_finsetSum _ (fun l _ => xuIntegral_continuous _ (by fun_prop))]
  calc
    _ ≤ ∑ l ∈ s, |∫ x in Set.Ioo (-1 : ℝ) 1, (S j).eval x*F.eval x*(c l*(X*U (S l)-U (X*S l)).eval x)*w x ∂volume| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ s, 3*D*K := by
      apply Finset.sum_le_sum; intro l hl
      rw [hshift l (hpos l hl)]; simp only [eval_add,eval_mul,eval_C]
      let g := fun n x => (S j).eval x*(S n).eval x*w x
      have hg (n : ℕ) : Continuous (g n) := by dsimp [g]; fun_prop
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
          xuIntegral_continuous _ ((F.continuous.mul (hg l)).const_mul _)
        have h2 : IntegrableOn (fun x => (b l-b (l-1))*(F.eval x*g (l+1) x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          xuIntegral_continuous _ ((F.continuous.mul (hg (l+1))).const_mul _)
        have h3 : IntegrableOn (fun x => (a (l+1)-a l)*(F.eval x*g (l+2) x)) (Set.Ioo (-1 : ℝ) 1) volume :=
          xuIntegral_continuous _ ((F.continuous.mul (hg (l+2))).const_mul _)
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
private theorem xuClassical_recurrence_bounds (b : ℝ) (hb : b=0 ∨ b = -1) :
    let u := fun n : ℕ => if b=0 then ((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3))
      else ((n : ℝ)+1)*((n : ℝ)+2)/(2*(n : ℝ)+3)^2
    let a := fun n => Real.sqrt (u n)
    let v := fun n : ℕ => if b=0 then (0 : ℝ) else -1/((2*(n : ℝ)+3)*(2*(n : ℝ)+5))
    (∀ n, 0 ≤ a n) ∧
    (∀ n, |a n-1/2| ≤ 1/((n : ℝ)+1)^2) ∧
    (∀ n, |v n| ≤ 1/((n : ℝ)+1)^2) ∧
    (∀ n, |a (n+1)-a n| ≤ 2/((n : ℝ)+1)^3) ∧
    (∀ n, |v (n+1)-v n| ≤ 2/((n : ℝ)+1)^3) := by
  intro u a v
  have h (n : ℕ) :
      |a n-1/2| ≤ 1/((n : ℝ)+1)^2 ∧ |v n| ≤ 1/((n : ℝ)+1)^2 ∧
      |a (n+1)-a n| ≤ 2/((n : ℝ)+1)^3 ∧ |v (n+1)-v n| ≤ 2/((n : ℝ)+1)^3 := by
    have he : -b=0 ∨ -b=1 := by rcases hb with rfl | rfl <;> norm_num
    obtain ⟨_,_,h1,h2,h3,h4⟩ := xuClassical_coefficient_bounds (-b) he n
    have hneg : -b=0 ↔ b=0 := neg_eq_zero; simp only [hneg] at h1 h2 h3 h4
    refine ⟨?_,?_,?_,?_⟩
    · convert h1 using 1 <;> dsimp [a,u] <;> split <;> ring
    · convert h2 using 1 <;> dsimp [v] <;> split <;> ring
    · convert h3 using 1 <;> dsimp [a,u] <;> push_cast <;> split <;> ring
    · convert h4 using 1 <;> dsimp [v] <;> push_cast <;> split <;> ring
  exact ⟨fun n => Real.sqrt_nonneg _,fun n => (h n).1,fun n => (h n).2.1,
    fun n => (h n).2.2.1,fun n => (h n).2.2.2⟩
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
open Polynomial in
private theorem xuReflected_normalized (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (hρ : ∀ i x, x ∈ Set.Ioo (-1 : ℝ) 1 → (S i).eval x^2*w x ≤ 96/Real.sqrt (1-x^2))
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x) :
    let w' := fun x : ℝ => w (-x); let T := fun n => C ((-1 : ℝ)^n)*(S n).comp (-X)
    Continuous w' ∧ (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w' x) ∧
    (∀ n, (T n).natDegree = n) ∧
    (∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (T n).eval x*R.eval x*w' x ∂volume = 0) ∧
    (∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x*(T j).eval x*w' x ∂volume) =
      if i=j then 1 else 0) ∧
    (∀ i x, x ∈ Set.Ioo (-1 : ℝ) 1 → (T i).eval x^2*w' x ≤ 96/Real.sqrt (1-x^2)) ∧
    (∀ n x, x*(T (n+1)).eval x =
      a n*(T n).eval x+(-b n)*(T (n+1)).eval x+a (n+1)*(T (n+2)).eval x) ∧
    (∀ t i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x*(T j).eval x*w' x/(Real.cosh t-x) ∂volume) =
      (-1 : ℝ)^(i+j)*(∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t+x) ∂volume)) := by
  intro w' T; have hw' : Continuous w' := hw.comp continuous_neg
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
  · intro n x hx
    rw [hT,mul_pow,hs,one_mul]; simpa [w',neg_sq] using hρ n (-x) (hmem x hx)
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
private theorem xuChebyshev_shift_bound (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (ha : ∀ n, |a (n+1)-a n| ≤ 2/((n : ℝ)+1)^3)
    (hb : ∀ n, |b (n+1)-b n| ≤ 2/((n : ℝ)+1)^3)
    (i j m : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) (hm : 1 ≤ m) (hmi : 2*m ≤ i) :
    let M := fun (k i j : ℕ) => ∫ x in Set.Ioo (-1 : ℝ) 1,
      (Chebyshev.T ℝ (k : ℤ)).eval x*(S i).eval x*(S j).eval x*w x ∂volume
    |M m (i+1) (j+1)-M m i j| ≤ 288*(m : ℝ)^3/(i : ℝ)^3 := by
  intro M; obtain ⟨U,hU⟩ := xuPolynomial_shift_exists S hd
  let T := fun k : ℕ => Chebyshev.T ℝ (k : ℤ); let P := fun k => T k*S i
  let c := fun (k l : ℕ) => M k i l; let s := fun k => Finset.Icc (i-k) (i+k)
  let D := 16/(i : ℝ)^3
  have hD : 0 < D := by dsimp [D]; positivity
  have hN (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x ∂volume) = 1 := by
    simpa [pow_two] using horth n n
  have hc (k l : ℕ) : |c k l| ≤ 1 := by
    have h := xuBounded_cross_entry (fun x => (S i).eval x*(S l).eval x*w x) (T k).eval
      (by fun_prop) (T k).continuous 1 (by norm_num)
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
    have hD' : 2/(l : ℝ)^3 ≤ D := by
      dsimp [D]; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith
    have hl' : ((l-1 : ℕ) : ℝ)+1 = l := by rw [Nat.cast_sub hl0]; norm_num
    have h1 := ha (l-1); have h3 := hb (l-1)
    rw [show l-1+1=l by omega,hl'] at h1 h3
    have h2 := ha l
    have hh : 2/((l : ℝ)+1)^3 ≤ 2/(l : ℝ)^3 := by gcongr <;> linarith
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
      rw [integral_finsetSum _ (fun l _ => xuIntegral_continuous _ (by fun_prop))]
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
        integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))]
    rw [hI]; simp_rw [he,Finset.mul_sum,Finset.sum_mul]
    have hr (k : ℕ) : Continuous (r k) := by dsimp [r]; split <;> fun_prop
    have hInt (k : ℕ) : IntegrableOn (fun x => (S (j+1)).eval x*((Chebyshev.U ℝ ((m : ℤ)-1-k)).eval x*r k x)*w x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegral_continuous _ ((S (j+1)).continuous.mul ((Polynomial.continuous _).mul (hr k)) |>.mul hw)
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
        field_simp; nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) (show 0 ≤ (m : ℝ)-1 by linarith)]
  · have h₁ := xuChebyshev_band w S (fun n => (hd n).1) hO m i j (Or.inl (by omega))
    have h₂ := xuChebyshev_band w S (fun n => (hd n).1) hO m (i+1) (j+1) (Or.inl (by omega))
    dsimp [M]; rw [h₁,h₂,sub_zero,abs_zero]
    positivity
open Polynomial in
private theorem xuPositive_resolvent_shift (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (hρ : ∀ i x, x ∈ Set.Ioo (-1 : ℝ) 1 → (S i).eval x^2*w x ≤ 96/Real.sqrt (1-x^2))
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, |a n-1/2| ≤ 1/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ 1/((n : ℝ)+1)^2)
    (had : ∀ n, |a (n+1)-a n| ≤ 2/((n : ℝ)+1)^3)
    (hbd : ∀ n, |b (n+1)-b n| ≤ 2/((n : ℝ)+1)^3)
    (i j : ℕ) (hij : i ≤ j) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    let R := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t-x) ∂volume
    |R (i+1) (j+1)-R i j| ≤ 307200*(t+1/((i : ℝ)+1))/t*Real.exp (-t*((j : ℝ)-(i : ℝ))) ∧
    (16 ≤ ((i : ℝ)+1)*t → |R (i+1) (j+1)-R i j| ≤ 3072000000/(((i : ℝ)+1)*t)^3) := by
  intro R
  obtain ⟨hsym,hRrec⟩ := xuResolvent_recurrence w hw S horth a b hrec (Real.cosh t) (Real.one_lt_cosh.mpr ht.ne')
  change ∀ i j, R i j = R j i at hsym
  have hdiag (n : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x/(Real.cosh t-x) ∂volume) ≤ 1536/t := by
    have h := xuDiagonal_resolvent_of_density (S n).eval w (S n).continuous hw 96 (by norm_num) (hρ n) t ht
    norm_num at h; exact h
  have hR (i j : ℕ) : |R i j| ≤ 3072/t*Real.exp (-t*|(i : ℝ)-(j : ℝ)|) := by
    rcases le_total i j with hij | hij
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),neg_sub]
      have h := xuResolvent_offdiag w hw hw0 S hd hO t 1536 ht (by norm_num) hdiag i j hij
      norm_num at h; simpa only [neg_mul] using h
    · rw [hsym i j,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
      have h := xuResolvent_offdiag w hw hw0 S hd hO t 1536 ht (by norm_num) hdiag j i hij
      norm_num at h; simpa only [neg_mul] using h
  have hz := (xuHyperbolic_bounds t ht.le ht1).2.1; refine ⟨?_,?_⟩
  · have h := xuLocal_resolvent_shift R a b (Real.cosh t) t 3072 ht (by norm_num) hz ha hb hR hsym hRrec i j hij
    convert h using 1 <;> ring
  · intro htL
    have hi : 2 ≤ i := by
      by_contra hh
      have hh' : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
      have h := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (i : ℝ)+1 by positivity)
      linarith
    have h := xuTail_resolvent_shift R a b t 3072 ht ht1 (by norm_num) ha0 ha hb had hbd hR hsym hRrec i j hij hi htL
    norm_num at h; exact h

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

open Polynomial in
private theorem xuTruncated_profile_shift (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (hρ : ∀ i x, x ∈ Set.Ioo (-1 : ℝ) 1 → (S i).eval x^2*w x ≤ 96/Real.sqrt (1-x^2))
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, |a n-1/2| ≤ 1/((n : ℝ)+1)^2)
    (hb : ∀ n, |b n| ≤ 1/((n : ℝ)+1)^2)
    (had : ∀ n, |a (n+1)-a n| ≤ 2/((n : ℝ)+1)^3)
    (hbd : ∀ n, |b (n+1)-b n| ≤ 2/((n : ℝ)+1)^3) :
    let F := fun x : ℝ => Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))
    let M := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(S i).eval x*(S j).eval x*w x ∂volume
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i ≤ j →
      |M (i+1) (j+1)-M i j| ≤ C*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+2)^2) := by
  intro F M
  obtain ⟨hw',hw0',hd',hO',horth',hρ',hrec',href⟩ := xuReflected_normalized w hw hw0 S hd hO horth hρ a b hrec
  let w' := fun x : ℝ => w (-x); let T := fun n => C ((-1 : ℝ)^n)*(S n).comp (-X)
  let K : ℝ := 30000000000
  refine ⟨80000*K,by dsimp [K]; norm_num,?_⟩
  intro i j hij; let m := (i : ℝ)+1
  let d := (j : ℝ)-(i : ℝ)
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hm0 : 0 < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm
  have hd0 : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hij)
  let g := fun x => ((S (i+1)).eval x*(S (j+1)).eval x-(S i).eval x*(S j).eval x)*w x
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 : (∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume) = 0 := by
    dsimp [g]; simp_rw [sub_mul]
    rw [integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),horth,horth]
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
      |B t| ≤ K*(t^2+t/m)*Real.exp (-d*t) ∧ (16 ≤ m*t → |B t| ≤ K/(m^3*t)) := by
    let R := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t-x) ∂volume
    let R' := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x/(Real.cosh t+x) ∂volume
    let R'' := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (T i).eval x*(T j).eval x*w' x/(Real.cosh t-x) ∂volume
    have hz : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht.ne'
    obtain ⟨hL,hT⟩ := xuPositive_resolvent_shift w hw hw0 S hd hO horth hρ a b hrec ha0 ha hb had hbd i j hij t ht ht1
    obtain ⟨hL',hT'⟩ := xuPositive_resolvent_shift w' hw' hw0' T hd' hO' horth' hρ' a (fun n => -b n) hrec' ha0 ha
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
      rw [integral_sub (xuResolvent_integrable _ (by fun_prop) _ hz) (xuResolvent_integrable _ (by fun_prop) _ hz)]
    have hgplus : (∫ x in Set.Ioo (-1 : ℝ) 1, g x/(Real.cosh t+x) ∂volume) = R' (i+1) (j+1)-R' i j := by
      have hi (k l : ℕ) : IntegrableOn (fun x => (S k).eval x*(S l).eval x*w x/(Real.cosh t+x)) (Set.Ioo (-1 : ℝ) 1) volume :=
        (((S k).continuous.mul (S l).continuous |>.mul hw).continuousOn.div (by fun_prop)
          (fun x hx => by linarith [hx.1])).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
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
        _ ≤ (9*t^2/2)*(307200*(t+1/m)/t*Real.exp (-t*d)+307200*(t+1/m)/t*Real.exp (-t*d)) := by
          apply mul_le_mul (by linarith) (htriangle.trans (add_le_add hL hL')) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [show 9*t^2/2*(307200*(t+1/m)/t*Real.exp (-t*d)+307200*(t+1/m)/t*Real.exp (-t*d)) =
            2764800*(t^2+t/m)*Real.exp (-d*t) by field_simp <;> ring]
          dsimp [K]
          gcongr <;> norm_num
    · intro htL
      calc
        _ ≤ (9*t^2/2)*(3072000000/(m*t)^3+3072000000/(m*t)^3) := by
          apply mul_le_mul (by linarith) (htriangle.trans (add_le_add (hT htL) (hT' htL))) (abs_nonneg _) (by positivity)
        _ = 27648000000/(m^3*t) := by field_simp <;> ring
        _ ≤ _ := by dsimp [K]; gcongr <;> norm_num
  have hBi : IntegrableOn B (Set.Ioo (0 : ℝ) 1) volume := by
    apply (show IntegrableOn (fun _ : ℝ => 2*K) (Set.Ioo 0 1) volume from integrable_const _).mono'
      hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; rw [Real.norm_eq_abs]
    have h1 := (hB t ht.1 ht.2.le).1
    have ht2 : t^2 ≤ 1 := by nlinarith [ht.1.le,ht.2.le]
    have ht3 : t/m ≤ 1 := (div_le_one hm0).2 (ht.2.le.trans hm)
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd0) ht.1.le)
    exact h1.trans (by calc
      _ ≤ K*(1+1)*1 := by gcongr
      _ = _ := by ring)
  have hI := xuIntegrated_kernel_shift B hBi m d K hm hd0 (by dsimp [K]; norm_num)
    (fun t ht => (hB t ht.1 ht.2.le).1) (fun t ht => (hB t ht.1 ht.2.le).2)
  have hrep : M (i+1) (j+1)-M i j = ∫ t in Set.Ioo (0 : ℝ) 1, B t ∂volume := by
    rw [← xuTruncated_sqrt_matrix g hg hg0]; dsimp [M,g,F]
    rw [← integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))]
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  rw [hrep]; refine hI.trans ?_
  have hmd : m+d = (j : ℝ)+1 := by dsimp [m,d]; ring
  have hJ : (j : ℝ)+2 ≤ 2*(m+d) := by rw [hmd]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : ((j : ℝ)+2)^2 ≤ 4*(m+d)^2 := by nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 20000*K*(1+Real.log m)*m by positivity)
  nlinarith
private theorem xuAngular_truncated_correction :
    let V := fun x => Real.log (xuWeight 1 x)
    let W := fun θ : ℝ => -Real.log (Real.sinc (Real.pi/2-θ))
    let A := deriv W 0*(2/Real.pi)
    let f := fun θ : ℝ => W θ-deriv W 0*Real.sin θ+
      A*(Real.sin θ*Real.arctan (Real.sin θ/Real.sinh 1))
    let F := fun x : ℝ => Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))
    AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)) ∧
    deriv f 0 = 0 ∧ deriv f (Real.pi/2) = 0 ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, V x = f (Real.arccos |x|)+A*F x) := by
  intro V W A f F; obtain ⟨hf,h0,h1,hrep⟩ := xuAngular_log_correction
  let f₀ := fun θ : ℝ => W θ-deriv W 0*Real.sin θ
  let g := fun θ : ℝ => Real.sin θ*Real.arctan (Real.sin θ/Real.sinh 1)
  have hg (θ : ℝ) : AnalyticAt ℝ g θ :=
    Real.analyticAt_sin.mul ((xuArctan_analytic _).comp (Real.analyticAt_sin.div analyticAt_const (Real.sinh_pos_iff.mpr (by norm_num)).ne'))
  have hder (θ : ℝ) : HasDerivAt g
      (Real.cos θ*Real.arctan (Real.sin θ/Real.sinh 1)+
        Real.sin θ*(1/(1+(Real.sin θ/Real.sinh 1)^2)*(Real.cos θ/Real.sinh 1))) θ := by
    convert (Real.hasDerivAt_sin θ).mul ((Real.hasDerivAt_arctan _).comp θ ((Real.hasDerivAt_sin θ).div_const (Real.sinh 1))) using 1 <;> rfl
  have hg0 : deriv g 0 = 0 := by rw [(hder 0).deriv]; simp
  have hg1 : deriv g (Real.pi/2) = 0 := by rw [(hder _).deriv]; simp
  have hf₀ : AnalyticOnNhd ℝ f₀ (Set.Icc 0 (Real.pi/2)) := hf
  have hf₁ (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (Real.pi/2)) :
      HasDerivAt f (deriv f₀ θ+A*deriv g θ) θ :=
    ((hf₀ θ hθ).differentiableAt.hasDerivAt).add ((hg θ).differentiableAt.hasDerivAt.const_mul A)
  refine ⟨fun θ hθ => (hf₀ θ hθ).add (analyticAt_const.mul (hg θ)),?_,?_,?_⟩
  · rw [(hf₁ 0 ⟨le_rfl,by positivity⟩).deriv,hg0,mul_zero,add_zero]
    exact h0
  · rw [(hf₁ _ ⟨by positivity,le_rfl⟩).deriv,hg1,mul_zero,add_zero]
    exact h1
  · intro x hx
    let θ := Real.arccos |x|
    have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
    have hcos : Real.cos θ = |x| := Real.cos_arccos (by linarith [abs_nonneg x]) (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
    have hsin : Real.sin θ = Real.sqrt (1-x^2) := by
      rw [Real.sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2,hcos,sq_abs]
    have h := hrep x hx; change V x = f₀ θ+deriv W 0*Real.sqrt (1-x^2) at h
    change V x = f₀ θ+A*g θ+A*F x; rw [h]
    dsimp [g,F,A]; rw [hsin]
    field_simp [Real.pi_ne_zero]; ring
open Polynomial in
private theorem xuSmooth_profile_shift (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w x)
    (S : ℕ → Polynomial ℝ) (hd : ∀ n, (S n).natDegree = n ∧ S n ≠ 0)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x*R.eval x*w x ∂volume = 0)
    (horth : ∀ i j, (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0)
    (a b : ℕ → ℝ) (hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+b n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x)
    (ha : ∀ n, |a (n+1)-a n| ≤ 2/((n : ℝ)+1)^3)
    (hb : ∀ n, |b (n+1)-b n| ≤ 2/((n : ℝ)+1)^3)
    (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)))
    (h0 : deriv f 0 = 0) (h1 : deriv f (Real.pi/2) = 0) :
    let M := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, f (Real.arccos |x|)*(S i).eval x*(S j).eval x*w x ∂volume
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i ≤ j →
      |M (i+1) (j+1)-M i j| ≤ C*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+2)^2) := by
  intro M; obtain ⟨c,C,hC,hc,hs,hexp⟩ := xuCosine_smooth_expansion_fourth f hf h0 h1
  let T := fun (k : ℕ) => Chebyshev.T ℝ (2*(k : ℤ))
  let G := fun x : ℝ => f (Real.arccos |x|)
  have hT (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : |(T k).eval x| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  have hExp (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : HasSum (fun k => c k*(T k).eval x) (G x) := by
    let θ := Real.arccos |x|
    have hθ : θ ∈ Set.Icc 0 (Real.pi/2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩
    have hcos : Real.cos θ = |x| := Real.cos_arccos (by linarith [abs_nonneg x]) (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
    have he (k : ℕ) : (T k).eval x = Real.cos (2*(k : ℝ)*θ) := by
      have h : (T k).eval x = (T k).eval |x| := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h]
          dsimp [T]; rw [Chebyshev.T_eval_neg,Int.negOnePow_even _ ⟨k,by ring⟩]
          simp
      rw [h,← hcos]; dsimp [T]
      rw [Chebyshev.T_real_cos]; push_cast
      ring_nf
    have h := hexp θ hθ; simp_rw [← he] at h
    change HasSum (fun k => c k*(T k).eval x) (f θ); rw [h]
    exact (Summable.of_norm_bounded hs (fun k => by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hT k x hx))).hasSum
  let L := fun k i j => ∫ x in Set.Ioo (-1 : ℝ) 1, (T k).eval x*(S i).eval x*(S j).eval x*w x ∂volume
  have hN (i : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x ∂volume) = 1 := by
    simpa [pow_two] using horth i i
  have hL (k i j : ℕ) : |L k i j| ≤ 1 := by
    have hg := xuCross_abs_norm (S i).eval (S j).eval w (S i).continuous (S j).continuous hw hw0 (hN i) (hN j)
    have h := xuBounded_cross_entry (fun x => (S i).eval x*(S j).eval x*w x) (T k).eval (by fun_prop)
      (T k).continuous 1 (by norm_num) (hT k) hg
    convert h using 1
    congr 1; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp [L]; ring)
  have hL0 (k i j : ℕ) (hk : i+2*k < j) : L k i j = 0 := by
    have h := xuChebyshev_band w S (fun n => (hd n).1) hO (2*k) i j (Or.inl hk)
    simpa only [L,T,Nat.cast_mul,Nat.cast_ofNat] using h
  have hseries (i j : ℕ) : HasSum (fun k => c k*L k i j) (M i j) := by
    let g := fun x => (S i).eval x*(S j).eval x*w x
    have hg : Continuous g := by dsimp [g]; fun_prop
    have h := MeasureTheory.hasSum_integral_of_dominated_convergence
      (F := fun k x => c k*((T k).eval x*g x)) (f := fun x => G x*g x)
      (fun k x => |c k| * |g x|)
      (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (fun k => (show Continuous (fun x => c k*((T k).eval x*g x)) by fun_prop).aestronglyMeasurable)
      (fun k => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; rw [Real.norm_eq_abs,abs_mul,abs_mul]
        have h := mul_le_mul_of_nonneg_right (hT k x hx) (abs_nonneg (g x))
        simpa only [one_mul] using mul_le_mul_of_nonneg_left h (abs_nonneg (c k)))
      (Filter.Eventually.of_forall (fun x => hs.mul_right _))
      (by simp_rw [tsum_mul_right]; exact (xuIntegral_continuous _ hg.abs).const_mul _)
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
  refine ⟨100000*C+64*(∑' k, |c k|),by positivity,?_⟩
  intro i j hij; let Δ := fun k => L k (i+1) (j+1)-L k i j
  have h := (hseries (i+1) (j+1)).sub (hseries i j)
  have hsum : HasSum (fun k => c k*Δ k) (M (i+1) (j+1)-M i j) := by
    convert h using 1
    ext k; dsimp [Δ]
    ring
  rw [← hsum.tsum_eq]; apply xuSmooth_shift_sum c Δ C hC hc hs i j hij
  · intro k
    exact (abs_sub _ _).trans (by linarith [hL k (i+1) (j+1),hL k i j])
  · intro k hk
    dsimp [Δ]; rw [hL0 k (i+1) (j+1) (by omega),hL0 k i j (by omega),sub_zero]
  · dsimp [Δ,L,T]
    simp only [Nat.cast_zero,mul_zero,Chebyshev.T_zero,eval_one,one_mul,horth]; simp
  · intro k hk hki
    have h := xuChebyshev_shift_bound w hw hw0 S hd hO horth a b hrec ha hb i j (2*k) (by omega) hij (by omega) (by omega)
    change |(∫ x in Set.Ioo (-1 : ℝ) 1, (Chebyshev.T ℝ ((2*k : ℕ) : ℤ)).eval x*(S (i+1)).eval x*(S (j+1)).eval x*w x ∂volume)-
      (∫ x in Set.Ioo (-1 : ℝ) 1, (Chebyshev.T ℝ ((2*k : ℕ) : ℤ)).eval x*(S i).eval x*(S j).eval x*w x ∂volume)| ≤ _ at h
    push_cast at h
    convert h using 1 <;> (try dsimp [Δ,L,T]) <;> ring
open Polynomial in
private theorem xuFrozen_log_shift (b : ℝ) (hb : b=0 ∨ b = -1)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*(1+b*x) ∂volume = 0) :
    let w := fun x : ℝ => 1+b*x; let V := fun x => Real.log (xuWeight 1 x)
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let S := fun n => C (1/Real.sqrt (h n))*P n
    let M := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, V x*(S i).eval x*(S j).eval x*w x ∂volume
    ∃ A : ℝ, 0 < A ∧ ∀ i j : ℕ, let r : ℝ := (min i j+1 : ℕ)
      |M (i+1) (j+1)-M i j| ≤ A*((1+Real.log r)/(r*(r+1+|(i : ℝ)-(j : ℝ)|)^2)) := by
  intro w V h S M; obtain ⟨hp,hh,hort,hd,hN,hSo,hρ⟩ := xuClassical_normalized b hb P hP hO
  let u := fun n : ℕ => if b=0 then ((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3))
      else ((n : ℝ)+1)*((n : ℝ)+2)/(2*(n : ℝ)+3)^2
  let a := fun n => Real.sqrt (u n)
  let v := fun n : ℕ => if b=0 then (0 : ℝ) else -1/((2*(n : ℝ)+3)*(2*(n : ℝ)+5))
  have hrec : ∀ n x, x*(S (n+1)).eval x =
      a n*(S n).eval x+v n*(S (n+1)).eval x+a (n+1)*(S (n+2)).eval x :=
    xuClassical_normalized_recurrence b hb P hP hO
  obtain ⟨ha0,ha,hv,had,hvd⟩ := xuClassical_recurrence_bounds b hb
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hSn (n : ℕ) : S n ≠ 0 := by
    intro h; have hh := hN n
    change (∫ x in Set.Ioo (-1 : ℝ) 1, (S n).eval x^2*w x ∂volume) = 1 at hh; rw [h] at hh
    simp at hh
  have horth (i j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x*(S j).eval x*w x ∂volume) =
      if i=j then 1 else 0 := by
    by_cases he : i=j
    · subst j
      have h : (∫ x in Set.Ioo (-1 : ℝ) 1, (S i).eval x^2*w x ∂volume) = 1 := hN i; rw [ite_eq_left rfl]
      simpa only [pow_two] using h
    · rw [if_neg he]
      rcases lt_or_gt_of_ne he with hlt | hgt
      · have h := hSo j (S i) (by rw [hd]; exact hlt)
        simpa only [mul_comm ((S i).eval _)] using h
      · exact hSo i (S j) (by rw [hd]; exact hgt)
  let W := fun θ : ℝ => -Real.log (Real.sinc (Real.pi/2-θ))
  let A := deriv W 0*(2/Real.pi)
  let f := fun θ : ℝ => W θ-deriv W 0*Real.sin θ+
      A*(Real.sin θ*Real.arctan (Real.sin θ/Real.sinh 1))
  let F := fun x : ℝ => Real.sqrt (1-x^2)*(Real.pi/2-Real.arctan (Real.sqrt (1-x^2)/Real.sinh 1))
  obtain ⟨hf,h0,h1,hrep⟩ := xuAngular_truncated_correction
  have hfc : Continuous (fun x : ℝ => f (Real.arccos |x|)) :=
    (show AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)) from hf).continuousOn.comp_continuous (by fun_prop)
      (fun x => ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩)
  let M₁ := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, f (Real.arccos |x|)*(S i).eval x*(S j).eval x*w x ∂volume
  let M₂ := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, F x*(S i).eval x*(S j).eval x*w x ∂volume
  obtain ⟨C₁,hC₁,hC₁'⟩ := xuSmooth_profile_shift w hw (fun x hx => (hp x hx).le) S (fun n => ⟨hd n,hSn n⟩)
    hSo horth a v hrec had hvd f hf h0 h1
  obtain ⟨C₂,hC₂,hC₂'⟩ := xuTruncated_profile_shift w hw (fun x hx => (hp x hx).le) S hd hSo horth hρ
    a v hrec ha0 ha hv had hvd
  have he (i j : ℕ) : M i j = M₁ i j+A*M₂ i j := by
    dsimp [M,M₁,M₂]
    have hi : IntegrableOn (fun x => f (Real.arccos |x|)*(S i).eval x*(S j).eval x*w x) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegral_continuous _ (((hfc.mul (S i).continuous).mul (S j).continuous).mul hw)
    have hs : IntegrableOn (fun x => A*(F x*(S i).eval x*(S j).eval x*w x)) (Set.Ioo (-1 : ℝ) 1) volume :=
      xuIntegral_continuous _ (by dsimp [F]; fun_prop)
    rw [← integral_const_mul,← integral_add hi hs]; apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; have h := hrep x hx
    change V x = f (Real.arccos |x|)+A*F x at h; rw [h]
    ring
  let C := C₁+|A| * C₂
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hordered (i j : ℕ) (hij : i ≤ j) :
      |M (i+1) (j+1)-M i j| ≤ C*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+2)^2) := by
    rw [he,he,show M₁ (i+1) (j+1)+A*M₂ (i+1) (j+1)-(M₁ i j+A*M₂ i j) =
      (M₁ (i+1) (j+1)-M₁ i j)+A*(M₂ (i+1) (j+1)-M₂ i j) by ring]
    calc
      _ ≤ |M₁ (i+1) (j+1)-M₁ i j|+|A| * |M₂ (i+1) (j+1)-M₂ i j| := by
        rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ C₁*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+2)^2)+
          |A| * (C₂*(1+Real.log ((i : ℝ)+1))/(((i : ℝ)+1)*((j : ℝ)+2)^2)) :=
        add_le_add (hC₁' i j hij) (mul_le_mul_of_nonneg_left (hC₂' i j hij) (abs_nonneg _))
      _ = _ := by dsimp [C]; ring
  have hsym (i j : ℕ) : M i j = M j i := by
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by ring)
  intro i j; rcases le_total i j with hij | hij
  · simp only [min_eq_left hij,Nat.cast_add,Nat.cast_one]
    rw [show |(i : ℝ)-(j : ℝ)| = (j : ℝ)-(i : ℝ) by
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]; ring,
      show (i : ℝ)+1+1+((j : ℝ)-(i : ℝ)) = (j : ℝ)+2 by ring]
    simpa only [mul_div_assoc] using hordered i j hij
  · simp only [min_eq_right hij,Nat.cast_add,Nat.cast_one]
    rw [hsym (i+1) (j+1),hsym i j,show |(i : ℝ)-(j : ℝ)| = (i : ℝ)-(j : ℝ) from abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)),
      show (j : ℝ)+1+1+((i : ℝ)-(j : ℝ)) = (i : ℝ)+2 by ring]
    simpa only [mul_div_assoc] using hordered j i hij
open Polynomial in
private theorem xuAffine_frozen_shift (b : ℝ) (hb : b=0 ∨ b = -1)
    (P : ℝ → ℕ → Polynomial ℝ)
    (hP : ∀ q n, IsMonicOfDegree (P q n) n)
    (hO : ∀ q n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q n).eval x*R.eval x*(1+b*x)*xuWeight q x ∂volume = 0) :
    let w := fun t x => (1+b*x)*xuWeight t x
    let H := fun t i j => (∫ x in Set.Ioo (-1 : ℝ) 1,
          Real.log (xuWeight 1 x)*(P t i).eval x*(P t j).eval x*w t x ∂volume)/
        Real.sqrt ((∫ x in Set.Ioo (-1 : ℝ) 1, (P t i).eval x^2*w t x ∂volume)*
          (∫ x in Set.Ioo (-1 : ℝ) 1, (P t j).eval x^2*w t x ∂volume))
    ∃ A : ℝ, 0 < A ∧ ∀ i j : ℕ, let r : ℝ := (min i j+1 : ℕ)
      |H 0 (i+1) (j+1)-H 0 i j| ≤ A*((1+Real.log r)/(r*(r+1+|(i : ℝ)-(j : ℝ)|)^2)) := by
  intro w H; let w₀ := fun x : ℝ => 1+b*x
  let V := fun x => Real.log (xuWeight 1 x)
  let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P 0 n).eval x^2*w₀ x ∂volume
  let S := fun n => C (1/Real.sqrt (h n))*P 0 n
  let M := fun i j => ∫ x in Set.Ioo (-1 : ℝ) 1, V x*(S i).eval x*(S j).eval x*w₀ x ∂volume
  have hO₀ (n : ℕ) (R : Polynomial ℝ) (hR : R.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P 0 n).eval x*R.eval x*(1+b*x) ∂volume) = 0 := by
    simpa only [xuWeight_zero,mul_one] using hO 0 n R hR
  obtain ⟨hp,hh,hort,hd,hN,hSo,hρ⟩ := xuClassical_normalized b hb (P 0) (hP 0) hO₀
  obtain ⟨A,hA,hA'⟩ := xuFrozen_log_shift b hb (P 0) (hP 0) hO₀
  have heS (n : ℕ) (x : ℝ) : (S n).eval x = (P 0 n).eval x/Real.sqrt (h n) := by
    simp only [S,eval_mul,eval_C,one_div,div_eq_mul_inv]; ring
  have he (i j : ℕ) : H 0 i j = M i j := by
    dsimp only [H,w]; simp_rw [xuWeight_zero,mul_one]
    change (∫ x in Set.Ioo (-1 : ℝ) 1, V x*(P 0 i).eval x*(P 0 j).eval x*w₀ x ∂volume)/Real.sqrt (h i*h j) =
      M i j
    rw [Real.sqrt_mul (hh i).le,← integral_div]; dsimp [M]
    simp_rw [heS]; apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  refine ⟨A,hA,?_⟩; intro i j
  rw [he,he]; exact hA' i j


private theorem xuD_asymptotic_sharp (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, xuMonicOrthogonal 0 n (Q 0 n))
    (hsmooth : ∀ n : ℕ, 2 ≤ n → ContDiff ℝ 2 (fun q => xuD Q q n))
    (hfirst : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |deriv (fun q => xuD Q q n) 0 -
        ((Real.log (n : ℝ) / Real.pi ^ 2 + xuClin) / (n : ℝ) ^ 2)| ≤
        A * Real.log (n : ℝ) / (n : ℝ) ^ 3)
    (hsecond : ∀ q₀ : ℝ, 0 < q₀ → ∃ B : ℝ, 0 < B ∧
      ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
      |deriv (deriv (fun v => xuD Q v n)) q| ≤ B * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 3) :
    ∀ q₀ : ℝ, 0 < q₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
          |xuD Q q n -
            (-(1 : ℝ) / (2 * (n : ℝ) + 1) +
              q / (n : ℝ) ^ 2 *
                (Real.log (n : ℝ) / Real.pi ^ 2 + xuClin))| ≤
            C * |q| * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 3 := by
  obtain ⟨A, hA, hfirst⟩ := hfirst; intro q₀ hq₀
  obtain ⟨B, hB, hsecond⟩ := hsecond q₀ hq₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A / Real.log 2 + q₀ * B, by positivity, ?_⟩
  intro q n hq hn; let L := Real.log (n : ℝ)
  let N : ℝ := n; let f := fun q => xuD Q q n
  let s := (L / Real.pi ^ 2 + xuClin) / N ^ 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hL0 : 0 ≤ L := hlog2.le.trans hL
  have ht : |f q - f 0 - q * deriv f 0| ≤ (B * L ^ 2 / N ^ 3) * |q| ^ 2 := by
    apply xuTaylor_bound f ((hsmooth n hn).differentiable (by norm_num))
      (hsmooth n hn).differentiable_deriv_two q _ (by positivity)
    intro v hv; apply hsecond v n _ hn
    rcases Set.mem_uIcc.mp hv with h' | h'
    · rw [abs_of_nonneg h'.1]
      exact h'.2.trans ((le_abs_self q).trans hq)
    · rw [abs_of_nonpos h'.2]
      exact (neg_le_neg h'.1).trans ((neg_le_abs q).trans hq)
  have ht' : |f q - f 0 - q * deriv f 0| ≤ q₀ * B * |q| * L ^ 2 / N ^ 3 := by
    apply ht.trans; rw [show q₀ * B * |q| * L ^ 2 / N ^ 3 = (B * L ^ 2 / N ^ 3) * (q₀ * |q|) by ring]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hq (abs_nonneg q)]
  have hl' : |q * (deriv f 0 - s)| ≤ (A / Real.log 2 * |q|) * L ^ 2 / N ^ 3 := by
    rw [abs_mul]
    calc
      _ ≤ |q| * (A * L / N ^ 3) :=
        mul_le_mul_of_nonneg_left (hfirst n hn) (abs_nonneg _)
      _ = A * |q| * L / N ^ 3 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff_of_pos_right (by positivity : 0 < N ^ 3)).2
        rw [show A / Real.log 2 * |q| * L ^ 2 = (A * |q| * L) * (L / Real.log 2) by ring]
        exact le_mul_of_one_le_right (by positivity) ((le_div_iff₀ hlog2).2 (by simpa using hL))
  have hf0 : f 0 = -1 / (2 * N + 1) := xuD_zero Q hQ n
  change |f q - (-1 / (2 * N + 1) + q / N ^ 2 * (L / Real.pi ^ 2 + xuClin))| ≤ _
  rw [← hf0, show q / N ^ 2 * (L / Real.pi ^ 2 + xuClin) = q * s by dsimp [s]; ring]
  calc
    _ = |(f q - f 0 - q * deriv f 0) + q * (deriv f 0 - s)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ q₀ * B * |q| * L ^ 2 / N ^ 3 + (A / Real.log 2 * |q|) * L ^ 2 / N ^ 3 :=
      add_le_add ht' hl'
    _ = _ := by dsimp [L, N]; ring

private theorem xuSharpD (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) :
    ∀ q₀ : ℝ, 0 < q₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
          |xuD Q q n -
            (-(1 : ℝ) / (2 * (n : ℝ) + 1) +
              q / (n : ℝ) ^ 2 *
                (Real.log (n : ℝ) / Real.pi ^ 2 + xuClin))| ≤
            C * |q| * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 3 := by
  classical
  have hfirst := xuFirstVariation_bound_of_integrals Q hQ
    (xuSingular_bound_of_constant Q (hQ 0) xuCentral_binomial_corrected_sum)
    (xuRegular_integral_bound Q (hQ 0))
  apply xuD_asymptotic_sharp Q (hQ 0) (fun n _ => xuD_smooth Q hQ n) hfirst
  apply xuD_second_of_log_second Q hQ hfirst
  apply xuLogRatio_second_of_matrix Q hQ
  intro b hb P hP hO w H q₀ hq₀
  have hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < 1+b*x := by
    intro x hx
    rcases hb with rfl | rfl
    · norm_num
    · linarith [hx.2]
  have hdec : ∃ C : ℝ, 0 < C ∧ ∀ q i j, |q| ≤ q₀ →
      |H q i j| ≤ C/(1+|(i : ℝ)-(j : ℝ)|)^2 := by
    apply xuAffine_decay_of_frozen_profiles b hp P hP hO q₀ hq₀

    exact xuAffine_frozen_profiles b hb P hP hO q₀ hq₀
  have hinit : ∃ A : ℝ, 0 < A ∧ ∀ i j : ℕ, let r : ℝ := (min i j+1 : ℕ)
      |H 0 (i+1) (j+1)-H 0 i j| ≤ A*((1+Real.log r)/(r*(r+1+|(i : ℝ)-(j : ℝ)|)^2)) := by

    exact xuAffine_frozen_shift b hb P hP hO
  obtain ⟨C,hC,hdec⟩ := hdec
  obtain ⟨A,hA,hinit⟩ := hinit
  have hsym (q : ℝ) (i j : ℕ) : H q i j = H q j i := by
    dsimp only [H]
    congr 1
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    · congr 1
      ring
  obtain ⟨B,hB,hprop⟩ := xuMatrix_propagation H q₀ C A hq₀.le hC hA.le hdec hsym hinit
    (fun t i j => xuAffine_matrix_flow 1 b hp P hP hO t i j)
  refine ⟨C+B,by positivity,?_,?_⟩
  · intro q i j hq
    exact (hdec q i j hq).trans (by gcongr <;> linarith)
  · intro q i j hq hij
    have hlog := Real.log_nonneg (show 1 ≤ (i : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
    exact (hprop q i j hq hij).trans (by gcongr <;> linarith)


open Polynomial in
private theorem xuNorm_pos (w : ℝ → ℝ) (hw : Continuous w)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x)
    (P : Polynomial ℝ) (hP : P ≠ 0) :
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * w x ∂volume := by
  obtain ⟨x,hx,hxs⟩ := xuExists_nonroot P hP
  exact xuIntegral_pos _ ((P.continuous.pow 2).mul hw)
    (fun y hy => mul_nonneg (sq_nonneg _) (hp y hy).le)
    ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) (hp x hx)⟩

open Polynomial in
private theorem xuMonic_expansion (w : ℝ → ℝ) (hw : Continuous w)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*w x ∂volume = 0)
    (R : Polynomial ℝ) (N : ℕ) (hR : R.natDegree ≤ N) :
    R = ∑ l ∈ Finset.range (N+1),
      C ((∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*(P l).eval x*w x ∂volume) /
        (∫ x in Set.Ioo (-1 : ℝ) 1, (P l).eval x^2*w x ∂volume))*P l := by
  classical
  obtain ⟨c,hc⟩ := xuFinite_polynomial_expansion P
    (fun n => ⟨(hP n).natDegree_eq,(hP n).monic.ne_zero⟩) N R hR
  let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
  have ho (i j : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, (P i).eval x*(P j).eval x*w x ∂volume) =
      if i=j then h i else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne]
      simpa only [mul_comm ((P i).eval _)] using hO j (P i) (by simpa [(hP i).natDegree_eq])
    · simp [h,pow_two]
    · rw [if_neg hij.ne']
      exact hO i (P j) (by simpa [(hP j).natDegree_eq])
  have he (l : Fin (N+1)) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*(P l).eval x*w x ∂volume) = c l * h l := by
    rw [hc]; simp only [eval_finsetSum,eval_mul,eval_C]
    simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ (fun k _ => xuIntegral_continuous _ (by fun_prop))]
    have hh (k : Fin (N+1)) :
        (∫ x in Set.Ioo (-1 : ℝ) 1, c k*(P k).eval x*(P l).eval x*w x ∂volume) =
          c k*(if k=l then h k else 0) := by
      rw [show (fun x => c k*(P k).eval x*(P l).eval x*w x) =
        fun x => c k*((P k).eval x*(P l).eval x*w x) from funext (fun x => by ring),integral_const_mul,ho]
      simp only [Fin.val_inj]
    simp_rw [hh]; rw [Finset.sum_eq_single l]
    · simp
    · intro k hk hkl
      simp [hkl]
    · simp
  rw [← Fin.sum_univ_eq_sum_range]
  conv_lhs => rw [hc]
  apply Finset.sum_congr rfl; intro l hl
  rw [he, mul_div_cancel_right₀ _ (xuNorm_pos w hw hp (P l) (hP l).monic.ne_zero).ne']

open Polynomial in
private theorem xuMonic_recurrence (w : ℝ → ℝ) (hw : Continuous w)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x)
    (P : ℕ → Polynomial ℝ) (hP : ∀ n, IsMonicOfDegree (P n) n)
    (hO : ∀ n (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*R.eval x*w x ∂volume = 0) :
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*w x ∂volume
    let β := fun n => (∫ x in Set.Ioo (-1 : ℝ) 1, x*(P n).eval x^2*w x ∂volume)/h n
    ∀ n, X*P n = P (n+1) + C (β n)*P n +
      (if n=0 then 0 else C (h n/h (n-1))*P (n-1)) := by
  intro h β n
  let c := fun k => (∫ x in Set.Ioo (-1 : ℝ) 1, (X*P n).eval x*(P k).eval x*w x ∂volume)/h k
  have hM : IsMonicOfDegree (X*P n) (n+1) := by
    refine ⟨?_,monic_X.mul (hP n).monic⟩
    rw [natDegree_mul X_ne_zero (hP n).monic.ne_zero,natDegree_X,(hP n).natDegree_eq]; omega
  have he := xuMonic_expansion w hw hp P hP hO (X*P n) (n+1) hM.natDegree_eq.le
  change X*P n = ∑ k ∈ Finset.range (n+1+1), C (c k)*P k at he
  have hcancel : ∀ k, ((X*P k)-P (k+1)).natDegree < k+1 := by
    intro k
    have hM' : IsMonicOfDegree (X*P k) (k+1) := by
      refine ⟨?_,monic_X.mul (hP k).monic⟩
      rw [natDegree_mul X_ne_zero (hP k).monic.ne_zero,natDegree_X,(hP k).natDegree_eq]; omega
    exact hM'.natDegree_sub_lt (by omega) (hP (k+1))
  have htop : c (n+1) = 1 := by
    have hz := hO (n+1) (X*P n-P (n+1)) (hcancel n)
    simp only [eval_sub,mul_sub,sub_mul] at hz
    rw [integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))] at hz
    apply (div_eq_iff (xuNorm_pos w hw hp _ (hP (n+1)).monic.ne_zero).ne').2
    rw [one_mul]
    simpa only [c,h,pow_two,mul_comm ((X*P n).eval _)] using sub_eq_zero.mp hz
  have hmid : c n = β n := by
    dsimp [c,β]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [eval_mul,eval_X,pow_two]; ring)
  have hlow (k : ℕ) (hk : k+1 < n) : c k = 0 := by
    have hd : (X*P k).natDegree < n := by
      rw [natDegree_mul X_ne_zero (hP k).monic.ne_zero,natDegree_X,(hP k).natDegree_eq]; omega
    have hz := hO n (X*P k) hd
    have he' : (∫ x in Set.Ioo (-1 : ℝ) 1, (X*P n).eval x*(P k).eval x*w x ∂volume) =
        ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x*(X*P k).eval x*w x ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by simp only [eval_mul,eval_X]; ring)
    dsimp only [c]; rw [he',hz,zero_div]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,htop,hmid,C_1,one_mul] at he
  cases n with
  | zero => simpa [add_comm] using he
  | succ k =>
    have hlast : c k = h (k+1)/h k := by
      have hz := hO (k+1) (X*P k-P (k+1)) (hcancel k)
      simp only [eval_sub,mul_sub,sub_mul] at hz
      rw [integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop))] at hz
      dsimp only [c,h]
      congr 1
      simp only [pow_two]
      rw [← sub_eq_zero.mp hz]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by simp only [eval_mul,eval_X,pow_two]; ring)
    rw [Finset.sum_range_succ,hlast] at he
    have hz : (∑ i ∈ Finset.range k, C (c i)*P i) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rw [hlow i (by have := Finset.mem_range.mp hi; omega),C_0,zero_mul]
    rw [hz,zero_add] at he
    simpa only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] using (he.trans (by ring))

open Polynomial in
private theorem xuSymmetric_recurrence (q : ℝ) (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, xuMonicOrthogonal q n (P n)) :
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*xuWeight q x ∂volume
    ∀ n, X*P (n+1) = P (n+2) + C (h (n+1)/h n)*P n := by
  intro h n
  have hb (k : ℕ) : (∫ x in Set.Ioo (-1 : ℝ) 1, x*(P k).eval x^2*xuWeight q x ∂volume) = 0 := by
    have he := xuIntegral_reflect (fun x => x*(P k).eval x^2*xuWeight q x)
    simp only [xuOrthogonal_parity (hP k),xuWeight_even,mul_pow,← pow_mul] at he
    rw [show k*2=2*k by omega,pow_mul] at he
    norm_num at he
    simp only [neg_mul,one_mul,integral_neg] at he
    linarith
  have he := xuMonic_recurrence (xuWeight q) (xuWeight_continuous q) (fun x _ => xuWeight_pos q x)
    P (fun k => ⟨(hP k).2.1,(hP k).1⟩) (fun k R hk => xuOrthogonal_lower (hP k).2.2 R hk) (n+1)
  dsimp only at he
  rw [hb,zero_div,C_0,zero_mul,add_zero,if_neg (by omega : n+1 ≠ 0),Nat.add_sub_cancel] at he
  exact he

open Polynomial in
private theorem xuEndpoint_norm_ratio (q : ℝ) (P : ℕ → Polynomial ℝ)
    (hP : ∀ n, xuMonicOrthogonal q n (P n)) :
    let h := fun n => ∫ x in Set.Ioo (-1 : ℝ) 1, (P n).eval x^2*xuWeight q x ∂volume
    let r := fun n => (P (n+1)).eval 1/(P n).eval 1
    ∀ n, h (n+1)/h n = r n*(1-r (n+1)) := by
  intro h r n
  have he := congrArg (eval 1) (xuSymmetric_recurrence q P hP n)
  simp only [eval_mul,eval_X,one_mul,eval_add,eval_C] at he
  change (P (n+1)).eval 1 = (P (n+2)).eval 1 + h (n+1)/h n * (P n).eval 1 at he
  dsimp [r]
  have hn := (xuOrthogonal_endpoint_pos (hP n)).ne'
  have hn' := (xuOrthogonal_endpoint_pos (hP (n+1))).ne'
  calc
    h (n+1)/h n = ((P (n+1)).eval 1-(P (n+2)).eval 1)/(P n).eval 1 := by
      apply (eq_div_iff hn).2; linarith
    _ = _ := by field_simp <;> ring

open Polynomial in
private theorem xuChristoffel_formula {q : ℝ} {n : ℕ} {P T R : Polynomial ℝ}
    (hP : xuMonicOrthogonal q n P) (hT : xuMonicOrthogonal q (n+1) T)
    (hR : IsMonicOfDegree R n)
    (hO : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x*S.eval x*(1-x)*xuWeight q x ∂volume = 0) :
    (X-1)*R = T-C (T.eval 1/P.eval 1)*P := by
  have hw := xuWeight_continuous q
  let r := T.eval 1/P.eval 1
  let F := T-C r*P
  have hFd : IsMonicOfDegree F (n+1) :=
    (show IsMonicOfDegree T (n+1) from ⟨hT.2.1,hT.1⟩).sub
      ((natDegree_C_mul_le _ _).trans_lt (by rw [hP.2.1]; omega))
  have hroot : F.IsRoot 1 := by
    change (T-C r*P).eval 1 = 0
    simp only [eval_sub,eval_mul,eval_C,r,div_mul_cancel₀ _ (xuOrthogonal_endpoint_pos hP).ne',sub_self]
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr hroot
  have hAm : A.Monic := (monic_X_sub_C (1 : ℝ)).of_mul_monic_left (hA ▸ hFd.monic)
  have hAd : A.natDegree = n := by
    have h := hFd.natDegree_eq
    rw [hA,natDegree_mul (X_sub_C_ne_zero 1) hAm.ne_zero,natDegree_X_sub_C] at h
    omega
  have he (x : ℝ) : (1-x)*A.eval x = r*P.eval x-T.eval x := by
    have hh := congrArg (eval x) hA
    simp only [F,eval_sub,eval_mul,eval_C,eval_X] at hh
    linarith
  have ho (S : Polynomial ℝ) (hS : S.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x*S.eval x*(1-x)*xuWeight q x ∂volume) = 0 := by
    rw [show (fun x => A.eval x*S.eval x*(1-x)*xuWeight q x) =
      fun x => r*(P.eval x*S.eval x*xuWeight q x)-T.eval x*S.eval x*xuWeight q x from
        funext (fun x => by linear_combination (S.eval x*xuWeight q x)*he x),
      integral_sub (xuIntegral_continuous _ (by fun_prop)) (xuIntegral_continuous _ (by fun_prop)),
      integral_const_mul,xuOrthogonal_lower hP.2.2 S hS,xuOrthogonal_lower hT.2.2 S (by omega),
      mul_zero,sub_self]
  have hEq := xuAffine_unique 1 (-1) (by intro x hx; linarith [hx.2]) q n R A hR ⟨hAd,hAm⟩
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hO)
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using ho)
  rw [hEq,← C_1,hA.symm]

open Polynomial in
private theorem xuChristoffel_recurrence (q : ℝ) (P R : ℕ → Polynomial ℝ)
    (hP : ∀ n, xuMonicOrthogonal q n (P n))
    (hR : ∀ n, IsMonicOfDegree (R n) n)
    (hO : ∀ n (S : Polynomial ℝ), S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (R n).eval x*S.eval x*(1-x)*xuWeight q x ∂volume = 0) :
    let r := fun n => (P (n+1)).eval 1/(P n).eval 1
    ∀ n, X*R (n+1) = R (n+2)+C (r (n+2)-r (n+1))*R (n+1)+
      C (r (n+1)*(1-r (n+1)))*R n := by
  intro r n
  have h₀ (k : ℕ) : (X-1)*R k = P (k+1)-C (r k)*P k :=
    xuChristoffel_formula (hP k) (hP (k+1)) (hR k) (hO k)
  have hs (k : ℕ) : X*P (k+1) = P (k+2)+C (r k*(1-r (k+1)))*P k := by
    rw [xuSymmetric_recurrence q P hP k,xuEndpoint_norm_ratio q P hP k]
  have he : (X-1)*(X*R (n+1)) =
      (X-1)*(R (n+2)+C (r (n+2)-r (n+1))*R (n+1)+
        C (r (n+1)*(1-r (n+1)))*R n) := by
    rw [show (X-1)*(X*R (n+1)) = X*((X-1)*R (n+1)) by ring,h₀,
      mul_sub,show X*(C (r (n+1))*P (n+1)) = C (r (n+1))*(X*P (n+1)) by ring,hs,hs]
    simp only [mul_add]
    rw [show (X-1)*(C (r (n+2)-r (n+1))*R (n+1)) =
      C (r (n+2)-r (n+1))*((X-1)*R (n+1)) by ring,
      show (X-1)*(C (r (n+1)*(1-r (n+1)))*R n) =
        C (r (n+1)*(1-r (n+1)))*((X-1)*R n) by ring,h₀,h₀,h₀]
    simp only [map_sub,map_mul,map_one]
    ring
  exact mul_left_cancel₀ (show (X-1 : Polynomial ℝ) ≠ 0 by
    simpa only [C_1] using (X_sub_C_ne_zero (1 : ℝ))) he

open Polynomial in
private theorem xuTilted_exists (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) :
    ∃ (p : ℝ → ℕ → Polynomial ℝ) (a b : ℝ → ℕ → ℝ), xuTiltedRecurrence p a b := by
  classical
  choose R hRm hRd hRo hRn using fun q n => xuChristoffel_norm q n (Q q n) (Q q (n+1)) (hQ q n) (hQ q (n+1))
  have hw (q : ℝ) : Continuous (xuTiltedWeight q) :=
    (continuous_const.sub continuous_id).mul (xuWeight_continuous q)
  have hp (q : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < xuTiltedWeight q x :=
    mul_pos (sub_pos.mpr hx.2) (xuWeight_pos q x)
  have hR (q : ℝ) (n : ℕ) : IsMonicOfDegree (R q n) n := ⟨hRd q n,hRm q n⟩
  have hO (q : ℝ) (n : ℕ) (S : Polynomial ℝ) (hS : S.natDegree < n) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (R q n).eval x*S.eval x*xuTiltedWeight q x ∂volume) = 0 := by
    simpa only [xuTiltedWeight,mul_assoc] using hRo q n S hS
  let h := fun q n => ∫ x in Set.Ioo (-1 : ℝ) 1, (R q n).eval x^2*xuTiltedWeight q x ∂volume
  let s := fun q n => Real.sqrt (h q n)
  have hh (q : ℝ) (n : ℕ) : 0 < h q n := xuNorm_pos _ (hw q) (hp q) _ (hRm q n).ne_zero
  have hs (q : ℝ) (n : ℕ) : 0 < s q n := Real.sqrt_pos.2 (hh q n)
  have hss (q : ℝ) (n : ℕ) : s q n^2 = h q n := Real.sq_sqrt (hh q n).le
  let p := fun q n => C (1/s q n)*R q n
  let a := fun q n => if n=0 then 0 else s q n/s q (n-1)
  let b := fun q n => (∫ x in Set.Ioo (-1 : ℝ) 1, x*(R q n).eval x^2*xuTiltedWeight q x ∂volume)/h q n
  have he (q : ℝ) (n : ℕ) (x : ℝ) : (p q n).eval x = (R q n).eval x/s q n := by
    simp only [p,eval_mul,eval_C]; ring
  refine ⟨p,a,b,?_,?_,?_,?_,?_⟩
  · intro q n
    dsimp only [p]
    rw [natDegree_C_mul (one_div_ne_zero (hs q n).ne'),hRd,leadingCoeff_mul,leadingCoeff_C,(hRm q n),mul_one]
    exact ⟨rfl,one_div_pos.mpr (hs q n)⟩
  · intro q i j
    refine ⟨xuIntegral_continuous _ (((p q i).continuous.mul (p q j).continuous).mul (hw q)),?_⟩
    simp_rw [he]
    rw [show (fun x => (R q i).eval x/s q i*((R q j).eval x/s q j)*xuTiltedWeight q x) =
      fun x => ((R q i).eval x*(R q j).eval x*xuTiltedWeight q x)/(s q i*s q j) from funext (fun x => by ring),
      integral_div]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne, mul_comm (s q i)]
      have ho := hO q j (R q i) (by rw [hRd]; exact hij)
      rw [show (fun x => (R q i).eval x*(R q j).eval x*xuTiltedWeight q x) =
        fun x => (R q j).eval x*(R q i).eval x*xuTiltedWeight q x from funext (fun x => by ring),ho,zero_div]
    · simp only [ite_true,← pow_two, hss]
      exact div_self (hh q i).ne'
    · rw [if_neg hij.ne',hO q i (R q j) (by rw [hRd]; exact hij),zero_div]
  · intro q; simp [a]
  · intro q n hn; rw [show a q n = s q n/s q (n-1) by simp [a,show n ≠ 0 by omega]]
    exact div_pos (hs q n) (hs q (n-1))
  · intro q n
    have hr := xuMonic_recurrence _ (hw q) (hp q) (R q) (hR q) (hO q) n
    change X*R q n = R q (n+1)+C (b q n)*R q n+
      (if n=0 then 0 else C (h q n/h q (n-1))*R q (n-1)) at hr
    simp only [p,show X*(C (1/s q n)*R q n) = C (1/s q n)*(X*R q n) by ring,hr,mul_add]
    rw [show a q (n+1)=s q (n+1)/s q n by simp [a]]
    have hu : (s q (n+1)/s q n)*(1/s q (n+1)) = 1/s q n := by
      field_simp [(hs q n).ne',(hs q (n+1)).ne']
    by_cases hn : n=0
    · rw [hn] at hu
      simp only [hn,ite_true,mul_zero,add_zero,← mul_assoc,← C_mul]
      rw [hu,mul_comm (1/s q 0) (b q 0)]
    · simp only [hn,ite_false,← mul_assoc,← C_mul]
      rw [show a q n = s q n/s q (n-1) by simp [a,hn]]
      rw [hu]
      have hl : (1/s q n)*(h q n/h q (n-1)) = (s q n/s q (n-1))*(1/s q (n-1)) := by
        rw [← hss q n,← hss q (n-1)]
        field_simp [(hs q n).ne',(hs q (n-1)).ne'] <;> ring
      rw [hl,mul_comm (1/s q n) (b q n)]
