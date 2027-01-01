module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open MeasureTheory

/-- For $U:\mathbb{R}\to\mathbb{R}$ and real $q$ and $x$, this is $e^{qU(\arccos|x|)}$. It is always
positive and is even in $x$. Lean's $\arccos$ is defined on all of $\mathbb{R}$ and equals $0$ for
arguments at least $1$, so for $|x|\ge 1$ the value is $e^{qU(0)}$. -/
noncomputable def halfAngularWeight (U : ℝ → ℝ) (q x : ℝ) : ℝ :=
  Real.exp (q * U (Real.arccos |x|))

/-- For $U:\mathbb{R}\to\mathbb{R}$, real $q$, a natural number $n$ and a real polynomial $P$, this is
the property that $P$ is monic of degree exactly $n$ and that, for every natural number $k<n$, the
function $P(x)\,x^k\,e^{qU(\arccos|x|)}$ is Lebesgue integrable on $(-1,1)$ with integral $0$. For
$n=0$ the condition on $k$ is empty. -/
noncomputable def halfAngularMonicOrthogonal (U : ℝ → ℝ) (q : ℝ) (n : ℕ) (P : Polynomial ℝ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
  ∀ k : ℕ, k < n →
    IntegrableOn (fun x : ℝ => P.eval x * x ^ k * halfAngularWeight U q x) (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * halfAngularWeight U q x ∂volume) = 0

/-- For a family of real polynomials $Q_{q,n}$ indexed by real $q$ and natural $n$, this is the quotient
$Q_{q,n+1}(1)/Q_{q,n}(1)$ of consecutive values at the point $1$. It is $0$ by convention if
$Q_{q,n}(1)=0$. -/
noncomputable def xuEndpointRatio (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  (Q q (n + 1)).eval 1 / (Q q n).eval 1

/-- For a family of real polynomials $Q_{q,n}$ indexed by real $q$ and natural $n$, this is the real
number $1-2\,Q_{q,n+1}(1)/Q_{q,n}(1)$. If $Q_{q,n}(1)=0$, the quotient is $0$ by convention and the
value is $1$. -/
noncomputable def xuD (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  1 - 2 * xuEndpointRatio Q q n

/-- For $W:\mathbb{R}\to\mathbb{R}$, this is $-W'(0)$, the negative of the two-sided derivative at $0$.
It is $0$ if $W$ is not differentiable at $0$. -/
noncomputable def angularSlope (W : ℝ → ℝ) : ℝ :=
  -(deriv W 0)

/-- For $W:\mathbb{R}\to\mathbb{R}$ and real $v$, this is $W^*(v)=-\sin(v)\,W'(v)$. Here $W'(v)$ is
taken to be $0$ if $W$ is not differentiable at $v$. -/
noncomputable def angularWStar (W : ℝ → ℝ) (v : ℝ) : ℝ :=
  -Real.sin v * deriv W v

/-- For $W:\mathbb{R}\to\mathbb{R}$ and real $v$, this is $\dfrac{(W^*)'(v)-s}{\sin v}$, where
$W^*(v)=-\sin(v)\,W'(v)$ and $s=-W'(0)$. Derivatives that do not exist count as $0$, and the
quotient is $0$ where $\sin v=0$. -/
noncomputable def angularProfileIntegrand (W : ℝ → ℝ) (v : ℝ) : ℝ :=
  (deriv (angularWStar W) v - angularSlope W) / Real.sin v

/-- For $W:\mathbb{R}\to\mathbb{R}$, this is the Lebesgue integral
$\int_0^{\pi/2}\dfrac{(W^*)'(v)+W'(0)}{\sin v}\,dv$ over the open interval $(0,\pi/2)$, where
$W^*(v)=-\sin(v)\,W'(v)$. It is $0$ by convention if the integrand is not integrable there. -/
noncomputable def angularProfileIntegral (W : ℝ → ℝ) : ℝ :=
  ∫ v in Set.Ioo (0 : ℝ) (Real.pi / 2), angularProfileIntegrand W v ∂volume

/-- For $U:\mathbb{R}\to\mathbb{R}$ and a natural number $m$, this is the real number $-U'(0)\,(\log
m+\gamma+4\log 2)+I(U)+U'(\pi/2)\,(1+(-1)^m)$, where $\gamma$ is the Euler–Mascheroni constant and
$I(U)$ is the integral defined by angularProfileIntegral. For $m=0$, Lean takes $\log 0=0$, and
derivatives that do not exist count as $0$. -/
noncomputable def endpointVariationMainTerm (U : ℝ → ℝ) (m : ℕ) : ℝ :=
  angularSlope U * (Real.log (m : ℝ) + Real.eulerMascheroniConstant + 4 * Real.log 2) +
  angularProfileIntegral U + deriv U (Real.pi / 2) * (1 + (-1 : ℝ) ^ m)

def part1 : Prop :=
  ∀ U : ℝ → ℝ,
    (∀ v ∈ Set.Icc (0 : ℝ) (Real.pi / 2), AnalyticAt ℝ U v) →
    IntegrableOn (angularProfileIntegrand U) (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume ∧
    ∃ Q : ℝ → ℕ → Polynomial ℝ,
      (∀ (q : ℝ) (m : ℕ), halfAngularMonicOrthogonal U q m (Q q m) ∧ 0 < (Q q m).eval 1) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ m : ℕ, 2 ≤ m →
          DifferentiableAt ℝ (fun q : ℝ => xuD Q q m) 0 ∧
          |deriv (fun q : ℝ => xuD Q q m) 0 - endpointVariationMainTerm U m / (2 * Real.pi * (m : ℝ) ^ 2)| ≤
            C * (Real.log (m : ℝ) / (m : ℝ) ^ 3)


end
public section
open MeasureTheory

noncomputable def evenAngularWeight (W : ℝ → ℝ) (q x : ℝ) : ℝ :=
  Real.exp (q * W (Real.arccos x))

noncomputable def evenAngularMonicOrthogonal (W : ℝ → ℝ) (q : ℝ) (n : ℕ) (P : Polynomial ℝ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
  ∀ k : ℕ, k < n →
    IntegrableOn (fun x : ℝ => P.eval x * x ^ k * evenAngularWeight W q x) (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * evenAngularWeight W q x ∂volume) = 0

private def XuCont (W : ℝ → ℝ) : Prop :=
  ContinuousOn W (Set.Icc 0 Real.pi)

private def XuSymm (W : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 Real.pi, W (Real.pi - t) = W t

private noncomputable def xuJStar (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  angularProfileIntegrand W (Real.arccos x)

private theorem xuWeight_pos {U₀ : ℝ → ℝ} (q x : ℝ) : 0 < evenAngularWeight U₀ q x := by
  exact Real.exp_pos _

private theorem xuWeight_continuous {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (q : ℝ) : Continuous (evenAngularWeight U₀ q) := by
  exact Real.continuous_exp.comp (continuous_const.mul
    ((Fact.out : XuCont U₀).comp_continuous Real.continuous_arccos
      (fun x => ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩)))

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
private theorem xuOrthogonal_lower {U₀ : ℝ → ℝ} {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : ∀ k : ℕ, k < n →
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * evenAngularWeight U₀ q x ∂volume) = 0)
    (R : Polynomial ℝ) (hR : R.natDegree < n) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * R.eval x * evenAngularWeight U₀ q x ∂volume = 0 := by
  have hsum (x : ℝ) : R.eval x = ∑ k ∈ Finset.range n, R.coeff k * x ^ k := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' hR]
    simp [eval_finsetSum]
  calc
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
        ∑ k ∈ Finset.range n, R.coeff k * (P.eval x * x ^ k * evenAngularWeight U₀ q x) ∂volume := by
        congr 1; ext x
        rw [hsum, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl
        intro k hk; ring
    _ = ∑ k ∈ Finset.range n, R.coeff k *
          (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * evenAngularWeight U₀ q x ∂volume) := by
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · intro k hk
          exact (hP k (Finset.mem_range.mp hk)).1.const_mul _
    _ = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [(hP k (Finset.mem_range.mp hk)).2, mul_zero]

open Polynomial in
private theorem xuOrthogonal_unique {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] {q : ℝ} {n : ℕ} {P R : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ q n P) (hR : evenAngularMonicOrthogonal U₀ q n R) : P = R := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_monic_natDegree_zero hP.1 hP.2.1,
      eq_one_of_monic_natDegree_zero hR.1 hR.2.1]
  · have hp : IsMonicOfDegree P n := ⟨hP.2.1, hP.1⟩
    have hr : IsMonicOfDegree R n := ⟨hR.2.1, hR.1⟩
    have hd := hp.natDegree_sub_lt hn hr; let S := P - R
    have h1 := (xuOrthogonal_lower (U₀ := U₀)) hP.2.2 S hd; have h2 := (xuOrthogonal_lower (U₀ := U₀)) hR.2.2 S hd
    have hi : ∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x ^ 2 * evenAngularWeight U₀ q x ∂volume = 0 := by
      have he : (fun x : ℝ => S.eval x ^ 2 * evenAngularWeight U₀ q x) =
          fun x => P.eval x * S.eval x * evenAngularWeight U₀ q x - R.eval x * S.eval x * evenAngularWeight U₀ q x := by
        ext x; simp [S]
        ring
      rw [he, integral_sub, h1, h2, sub_zero]
      · apply xuIntegral_continuous
        exact (P.continuous.mul S.continuous).mul ((xuWeight_continuous (U₀ := U₀)) q)
      · apply xuIntegral_continuous
        exact (R.continuous.mul S.continuous).mul ((xuWeight_continuous (U₀ := U₀)) q)
    by_contra hne
    have hs : S ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot S hs
    have hp' := xuIntegral_pos (fun x => S.eval x ^ 2 * evenAngularWeight U₀ q x)
      ((S.continuous.pow 2).mul ((xuWeight_continuous (U₀ := U₀)) q))
      (fun y hy => mul_nonneg (sq_nonneg _) ((xuWeight_pos (U₀ := U₀)) q y).le)
      ⟨x, hx, mul_pos (sq_pos_of_ne_zero hxs) ((xuWeight_pos (U₀ := U₀)) q x)⟩
    linarith

open Polynomial in
private theorem xuOrthogonal_no_root_right {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ q n P) {a : ℝ} (ha : 1 ≤ a) :
    P.eval a ≠ 0 := by
  intro hz; obtain ⟨R, hR⟩ := (dvd_iff_isRoot).2 (show P.IsRoot a from hz)
  have hr : R ≠ 0 := by
    intro h; exact hP.1.ne_zero (by rw [hR, h, mul_zero])
  have hd : R.natDegree < n := by
    rw [← hP.2.1, hR, natDegree_mul (X_sub_C_ne_zero a) hr, natDegree_X_sub_C]; omega
  have h0 := (xuOrthogonal_lower (U₀ := U₀)) hP.2.2 R hd
  have he : (fun x : ℝ => (a - x) * R.eval x ^ 2 * evenAngularWeight U₀ q x) =
      fun x => -(P.eval x * R.eval x * evenAngularWeight U₀ q x) := by
    ext x
    conv_rhs => rw [hR]
    simp; ring
  have hzero : ∫ x in Set.Ioo (-1 : ℝ) 1, (a - x) * R.eval x ^ 2 * evenAngularWeight U₀ q x ∂volume = 0 := by
    rw [he, integral_neg, h0, neg_zero]
  obtain ⟨x, hx, hxs⟩ := xuExists_nonroot R hr
  have hpos := xuIntegral_pos (fun x => (a - x) * R.eval x ^ 2 * evenAngularWeight U₀ q x)
    (((continuous_const.sub continuous_id).mul (R.continuous.pow 2)).mul ((xuWeight_continuous (U₀ := U₀)) q))
    (fun y hy => mul_nonneg (mul_nonneg (by linarith [hy.2]) (sq_nonneg _)) ((xuWeight_pos (U₀ := U₀)) q y).le)
    ⟨x, hx, mul_pos (mul_pos (by linarith [hx.2]) (sq_pos_of_ne_zero hxs)) ((xuWeight_pos (U₀ := U₀)) q x)⟩
  linarith

open Polynomial in
private theorem xuOrthogonal_endpoint_pos {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ q n P) : 0 < P.eval 1 := by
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
    exact (xuOrthogonal_no_root_right (U₀ := U₀)) hP ha.1 hzero

open Polynomial in
private theorem xuOrthogonal_exists {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (q : ℝ) (n : ℕ) :
    ∃ P : Polynomial ℝ, evenAngularMonicOrthogonal U₀ q n P := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by simp [evenAngularMonicOrthogonal]⟩
  have hi (P : Polynomial ℝ) (k : ℕ) :
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume :=
    xuIntegral_continuous _ ((P.continuous.mul (continuous_id.pow k)).mul ((xuWeight_continuous (U₀ := U₀)) q))
  let B : Polynomial ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun P i => ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ (i : ℕ) * evenAngularWeight U₀ q x ∂volume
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
        (∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ k * evenAngularWeight U₀ q x ∂volume) = 0 :=
      congrFun hv ⟨k, hk⟩
    have h0 := (xuOrthogonal_lower (U₀ := U₀)) (fun k hk => ⟨hi (S v) k, hz k hk⟩) (S v) (hs v)
    by_contra hne
    have hS : S v ≠ 0 := by
      intro h; apply hne
      apply hsinj; simpa using h
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot (S v) hS
    have hp := xuIntegral_pos (fun x => (S v).eval x * (S v).eval x * evenAngularWeight U₀ q x)
      (((S v).continuous.mul (S v).continuous).mul ((xuWeight_continuous (U₀ := U₀)) q))
      (fun y hy => mul_nonneg (mul_self_nonneg _) ((xuWeight_pos (U₀ := U₀)) q y).le)
      ⟨x, hx, mul_pos (mul_self_pos.mpr hxs) ((xuWeight_pos (U₀ := U₀)) q x)⟩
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
private theorem xuRodrigues_endpoint {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (n : ℕ) :
    ∃ P : Polynomial ℝ, evenAngularMonicOrthogonal U₀ 0 n P ∧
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
  have hweight : ∀ x : ℝ, evenAngularWeight U₀ 0 x = 1 := by
    intro x; simp [evenAngularWeight]
  have horth : evenAngularMonicOrthogonal U₀ 0 n P := by
    refine ⟨hPm.monic, hPm.natDegree_eq, ?_⟩; intro k hk
    refine ⟨xuIntegral_continuous _ ((P.continuous.mul (continuous_id.pow k)).mul ((xuWeight_continuous (U₀ := U₀)) 0)), ?_⟩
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
private theorem xuLegendre_endpoint {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] {n : ℕ} {P : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ 0 n P) :
    P.eval 1 = 2 ^ n * (n.factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ) := by
  obtain ⟨R, hR, he⟩ := (xuRodrigues_endpoint (U₀ := U₀)) n; rw [(xuOrthogonal_unique (U₀ := U₀)) hP hR, he]

private theorem xuD_zero {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q 0 n)) (n : ℕ) :
    xuD Q 0 n = -1 / (2 * (n : ℝ) + 1) := by
  unfold xuD xuEndpointRatio
  rw [(xuLegendre_endpoint (U₀ := U₀)) (hQ (n + 1)), (xuLegendre_endpoint (U₀ := U₀)) (hQ n),
    show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ (2 * n + 1),
    Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ]
  push_cast; have hn : 0 < (n.factorial : ℝ) := by positivity
  have hm : 0 < ((2 * n).factorial : ℝ) := by positivity
  field_simp; ring

private theorem xuMoment_smooth {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (k : ℕ) :
    ContDiff ℝ 2 (fun q : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k * evenAngularWeight U₀ q x ∂volume) := by
  let g : ℝ → ℝ × ℝ := fun x => (x, Real.log (evenAngularWeight U₀ 1 x))
  have hg : Continuous g := continuous_id.prodMk (((xuWeight_continuous (U₀ := U₀)) 1).log
    (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne'))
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
      fun q : ℝ => ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k * evenAngularWeight U₀ q x ∂volume := by
    ext q; rw [Measure.restrict_eq_self_of_ae_mem hae]
    rw [show μ = Measure.map g μ₀ from rfl, integral_map hg.measurable.aemeasurable]
    · congr 1
      ext x; dsimp [F, g, evenAngularWeight]
      simp [Real.log_exp]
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
private theorem xuEndpoint_smooth {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, evenAngularMonicOrthogonal U₀ q n (Q q n)) (n : ℕ) :
    ContDiff ℝ 2 (fun q => (Q q n).eval 1) := by
  classical
  by_cases hn : n = 0
  · subst n
    have h : ∀ q, Q q 0 = 1 := fun q =>
      eq_one_of_monic_natDegree_zero (hQ q 0).1 (hQ q 0).2.1
    simp_rw [h, eval_one]; exact contDiff_const
  let mom (q : ℝ) (k : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k * evenAngularWeight U₀ q x ∂volume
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
      IntegrableOn (fun x : ℝ => P.eval x * x ^ k * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume :=
    xuIntegral_continuous _ ((P.continuous.mul (continuous_id.pow k)).mul ((xuWeight_continuous (U₀ := U₀)) q))
  have hmul (q : ℝ) (v : Fin n → ℝ) (i : Fin n) :
      (M q).mulVec v i = ∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ (i : ℕ) * evenAngularWeight U₀ q x ∂volume := by
    simp_rw [Matrix.mulVec, dotProduct, M, mom, hev, Finset.sum_mul]; rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj; rw [← integral_mul_const]
      congr 1; ext x
      rw [pow_add]; ring
    · intro j hj
      apply xuIntegral_continuous
      exact (((continuous_const.mul (continuous_id.pow _)).mul (continuous_id.pow _)).mul
        ((xuWeight_continuous (U₀ := U₀)) q))
  have hinj (q : ℝ) : Function.Injective (M q).mulVec := by
    change Function.Injective (M q).mulVecLin; refine (injective_iff_map_eq_zero (M q).mulVecLin).2 ?_
    intro v hv
    have hz (k : ℕ) (hk : k < n) :
        (∫ x in Set.Ioo (-1 : ℝ) 1, (S v).eval x * x ^ k * evenAngularWeight U₀ q x ∂volume) = 0 := by
      rw [← hmul q v ⟨k,hk⟩]; exact congrFun hv ⟨k,hk⟩
    have h0 := (xuOrthogonal_lower (U₀ := U₀)) (fun k hk => ⟨hi q (S v) k, hz k hk⟩) (S v) (hs v)
    by_contra hne
    have hS : S v ≠ 0 := by
      intro h; apply hne
      apply hsinj; simpa [S, E] using h
    obtain ⟨x, hx, hxs⟩ := xuExists_nonroot (S v) hS
    have hp := xuIntegral_pos (fun x => (S v).eval x * (S v).eval x * evenAngularWeight U₀ q x)
      (((S v).continuous.mul (S v).continuous).mul ((xuWeight_continuous (U₀ := U₀)) q))
      (fun y hy => mul_nonneg (mul_self_nonneg _) ((xuWeight_pos (U₀ := U₀)) q y).le)
      ⟨x, hx, mul_pos (mul_self_pos.mpr hxs) ((xuWeight_pos (U₀ := U₀)) q x)⟩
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
      have hInt : Integrable (fun x : ℝ => x ^ n * x ^ (i : ℕ) * evenAngularWeight U₀ q x)
          (volume.restrict (Set.Ioo (-1) 1)) :=
        xuIntegral_continuous _ (((continuous_id.pow n).mul (continuous_id.pow (i : ℕ))).mul ((xuWeight_continuous (U₀ := U₀)) q))
      rw [integral_sub (hi q (Q q n) i) hInt, ((hQ q n).2.2 i i.isLt).2, zero_sub]; simp only [b, mom, pow_add]
    have hvc : v = c q := hinj q (hv.trans (hc q).symm); have h := hev v 1
    rw [hSr, hvc] at h; simp [R] at h
    linarith
  have hM (i j : Fin n) : ContDiff ℝ 2 (fun q => M q i j) := (xuMoment_smooth (U₀ := U₀)) _
  have hb (i : Fin n) : ContDiff ℝ 2 (fun q => b q i) := ((xuMoment_smooth (U₀ := U₀)) _).neg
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

private theorem xuD_smooth {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, evenAngularMonicOrthogonal U₀ q n (Q q n)) (n : ℕ) :
    ContDiff ℝ 2 (fun q => xuD Q q n) := by
  unfold xuD xuEndpointRatio
  exact contDiff_const.sub (contDiff_const.mul
    (((xuEndpoint_smooth (U₀ := U₀)) Q hQ (n+1)).div ((xuEndpoint_smooth (U₀ := U₀)) Q hQ n)
      (fun q => ((xuOrthogonal_endpoint_pos (U₀ := U₀)) (hQ q n)).ne')))

open Polynomial in
private theorem xuChristoffel_norm {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (q : ℝ) (n : ℕ) (P T : Polynomial ℝ)
    (hP : evenAngularMonicOrthogonal U₀ q n P) (hT : evenAngularMonicOrthogonal U₀ q (n + 1) T) :
    ∃ R : Polynomial ℝ, R.Monic ∧ R.natDegree = n ∧
      (∀ S : Polynomial ℝ, S.natDegree < n →
        ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1 - x) * evenAngularWeight U₀ q x ∂volume = 0) ∧
      (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x ^ 2 * (1 - x) * evenAngularWeight U₀ q x ∂volume) =
        (T.eval 1 / P.eval 1) * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * evenAngularWeight U₀ q x ∂volume) := by
  let r := T.eval 1 / P.eval 1; let F := T - C r * P
  have hp1 : P.eval 1 ≠ 0 := ((xuOrthogonal_endpoint_pos (U₀ := U₀)) hP).ne'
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
      (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1 - x) * evenAngularWeight U₀ q x ∂volume) =
        r * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * S.eval x * evenAngularWeight U₀ q x ∂volume) := by
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
          r * (P.eval x * S.eval x * evenAngularWeight U₀ q x) - T.eval x * S.eval x * evenAngularWeight U₀ q x ∂volume := by
        congr 1; ext x
        calc
          _ = ((1 - x) * R.eval x) * S.eval x * evenAngularWeight U₀ q x := by ring
          _ = _ := by rw [he]; ring
      _ = _ := by
        have h1 : IntegrableOn (fun x : ℝ => P.eval x * S.eval x * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume :=
          xuIntegral_continuous _ ((P.continuous.mul S.continuous).mul ((xuWeight_continuous (U₀ := U₀)) q))
        have h2 : IntegrableOn (fun x : ℝ => T.eval x * S.eval x * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume :=
          xuIntegral_continuous _ ((T.continuous.mul S.continuous).mul ((xuWeight_continuous (U₀ := U₀)) q))
        rw [integral_sub (h1.const_mul r) h2, integral_const_mul, (xuOrthogonal_lower (U₀ := U₀)) hT.2.2 S (by omega), sub_zero]
  refine ⟨R, hRm, hRd, ?_, ?_⟩
  · intro S hS
    rw [hpair S hS.le, (xuOrthogonal_lower (U₀ := U₀)) hP.2.2 S hS, mul_zero]
  have hPR :
      (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * R.eval x * evenAngularWeight U₀ q x ∂volume) =
        ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * P.eval x * evenAngularWeight U₀ q x ∂volume := by
    by_cases hn : n = 0
    · rw [eq_one_of_monic_natDegree_zero hRm (hRd.trans hn),
        eq_one_of_monic_natDegree_zero hP.1 (hP.2.1.trans hn)]
    · have hdiff : (R-P).natDegree < n :=
        (show IsMonicOfDegree R n from ⟨hRd,hRm⟩).natDegree_sub_lt hn
          (show IsMonicOfDegree P n from ⟨hP.2.1,hP.1⟩)
      have hzero := (xuOrthogonal_lower (U₀ := U₀)) hP.2.2 (R-P) hdiff; simp only [eval_sub, mul_sub, sub_mul] at hzero
      have h1 : IntegrableOn (fun x : ℝ => P.eval x * R.eval x * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume :=
        xuIntegral_continuous _ ((P.continuous.mul R.continuous).mul ((xuWeight_continuous (U₀ := U₀)) q))
      have h2 : IntegrableOn (fun x : ℝ => P.eval x * P.eval x * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume :=
        xuIntegral_continuous _ ((P.continuous.mul P.continuous).mul ((xuWeight_continuous (U₀ := U₀)) q))
      rw [integral_sub h1 h2] at hzero; exact sub_eq_zero.mp hzero
  simp only [pow_two]; rw [hpair R hRd.le, hPR]

private theorem xuWeight_zero {U₀ : ℝ → ℝ} (x : ℝ) : evenAngularWeight U₀ 0 x = 1 := by
  simp [evenAngularWeight]

private theorem xuWeight_even {U₀ : ℝ → ℝ} [Fact (XuSymm U₀)] (q x : ℝ) : evenAngularWeight U₀ q (-x) = evenAngularWeight U₀ q x := by
  unfold evenAngularWeight
  rw [Real.arccos_neg, (Fact.out : XuSymm U₀) _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩]

private theorem xuIntegral_reflect (f : ℝ → ℝ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, f (-x) ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume := by
  simp only [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp

open Polynomial in
private theorem xuOrthogonal_parity {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ q n P) (x : ℝ) :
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
  have hR : evenAngularMonicOrthogonal U₀ q n R := by
    refine ⟨hm, hd, ?_⟩; intro k hk
    refine ⟨xuIntegral_continuous _ ((R.continuous.mul (continuous_id.pow k)).mul
      ((xuWeight_continuous (U₀ := U₀)) q)), ?_⟩
    have he : (fun x : ℝ => R.eval x * x ^ k * evenAngularWeight U₀ q x) =
        fun x => ((-1 : ℝ)^n * (-1 : ℝ)^k) * (P.eval (-x) * (-x)^k * evenAngularWeight U₀ q (-x)) := by
      ext y; simp only [R, eval_mul, eval_C, eval_comp, eval_neg, eval_X, (xuWeight_even (U₀ := U₀))]
      rw [neg_pow]; ring_nf
      rw [Nat.mul_comm k 2, pow_mul]; norm_num
    rw [he, integral_const_mul, xuIntegral_reflect (fun a => P.eval a * a ^ k * evenAngularWeight U₀ q a),
      (hP.2.2 k hk).2, mul_zero]
  have h := congrArg (eval (-x)) ((xuOrthogonal_unique (U₀ := U₀)) hR hP); simpa [R] using h.symm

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
private theorem xuLegendre_equation {U₀ : ℝ → ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ 0 n P) :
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
    simpa only [(xuWeight_zero (U₀ := U₀)),mul_one] using (xuOrthogonal_lower (U₀ := U₀)) hP.2.2 R hr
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

private theorem xuWeight_hasDerivAt {U₀ : ℝ → ℝ} (q x : ℝ) :
    HasDerivAt (fun t => evenAngularWeight U₀ t x) (Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x) q := by
  simpa [evenAngularWeight, Real.log_exp, mul_comm] using (((hasDerivAt_id q).mul_const (U₀ (Real.arccos x))).exp)

private theorem xuWeight_joint_continuous {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] :
    Continuous (fun p : ℝ × ℝ => evenAngularWeight U₀ p.1 p.2) := by
  have he (q x : ℝ) : evenAngularWeight U₀ q x = Real.exp (q * Real.log (evenAngularWeight U₀ 1 x)) := by
    simp [evenAngularWeight, Real.log_exp]
  rw [show (fun p : ℝ × ℝ => evenAngularWeight U₀ p.1 p.2) =
    fun p => Real.exp (p.1 * Real.log (evenAngularWeight U₀ 1 p.2)) from funext (fun p => he p.1 p.2)]
  exact Real.continuous_exp.comp (continuous_fst.mul
    ((((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne')).comp continuous_snd))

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
private theorem xuAffine_coeff_smooth {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (a b : ℝ) (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hO : ∀ q (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x * R.eval x * (a+b*x) * evenAngularWeight U₀ q x ∂volume = 0)
    (k : ℕ) : ContDiff ℝ 2 (fun q => (P q).coeff k) := by
  classical
  by_cases hk : k < n
  · let w (q x : ℝ) := (a+b*x)*evenAngularWeight U₀ q x
    have hw (q : ℝ) : Continuous (w q) :=
      (continuous_const.add (continuous_const.mul continuous_id)).mul ((xuWeight_continuous (U₀ := U₀)) q)
    let mom (q : ℝ) (j : ℕ) := ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ j * w q x ∂volume
    have hmom (j : ℕ) : ContDiff ℝ 2 (fun q => mom q j) := by
      have he (q : ℝ) : mom q j =
          a * (∫ x in Set.Ioo (-1 : ℝ) 1, x ^ j * evenAngularWeight U₀ q x ∂volume) +
          b * (∫ x in Set.Ioo (-1 : ℝ) 1, x ^ (j+1) * evenAngularWeight U₀ q x ∂volume) := by
        have hi (l : ℕ) : IntegrableOn (fun x : ℝ => x ^ l * evenAngularWeight U₀ q x) (Set.Ioo (-1) 1) volume :=
          xuIntegral_continuous _ ((continuous_id.pow l).mul ((xuWeight_continuous (U₀ := U₀)) q))
        calc
          _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
              a * (x ^ j * evenAngularWeight U₀ q x) + b * (x ^ (j+1) * evenAngularWeight U₀ q x) ∂volume := by
            change (∫ x in Set.Ioo (-1 : ℝ) 1, x ^ j * w q x ∂volume) = _; congr 1
            ext x; simp only [w,pow_succ]
            ring
          _ = _ := by rw [integral_add ((hi j).const_mul a) ((hi (j+1)).const_mul b),
                            integral_const_mul, integral_const_mul]
      simp_rw [he]; exact (contDiff_const.mul ((xuMoment_smooth (U₀ := U₀)) j)).add (contDiff_const.mul ((xuMoment_smooth (U₀ := U₀)) (j+1)))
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
        (fun y hy => mul_nonneg (mul_self_nonneg _) (mul_pos (hp y hy) ((xuWeight_pos (U₀ := U₀)) q y)).le)
        ⟨x,hx,mul_pos (mul_self_pos.mpr hxs) (mul_pos (hp x hx) ((xuWeight_pos (U₀ := U₀)) q x))⟩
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
            fun x => (P q).eval x * x^(i : ℕ)*(a+b*x)*evenAngularWeight U₀ q x from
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
private theorem xuAffine_norm_hasDerivAt {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (a b : ℝ)
    (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (n : ℕ) (P : ℝ → Polynomial ℝ)
    (hP : ∀ q, IsMonicOfDegree (P q) n)
    (hO : ∀ q (R : Polynomial ℝ), R.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x * R.eval x * (a+b*x) * evenAngularWeight U₀ q x ∂volume = 0)
    (q : ℝ) :
    HasDerivAt (fun t => ∫ x in Set.Ioo (-1 : ℝ) 1, (P t).eval x ^ 2 * (a+b*x) * evenAngularWeight U₀ t x ∂volume)
      (∫ x in Set.Ioo (-1 : ℝ) 1, (P q).eval x ^ 2 * (a+b*x) *
        Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x ∂volume) q := by
  let c (i : ℕ) (t : ℝ) := (P t).coeff i
  let V (t x : ℝ) := ∑ i ∈ Finset.range n, deriv (c i) t * x ^ i
  let E (t x : ℝ) := (P t).eval x
  have hc (i : ℕ) : ContDiff ℝ 2 (c i) :=
    (xuAffine_coeff_smooth (U₀ := U₀)) a b hp n P hP hO i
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
  let F (t x : ℝ) := E t x ^ 2 * (a+b*x) * evenAngularWeight U₀ t x
  let G (t x : ℝ) := 2 * E t x * V t x * (a+b*x) * evenAngularWeight U₀ t x +
      E t x ^ 2 * (a+b*x) * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ t x
  have hA : Continuous (fun p : ℝ × ℝ => a+b*p.2) := continuous_const.add (continuous_const.mul continuous_snd)
  have hlog : Continuous (fun p : ℝ × ℝ => Real.log (evenAngularWeight U₀ 1 p.2)) :=
    (((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne')).comp continuous_snd
  have hd := xuIntegral_hasDerivAt F G
    (((hEc.pow 2).mul hA).mul (xuWeight_joint_continuous (U₀ := U₀)))
    (((((continuous_const.mul hEc).mul hVc).mul hA).mul (xuWeight_joint_continuous (U₀ := U₀))).add
      ((((hEc.pow 2).mul hA).mul hlog).mul (xuWeight_joint_continuous (U₀ := U₀))))
    (fun t x => by
      have h := (((hEd t x).pow 2).mul_const (a+b*x)).mul ((xuWeight_hasDerivAt (U₀ := U₀)) t x)
      convert h using 1
      dsimp [F,G]
      ring) q
  have hzero : (∫ x in Set.Ioo (-1 : ℝ) 1, E q x * V q x * (a+b*x)*evenAngularWeight U₀ q x ∂volume) = 0 := by
    by_cases hn : n = 0
    · simp [V,hn]
    · let R : Polynomial ℝ := ∑ i ∈ Finset.range n, C (deriv (c i) q) * X^i
      have hr : R.natDegree < n := by
        apply Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn); apply natDegree_sum_le_of_forall_le
        intro i hi; exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
      have heR (x : ℝ) : R.eval x = V q x := by simp [R,V,eval_finsetSum]
      simpa only [E,heR] using hO q R hr
  have heG : (∫ x in Set.Ioo (-1 : ℝ) 1, G q x ∂volume) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, E q x ^ 2 * (a+b*x) * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x ∂volume := by
    have h1 : Integrable (fun x => E q x * V q x * (a+b*x)*evenAngularWeight U₀ q x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      xuIntegral_continuous _ ((((hEc.comp (continuous_const.prodMk continuous_id)).mul
        (hVc.comp (continuous_const.prodMk continuous_id))).mul
        (continuous_const.add (continuous_const.mul continuous_id))).mul ((xuWeight_continuous (U₀ := U₀)) q))
    have h2 : Integrable (fun x => E q x ^ 2 * (a+b*x) * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      xuIntegral_continuous _ (((((hEc.comp (continuous_const.prodMk continuous_id)).pow 2).mul
        (continuous_const.add (continuous_const.mul continuous_id))).mul
        (((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne'))).mul ((xuWeight_continuous (U₀ := U₀)) q))
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1, 2*(E q x * V q x * (a+b*x)*evenAngularWeight U₀ q x) +
        E q x ^ 2 * (a+b*x) * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x ∂volume := by
        congr 1; ext x
        dsimp [G]; ring
      _ = _ := by rw [integral_add (h1.const_mul 2) h2, integral_const_mul, hzero, mul_zero, zero_add]
  rw [heG] at hd; exact hd

open Polynomial in
private theorem xuD_norm_variation {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, evenAngularMonicOrthogonal U₀ q n (Q q n)) (n : ℕ) :
    ∃ R : ℝ → Polynomial ℝ,
      (∀ q, IsMonicOfDegree (R q) n ∧
        ∀ S : Polynomial ℝ, S.natDegree < n →
          ∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x * S.eval x * (1-x) * evenAngularWeight U₀ q x ∂volume = 0) ∧
      ∀ q : ℝ,
        deriv (fun t => xuD Q t n) q =
          -2 * xuEndpointRatio Q q n *
            ((∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x ^ 2 * (1-x) * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x ∂volume) /
              (∫ x in Set.Ioo (-1 : ℝ) 1, (R q).eval x ^ 2 * (1-x) * evenAngularWeight U₀ q x ∂volume) -
             (∫ x in Set.Ioo (-1 : ℝ) 1, (Q q n).eval x ^ 2 * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ q x ∂volume) /
              (∫ x in Set.Ioo (-1 : ℝ) 1, (Q q n).eval x ^ 2 * evenAngularWeight U₀ q x ∂volume)) := by
  choose R hm hd ho hn using fun q => (xuChristoffel_norm (U₀ := U₀)) q n (Q q n) (Q q (n+1)) (hQ q n) (hQ q (n+1))
  refine ⟨R,fun q => ⟨⟨hd q,hm q⟩,ho q⟩,?_⟩; intro q
  let h₀ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (Q t n).eval x ^ 2 * evenAngularWeight U₀ t x ∂volume
  let h₁ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (R t).eval x ^ 2 * (1-x) * evenAngularWeight U₀ t x ∂volume
  let I₀ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (Q t n).eval x ^ 2 * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ t x ∂volume
  let I₁ (t : ℝ) := ∫ x in Set.Ioo (-1 : ℝ) 1, (R t).eval x ^ 2 * (1-x) * Real.log (evenAngularWeight U₀ 1 x) * evenAngularWeight U₀ t x ∂volume
  have hr (t : ℝ) : h₁ t = xuEndpointRatio Q t n * h₀ t := hn t
  have hp₀ (t : ℝ) : 0 < h₀ t := by
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot (Q t n) (hQ t n).1.ne_zero
    exact xuIntegral_pos _ (((Q t n).continuous.pow 2).mul ((xuWeight_continuous (U₀ := U₀)) t))
      (fun y _ => mul_nonneg (sq_nonneg _) ((xuWeight_pos (U₀ := U₀)) t y).le)
      ⟨x,hx,mul_pos (sq_pos_of_ne_zero hxs) ((xuWeight_pos (U₀ := U₀)) t x)⟩
  have hp₁ (t : ℝ) : 0 < h₁ t := by
    rw [hr]
    exact mul_pos (div_pos ((xuOrthogonal_endpoint_pos (U₀ := U₀)) (hQ t (n+1)))
      ((xuOrthogonal_endpoint_pos (U₀ := U₀)) (hQ t n))) (hp₀ t)
  have hD₀ : HasDerivAt h₀ (I₀ q) q := by
    simpa only [h₀,I₀,zero_mul,add_zero,mul_one] using
      (xuAffine_norm_hasDerivAt (U₀ := U₀)) 1 0 (by intro x hx; norm_num) n (fun t => Q t n)
        (fun t => ⟨(hQ t n).2.1,(hQ t n).1⟩)
        (fun t S hS => by simpa using (xuOrthogonal_lower (U₀ := U₀)) (hQ t n).2.2 S hS) q
  have hD₁ : HasDerivAt h₁ (I₁ q) q := by
    simpa only [h₁,I₁,neg_one_mul,← sub_eq_add_neg] using
      (xuAffine_norm_hasDerivAt (U₀ := U₀)) 1 (-1) (by intro x hx; linarith [hx.2]) n R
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
private theorem xuLegendre_raise {U₀ : ℝ → ℝ} {n : ℕ} {P T : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ 0 n P) (hT : evenAngularMonicOrthogonal U₀ 0 (n+1) T) :
    C ((n : ℝ)+1) * X * P - (1-X^2)*P.derivative = C (2*(n : ℝ)+1)*T := by
  let D : Polynomial ℝ := 1-X^2; let A := C ((n : ℝ)+1)
  let B := C (2*(n : ℝ)+1); let F := A*X*P-D*P.derivative
  have hn := hP.2.1; have hD : D.derivative = -C 2 * X := by simp [D,derivative_pow]
  have hL : (D*P.derivative).derivative = C (-(n : ℝ)*(n+1))*P := (xuLegendre_equation (U₀ := U₀)) hP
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
    rw [show B = C (2*(n : ℝ)+1) from rfl,he,derivative_C_mul]; have ht := (xuLegendre_equation (U₀ := U₀)) hT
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
private theorem xuLegendre_norm {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] {n : ℕ} {P T : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ 0 n P) (hT : evenAngularMonicOrthogonal U₀ 0 (n+1) T) :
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
      simpa only [(xuWeight_zero (U₀ := U₀)),mul_one] using (xuOrthogonal_lower (U₀ := U₀)) hP.2.2 S hd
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
    simpa only [(xuWeight_zero (U₀ := U₀)),mul_one,one_mul,mul_comm] using
      (xuOrthogonal_lower (U₀ := U₀)) hT.2.2 P.derivative (by have hh := natDegree_derivative_le P; omega)
  rw [he,hzero,sub_zero,show P.eval (-1) = (-1 : ℝ)^n * P.eval 1 from (xuOrthogonal_parity (U₀ := U₀)) hP 1,
    show T.eval (-1) = (-1 : ℝ)^(n+1) * T.eval 1 from (xuOrthogonal_parity (U₀ := U₀)) hT 1,pow_succ] at hparts
  have hpar : ((-1 : ℝ)^n)*(-1)^n = 1 := by rw [← pow_add,← two_mul,pow_mul]; norm_num
  have hparts' : ((n : ℝ)+1) * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 ∂volume) =
      2 * P.eval 1 * T.eval 1 := by
    calc
      _ = P.eval 1 * T.eval 1 - ((-1 : ℝ)^n * P.eval 1) *
          (((-1 : ℝ)^n * (-1)) * T.eval 1) := hparts
      _ = _ := by ring_nf; rw [Nat.mul_comm n 2,pow_mul]; norm_num; ring
  have hr : T.eval 1 / P.eval 1 = ((n : ℝ)+1)/(2*(n : ℝ)+1) := by
    rw [(xuLegendre_endpoint (U₀ := U₀)) hP,(xuLegendre_endpoint (U₀ := U₀)) hT,
      show 2*(n+1) = 2*n+1+1 by omega,Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),
      Nat.factorial_succ n,pow_succ]
    push_cast; field_simp
    ring
  have hpos := (xuOrthogonal_endpoint_pos (U₀ := U₀)) hP
  have hr' := (div_eq_div_iff hpos.ne' (by positivity : 2*(n : ℝ)+1 ≠ 0)).mp hr
  apply (mul_left_cancel₀ (by positivity : (n : ℝ)+1 ≠ 0))
  rw [hparts']; field_simp
  nlinarith [congrArg (fun t : ℝ => 2*P.eval 1*t) hr']

open Polynomial in
private theorem xuAffine_unique {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (a b : ℝ) (hp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < a+b*x)
    (q : ℝ) (n : ℕ) (P R : Polynomial ℝ)
    (hP : IsMonicOfDegree P n) (hR : IsMonicOfDegree R n)
    (hO : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * S.eval x * (a+b*x) * evenAngularWeight U₀ q x ∂volume = 0)
    (hO' : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (a+b*x) * evenAngularWeight U₀ q x ∂volume = 0) :
    P = R := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_monic_natDegree_zero hP.monic hP.natDegree_eq,
      eq_one_of_monic_natDegree_zero hR.monic hR.natDegree_eq]
  · let S := P-R
    have hd : S.natDegree < n := hP.natDegree_sub_lt hn hR; have h₁ := hO S hd
    have h₂ := hO' S hd
    have hi (A : Polynomial ℝ) : Integrable (fun x => A.eval x*S.eval x*(a+b*x)*evenAngularWeight U₀ q x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      xuIntegral_continuous _ (((A.continuous.mul S.continuous).mul
        (continuous_const.add (continuous_const.mul continuous_id))).mul ((xuWeight_continuous (U₀ := U₀)) q))
    have hz : (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x ^ 2*(a+b*x)*evenAngularWeight U₀ q x ∂volume) = 0 := by
      rw [show (fun x : ℝ => S.eval x ^ 2*(a+b*x)*evenAngularWeight U₀ q x) =
        fun x => P.eval x*S.eval x*(a+b*x)*evenAngularWeight U₀ q x - R.eval x*S.eval x*(a+b*x)*evenAngularWeight U₀ q x by
          ext x; simp only [S,eval_sub]; ring,
        integral_sub (hi P) (hi R),h₁,h₂,sub_self]
    by_contra hne
    obtain ⟨x,hx,hxs⟩ := xuExists_nonroot S (sub_ne_zero.mpr hne)
    have hpos := xuIntegral_pos (fun x => S.eval x ^ 2*(a+b*x)*evenAngularWeight U₀ q x)
      (((S.continuous.pow 2).mul (continuous_const.add (continuous_const.mul continuous_id))).mul ((xuWeight_continuous (U₀ := U₀)) q))
      (fun y hy => mul_nonneg (mul_nonneg (sq_nonneg _) (hp y hy).le) ((xuWeight_pos (U₀ := U₀)) q y).le)
      ⟨x,hx,mul_pos (mul_pos (sq_pos_of_ne_zero hxs) (hp x hx)) ((xuWeight_pos (U₀ := U₀)) q x)⟩
    linarith

open Polynomial in
private theorem xuLegendre_christoffel_eval {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] {n : ℕ} {P T R : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ 0 n P) (hT : evenAngularMonicOrthogonal U₀ 0 (n+1) T)
    (hR : IsMonicOfDegree R n)
    (hO : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1-x) * evenAngularWeight U₀ 0 x ∂volume = 0) (x : ℝ) :
    R.eval x = (((n : ℝ)+1)*P.eval x+(1+x)*P.derivative.eval x)/(2*(n : ℝ)+1) := by
  let c : ℝ := 2*(n : ℝ)+1
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let A : Polynomial ℝ := C c⁻¹ * (C ((n : ℝ)+1)*P+(1+X)*P.derivative)
  have hRaise := (xuLegendre_raise (U₀ := U₀)) hP hT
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
      (∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x * S.eval x * (1-x) * evenAngularWeight U₀ 0 x ∂volume) = 0 := by
    have hEval (x : ℝ) : A.eval x*(1-x) = ((n : ℝ)+1)/c*P.eval x - T.eval x := by
      have hh := congrArg (eval x) he; simp only [eval_mul,eval_sub,eval_X,eval_one,eval_C] at hh
      linarith
    calc
      _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
        (((n : ℝ)+1)/c)*(P.eval x*S.eval x*evenAngularWeight U₀ 0 x) -
          T.eval x*S.eval x*evenAngularWeight U₀ 0 x ∂volume := by
        congr 1; ext x
        calc
          _ = (A.eval x*(1-x))*S.eval x*evenAngularWeight U₀ 0 x := by ring
          _ = _ := by rw [hEval]; ring
      _ = _ := by
        have hi (B : Polynomial ℝ) : Integrable (fun x => B.eval x*S.eval x*evenAngularWeight U₀ 0 x)
            (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
          xuIntegral_continuous _ ((B.continuous.mul S.continuous).mul ((xuWeight_continuous (U₀ := U₀)) 0))
        rw [integral_sub ((hi P).const_mul _) (hi T),integral_const_mul,
          (xuOrthogonal_lower (U₀ := U₀)) hP.2.2 S hS,(xuOrthogonal_lower (U₀ := U₀)) hT.2.2 S (by omega),mul_zero,sub_self]
  have hRA := (xuAffine_unique (U₀ := U₀)) 1 (-1) (by intro y hy; linarith [hy.2]) 0 n R A hR ⟨hdA,hmA⟩
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hO)
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hA)
  rw [hRA]; simp only [A,eval_mul,eval_add,eval_C,eval_one,eval_X]
  rw [div_eq_inv_mul]

open Polynomial in
private theorem xuOrthogonal_derivative_parity {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] {q : ℝ} {n : ℕ} {P : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ q n P) (x : ℝ) :
    P.derivative.eval (-x) = (-1 : ℝ)^(n+1)*P.derivative.eval x := by
  have h₁ := (P.hasDerivAt (-x)).comp x ((hasDerivAt_id x).neg)
  have h₂ := (P.hasDerivAt x).const_mul ((-1 : ℝ)^n)
  change HasDerivAt (fun y : ℝ => P.eval (-y)) (P.derivative.eval (-x)*(-1)) x at h₁
  rw [show (fun y : ℝ => P.eval (-y)) = fun y => (-1 : ℝ)^n*P.eval y from
    funext ((xuOrthogonal_parity (U₀ := U₀)) hP)] at h₁
  have he := h₁.unique h₂; rw [pow_succ]
  linarith [he]

open Polynomial in
private theorem xuChristoffel_norm_of_orthogonal {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] {q : ℝ} {n : ℕ} {P T R : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ q n P) (hT : evenAngularMonicOrthogonal U₀ q (n+1) T)
    (hR : IsMonicOfDegree R n)
    (hO : ∀ S : Polynomial ℝ, S.natDegree < n →
      ∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x * S.eval x * (1-x) * evenAngularWeight U₀ q x ∂volume = 0) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, R.eval x ^ 2 * (1-x) * evenAngularWeight U₀ q x ∂volume) =
      (T.eval 1 / P.eval 1) * (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 * evenAngularWeight U₀ q x ∂volume) := by
  obtain ⟨A,hm,hd,ho,hnorm⟩ := (xuChristoffel_norm (U₀ := U₀)) q n P T hP hT
  have he := (xuAffine_unique (U₀ := U₀)) 1 (-1) (by intro x hx; linarith [hx.2]) q n R A hR ⟨hd,hm⟩
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hO)
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using ho)
  rwa [he]

open Polynomial in
private theorem xuFirstVariation_legendre {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, evenAngularMonicOrthogonal U₀ q n (Q q n)) (n : ℕ) :
    (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
      -(∫ x in Set.Ioo (-1 : ℝ) 1, Real.log (evenAngularWeight U₀ 1 x) *
        ((1-x^2)*(Q 0 n).derivative.eval x ^ 2 - (n : ℝ)*((n : ℝ)+1)*(Q 0 n).eval x ^ 2) ∂volume) /
        (Q 0 n).eval 1 ^ 2 := by
  obtain ⟨R,hR,hvar⟩ := (xuD_norm_variation (U₀ := U₀)) Q hQ n; let P := Q 0 n
  let T := Q 0 (n+1); let A := R 0
  let c : ℝ := 2*(n : ℝ)+1; let m : ℝ := (n : ℝ)+1
  let r := xuEndpointRatio Q 0 n; let φ (x : ℝ) := Real.log (evenAngularWeight U₀ 1 x)
  let f (x : ℝ) := A.eval x ^ 2*(1-x)*φ x; let g (x : ℝ) := P.eval x ^ 2*φ x
  let B (x : ℝ) := φ x * ((1-x^2)*P.derivative.eval x ^ 2 - (n : ℝ)*m*P.eval x ^ 2)
  let I₀ := ∫ x in Set.Ioo (-1 : ℝ) 1, g x ∂volume
  let I₁ := ∫ x in Set.Ioo (-1 : ℝ) 1, f x ∂volume
  let h₀ := ∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x ^ 2 ∂volume
  let h₁ := ∫ x in Set.Ioo (-1 : ℝ) 1, A.eval x ^ 2*(1-x) ∂volume
  have hr : r = m / c := by
    have h := (xuD_zero (U₀ := U₀)) Q (hQ 0) n; change 1 - 2*r = -1/c at h
    dsimp [m,c]
    have hc : 0 < c := by dsimp [c]; positivity
    have he := (eq_div_iff hc.ne').mp (show 1-2*r = -1/c from h)
    apply (eq_div_iff (by positivity : 2*(n : ℝ)+1 ≠ 0)).mpr
    dsimp [c] at he; nlinarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hPpos : 0 < P.eval 1 := (xuOrthogonal_endpoint_pos (U₀ := U₀)) (hQ 0 n)
  have hnorm : h₀ = 2*P.eval 1^2/c := (xuLegendre_norm (U₀ := U₀)) (hQ 0 n) (hQ 0 (n+1))
  have h₀pos : 0 < h₀ := by rw [hnorm]; positivity
  have hrpos : 0 < r := by rw [hr]; positivity
  have hnorm₁ : h₁ = r*h₀ := by
    change (∫ x in Set.Ioo (-1 : ℝ) 1, (R 0).eval x ^ 2*(1-x) ∂volume) =
      ((Q 0 (n+1)).eval 1 / (Q 0 n).eval 1) *
        (∫ x in Set.Ioo (-1 : ℝ) 1, (Q 0 n).eval x ^ 2 ∂volume)
    simpa only [(xuWeight_zero (U₀ := U₀)),mul_one] using
      (xuChristoffel_norm_of_orthogonal (U₀ := U₀)) (hQ 0 n) (hQ 0 (n+1)) (hR 0).1 (hR 0).2
  have hA (x : ℝ) : A.eval x = (m*P.eval x+(1+x)*P.derivative.eval x)/c :=
    (xuLegendre_christoffel_eval (U₀ := U₀)) (hQ 0 n) (hQ 0 (n+1)) (hR 0).1 (hR 0).2 x
  have he (x : ℝ) : c^2/2*(f x+f (-x)) - m*c*g x = B x := by
    dsimp only [f,g,B]
    rw [hA,hA,show φ (-x) = φ x by simp [φ,(xuWeight_even (U₀ := U₀))],
      show P.eval (-x) = (-1 : ℝ)^n * P.eval x from (xuOrthogonal_parity (U₀ := U₀)) (hQ 0 n) x,
      show P.derivative.eval (-x) = (-1 : ℝ)^(n+1)*P.derivative.eval x from
        (xuOrthogonal_derivative_parity (U₀ := U₀)) (hQ 0 n) x,pow_succ]
    field_simp [hc.ne']; ring_nf
    simp only [Nat.mul_comm n 2,pow_mul,neg_sq,one_pow,mul_one]; dsimp [m,c]
    ring
  have hφ : Continuous φ := ((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne')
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
    simpa only [(xuWeight_zero (U₀ := U₀)),mul_one] using hvar 0
  change c*deriv (fun t => xuD Q t n) 0 = -(∫ x in Set.Ioo (-1 : ℝ) 1, B x ∂volume)/P.eval 1^2
  rw [hd,hB,hnorm₁,hr,hnorm]; field_simp [hc.ne',hm.ne',hPpos.ne']

private theorem xuAngular_regular_derivative {U₀ : ℝ → ℝ} (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (Real.pi/2)) :
    deriv (fun v => -Real.sin v * deriv U₀ v) θ =
      angularSlope U₀ + Real.sin θ * xuJStar U₀ (Real.cos θ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  change deriv (angularWStar U₀) θ = angularSlope U₀ + Real.sin θ * xuJStar U₀ (Real.cos θ)
  unfold xuJStar angularProfileIntegrand
  rw [Real.arccos_cos hθ.1.le (by linarith [hθ.2,Real.pi_pos])]
  field_simp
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

open Polynomial in
private theorem xuLegendre_three_term {U₀ : ℝ → ℝ} {n : ℕ} {S P T : Polynomial ℝ}
    (hS : evenAngularMonicOrthogonal U₀ 0 n S) (hP : evenAngularMonicOrthogonal U₀ 0 (n+1) P)
    (hT : evenAngularMonicOrthogonal U₀ 0 (n+2) T) :
    X*P = T + C (((n : ℝ)+1)^2 / ((2*(n : ℝ)+1)*(2*(n : ℝ)+3)))*S := by
  have h₁ := (xuLegendre_raise (U₀ := U₀)) hS hP
  have h₂ := (xuLegendre_raise (U₀ := U₀)) hP (show evenAngularMonicOrthogonal U₀ 0 (n+1+1) T from hT)
  have he : C (2*(n : ℝ)+1)*P.derivative =
      C (((n : ℝ)+1)^2)*S + C ((n : ℝ)+1)*X*S.derivative := by
    have h := congrArg derivative h₁
    rw [derivative_sub,(xuLegendre_equation (U₀ := U₀)) hS,derivative_mul,derivative_mul,derivative_C_mul] at h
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
private theorem xuLegendre_norm_ratio {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] {n : ℕ} {S P T : Polynomial ℝ}
    (hS : evenAngularMonicOrthogonal U₀ 0 n S) (hP : evenAngularMonicOrthogonal U₀ 0 (n+1) P)
    (hT : evenAngularMonicOrthogonal U₀ 0 (n+2) T) :
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x^2 ∂volume) =
      (((n : ℝ)+1)^2 / ((2*(n : ℝ)+1)*(2*(n : ℝ)+3))) *
      (∫ x in Set.Ioo (-1 : ℝ) 1, S.eval x^2 ∂volume) := by
  rw [(xuLegendre_norm (U₀ := U₀)) hS hP, (xuLegendre_norm (U₀ := U₀)) hP (show evenAngularMonicOrthogonal U₀ 0 (n+1+1) T from hT)]
  have he := congrArg (eval 1) ((xuLegendre_raise (U₀ := U₀)) hS hP)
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
private theorem xuLegendre_endpoint_step {U₀ : ℝ → ℝ} {n : ℕ} {P T : Polynomial ℝ}
    (hP : evenAngularMonicOrthogonal U₀ 0 n P) (hT : evenAngularMonicOrthogonal U₀ 0 (n+1) T) :
    (2*(n : ℝ)+1)*T.eval 1 = ((n : ℝ)+1)*P.eval 1 := by
  have he := congrArg (eval 1) ((xuLegendre_raise (U₀ := U₀)) hP hT)
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,one_pow,mul_one,sub_self,zero_mul,sub_zero] at he
  exact he.symm

open Polynomial in
private theorem xuLegendre_normalized_recurrence {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] {n : ℕ} {S P T : Polynomial ℝ}
    (hS : evenAngularMonicOrthogonal U₀ 0 n S) (hP : evenAngularMonicOrthogonal U₀ 0 (n+1) P)
    (hT : evenAngularMonicOrthogonal U₀ 0 (n+2) T) (x : ℝ) :
    ((n : ℝ)+2)*(T.eval x/T.eval 1)+((n : ℝ)+1)*(S.eval x/S.eval 1) =
        (2*(n : ℝ)+3)*x*(P.eval x/P.eval 1) := by
  have he₁ := (xuLegendre_endpoint_step (U₀ := U₀)) hS hP
  have he₂ := (xuLegendre_endpoint_step (U₀ := U₀)) hP (show evenAngularMonicOrthogonal U₀ 0 (n+1+1) T from hT); push_cast at he₂
  have hp := (xuOrthogonal_endpoint_pos (U₀ := U₀)) hP; have hs := (xuOrthogonal_endpoint_pos (U₀ := U₀)) hS
  have ht := (xuOrthogonal_endpoint_pos (U₀ := U₀)) hT
  have hsr : S.eval 1 = (2*(n : ℝ)+1)*P.eval 1/((n : ℝ)+1) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  have htr : T.eval 1 = ((n : ℝ)+2)*P.eval 1/(2*(n : ℝ)+3) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  have h := congrArg (eval x) ((xuLegendre_three_term (U₀ := U₀)) hS hP hT); simp only [eval_mul,eval_X,eval_add,eval_C] at h
  rw [hsr,htr]
  calc
    _ = (2*(n : ℝ)+3)*(T.eval x + (((n : ℝ)+1)^2/((2*(n : ℝ)+1)*(2*(n : ℝ)+3)))*S.eval x)/P.eval 1 := by
      field_simp
    _ = _ := by rw [← h]; ring

open Polynomial in
private theorem xuLegendre_cosine_expansion {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q 0 n)) (θ : ℝ) (n : ℕ) :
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
        have hp := (xuOrthogonal_parity (U₀ := U₀)) (hQ 1) 0; simp only [neg_zero,pow_one,neg_one_mul] at hp
        have hc : (Q 0 1).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; linarith
        rw [(hQ 1).1.eq_X_add_C (hQ 1).2.1,hc,C_0,add_zero]
      rw [hP]; norm_num [t,Finset.sum_range_succ,Real.cos_neg]
      ring
  | more n ih₁ ih₂ =>
      have h := (xuLegendre_normalized_recurrence (U₀ := U₀)) (hQ n) (hQ (n+1)) (hQ (n+2)) (Real.cos θ); rw [ih₁,ih₂] at h
      have hc := xuCosSum_recurrence t (by norm_num [t]) xuBinomial_step n θ
      dsimp only at hc; have hpos : 0 < (n : ℝ)+2 := by positivity
      apply (mul_left_cancel₀ hpos.ne'); linarith

private theorem xuLegendre_singular_exact {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q 0 n)) (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi/2, (Q 0 n).eval (Real.cos θ)^2)/(Q 0 n).eval 1^2 =
      (Real.pi/2)*∑ j ∈ Finset.range (n+1),
        (((2*j).choose j : ℝ)/4^j)^2*(((2*(n-j)).choose (n-j) : ℝ)/4^(n-j))^2 := by
  rw [div_eq_mul_inv,← intervalIntegral.integral_mul_const]
  simp_rw [← div_eq_mul_inv,← div_pow,(xuLegendre_cosine_expansion (U₀ := U₀)) Q hQ]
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

private theorem xuSingular_bound_of_constant {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q 0 n))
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
  rw [(xuLegendre_singular_exact (U₀ := U₀)) Q hQ]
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

private theorem xuRegular_analytic_profile {U₀ : ℝ → ℝ} (hU : AnalyticOnNhd ℝ U₀ (Set.Icc 0 (Real.pi/2))) :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Set.Icc 0 (Real.pi/2)) ∧
      ∀ θ ∈ Set.Ioo 0 (Real.pi/2), f θ = xuJStar U₀ (Real.cos θ) := by
  let U := U₀
  let Z := fun θ : ℝ => -Real.sin θ*deriv U θ
  let g := fun θ : ℝ => deriv Z θ-angularSlope U₀
  have hZ : AnalyticOnNhd ℝ Z (Set.Icc 0 (Real.pi/2)) := fun x hx =>
    Real.analyticAt_sin.neg.mul (hU.deriv x hx)
  have hg : AnalyticOnNhd ℝ g (Set.Icc 0 (Real.pi/2)) := fun x hx =>
    (hZ.deriv x hx).sub analyticAt_const
  have hZ₀ : deriv Z 0 = angularSlope U₀ := by
    have h := (Real.hasDerivAt_sin 0).neg.mul
      (hU.deriv 0 ⟨le_rfl,(by positivity)⟩).differentiableAt.hasDerivAt
    change HasDerivAt Z (-Real.cos 0*deriv U 0+(-Real.sin 0)*deriv (deriv U) 0) 0 at h; rw [h.deriv]
    simp [angularSlope, U]
  have hg₀ : g 0 = 0 := by dsimp [g]; rw [hZ₀,sub_self]
  refine ⟨fun θ => dslope g 0 θ/Real.sinc θ, ?_,?_⟩
  · intro θ hθ
    have hg' : AnalyticAt ℝ (dslope g 0) θ := (hg θ hθ).dslope 0
    have hs : AnalyticAt ℝ Real.sinc θ := by rw [Real.sinc_eq_dslope]; exact Real.analyticAt_sin.dslope 0
    have hp : 0 < Real.sinc θ := by
      apply Real.sinc_pos; rw [abs_of_nonneg hθ.1]
      linarith [hθ.2,Real.pi_pos]
    exact hg'.div hs hp.ne'
  · intro θ hθ
    have h := (xuAngular_regular_derivative (U₀ := U₀)) θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    change dslope g 0 θ/Real.sinc θ = _
    rw [dslope_of_ne _ hθ.1.ne',slope_def_field,hg₀,sub_zero,sub_zero,Real.sinc_of_ne_zero hθ.1.ne']
    change ((deriv Z θ-angularSlope U₀)/θ)/(Real.sin θ/θ) = _
    change deriv Z θ = angularSlope U₀ + Real.sin θ*xuJStar U₀ (Real.cos θ) at h; rw [h]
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

private theorem xuLegendre_orthonormal {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q 0 n)) :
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
    (xuLegendre_norm (U₀ := U₀)) (hQ n) (hQ (n+1))
  have hH0 (n : ℕ) : 0 < H n := by
    rw [hH]; have := (xuOrthogonal_endpoint_pos (U₀ := U₀)) (hQ n)
    positivity
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hs (n : ℕ) : 0 < Real.sqrt (H n) := Real.sqrt_pos.2 (hH0 n)
  have hr (n : ℕ) : Real.sqrt (H (n+1)) = Real.sqrt (a n)*Real.sqrt (H n) := by
    rw [show H (n+1) = a n*H n from (xuLegendre_norm_ratio (U₀ := U₀)) (hQ n) (hQ (n+1)) (hQ (n+2)),
      Real.sqrt_mul (ha n).le]
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · intro n
    dsimp [p]
    fun_prop
  · intro n x
    dsimp [p]; rw [div_pow,Real.sq_sqrt (hH0 n).le,hH]
    have hP := (xuOrthogonal_endpoint_pos (U₀ := U₀)) (hQ n); field_simp
  · intro n x
    dsimp [p]; rw [(xuOrthogonal_parity (U₀ := U₀)) (hQ n)]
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
        · have h := (xuOrthogonal_lower (U₀ := U₀)) (hQ j).2.2 (Q 0 i) (by rw [(hQ i).2.1]; exact hlt)
          simpa only [(xuWeight_zero (U₀ := U₀)),mul_one,one_mul,mul_comm] using h
        · have h := (xuOrthogonal_lower (U₀ := U₀)) (hQ i).2.2 (Q 0 j) (by rw [(hQ j).2.1]; exact hgt)
          simpa only [(xuWeight_zero (U₀ := U₀)),mul_one] using h
      rw [hzero,zero_div]
  · intro n x
    have h := congrArg (Polynomial.eval x) ((xuLegendre_three_term (U₀ := U₀)) (hQ n) (hQ (n+1)) (hQ (n+2)))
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

private theorem xuRegular_arcsine_integral {U₀ : ℝ → ℝ} (f : ℝ → ℝ)
    (hf : ∀ θ ∈ Set.Ioo 0 (Real.pi/2), f θ = xuJStar U₀ (Real.cos θ)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U₀ x/Real.sqrt (1-x^2) ∂volume) =
      ∫ θ in (0 : ℝ)..Real.pi/2, f θ := by
  let b := Real.pi/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbπ : b < Real.pi := by dsimp [b]; linarith [Real.pi_pos]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := b) (f := Real.cos) (f' := fun s => -Real.sin s)
    (g := fun x => xuJStar U₀ x/Real.sqrt (1-x^2)) Real.continuous_cos.continuousOn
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
private theorem xuRegular_integral_bound {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] (U : ℝ → ℝ) (hU : AnalyticOnNhd ℝ U (Set.Icc 0 (Real.pi/2))) (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q 0 n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      |(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*(Q 0 n).eval x^2 ∂volume) / (Q 0 n).eval 1^2 -
        (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x/Real.sqrt (1-x^2) ∂volume)/(Real.pi*(n : ℝ))| ≤
      B/(n : ℝ)^2 := by
  obtain ⟨f,hf,hprofile⟩ := (xuRegular_analytic_profile hU)
  obtain ⟨a,C,hC,ha0,ha,hs,hexp⟩ := xuCosine_expansion f hf
  obtain ⟨p,hcont,hsq,hpar,horth,hrec⟩ := (xuLegendre_orthonormal (U₀ := U₀)) Q hQ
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
  have hExp (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : HasSum (fun j => a j*T j x) (xuJStar U x) := by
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
      (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*(p n x)^2 ∂volume) := by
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
  have hSum : (∑' j, a j*M j) = 2*(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*(p n x)^2 ∂volume) := by
    have h := hDCT.mul_left 2
    have h' : HasSum (fun j => a j*M j)
        (2*(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*(p n x)^2 ∂volume)) := by
      convert h using 1
      ext j; ring
    exact h'.tsum_eq
  have hI : a 0 = (2/Real.pi)*(∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x/Real.sqrt (1-x^2) ∂volume) := by
    rw [ha0,← (xuRegular_arcsine_integral (U₀ := U)) f hprofile]
  have hR :
      (∑' j, a j*M j) =
        (2*N+1)*((∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*(Q 0 n).eval x^2 ∂volume)/(Q 0 n).eval 1^2) := by
    rw [hSum]; simp_rw [hsq]
    rw [show (fun x => xuJStar U x*(((2*(n : ℝ)+1)/2)*(Q 0 n).eval x^2/(Q 0 n).eval 1^2)) =
      (fun x => ((2*(n : ℝ)+1)/2)*(xuJStar U x*(Q 0 n).eval x^2)/(Q 0 n).eval 1^2)
      from funext (fun x => by ring),integral_div,integral_const_mul]
    dsimp [N]; ring
  have hD : 0 < 2*N+1 := by positivity
  have hD' : N ≤ 2*N+1 := by linarith
  rw [show (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*(Q 0 n).eval x^2 ∂volume)/(Q 0 n).eval 1^2 =
    (∑' j,a j*M j)/(2*N+1) by rw [hR]; field_simp,
    show (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x/Real.sqrt (1-x^2) ∂volume)/(Real.pi*N) =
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

open Polynomial in
private theorem xuLegendre_center_even {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q n)) (k : ℕ) :
    (Q (2*k)).eval 0/(Q (2*k)).eval 1 =
      (-1 : ℝ)^k*(((2*k).choose k : ℝ)/4^k) := by
  induction k with
  | zero =>
    have h : Q 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hQ 0).1 (hQ 0).2.1; simp [h]
  | succ k ih =>
    have hr := (xuLegendre_normalized_recurrence (U₀ := U₀)) (hQ (2*k)) (hQ (2*k+1)) (hQ (2*k+2)) 0
    simp only [mul_zero,zero_mul,ih] at hr; have ht := xuBinomial_step k
    have hn : 0 < 2*(k : ℝ)+2 := by positivity
    rw [show 2*(k+1) = 2*k+2 by omega,pow_succ]

    rw [show 2*(k+1) = 2*k+2 by omega] at ht
    apply mul_left_cancel₀ hn.ne'; push_cast at hr
    have ht' := congrArg ((-1 : ℝ)^k * ·) ht
    linear_combination hr + ht'

private theorem xuProfile_integrable_and_integral {U₀ : ℝ → ℝ} (hU : AnalyticOnNhd ℝ U₀ (Set.Icc 0 (Real.pi/2))) :
    IntegrableOn (angularProfileIntegrand U₀) (Set.Ioo 0 (Real.pi/2)) volume ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U₀ x / Real.sqrt (1-x^2) ∂volume) =
      angularProfileIntegral U₀ := by
  obtain ⟨f,hf,hprofile⟩ := xuRegular_analytic_profile hU
  have heq (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (Real.pi/2)) :
      f θ = angularProfileIntegrand U₀ θ := by
    have h := hprofile θ hθ
    rwa [xuJStar, Real.arccos_cos hθ.1.le (by linarith [hθ.2, Real.pi_pos])] at h
  have hae : f =ᵐ[volume.restrict (Set.Ioo 0 (Real.pi/2))] angularProfileIntegrand U₀ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ
    exact heq θ hθ
  have hi : IntegrableOn f (Set.Ioo 0 (Real.pi/2)) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  refine ⟨hi.congr hae, ?_⟩
  rw [xuRegular_arcsine_integral f hprofile, intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi/2),
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hae

private noncomputable def xuReflectProfile (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  U (min t (Real.pi - t))

private theorem xuReflect_cont {U : ℝ → ℝ}
    (hU : AnalyticOnNhd ℝ U (Set.Icc 0 (Real.pi/2))) :
    XuCont (xuReflectProfile U) := by
  have hc : Continuous (fun t : ℝ => min t (Real.pi-t)) :=
    continuous_id.min (continuous_const.sub continuous_id)
  apply hU.continuousOn.comp hc.continuousOn
  intro t ht
  exact ⟨le_min ht.1 (sub_nonneg.mpr ht.2), by
    change min t (Real.pi-t) ≤ Real.pi/2
    rcases le_total t (Real.pi-t) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith⟩

private theorem xuReflect_symm (U : ℝ → ℝ) : XuSymm (xuReflectProfile U) := by
  intro t ht
  simp [xuReflectProfile, min_comm]

private theorem xuReflect_weight (U : ℝ → ℝ) (q x : ℝ) :
    evenAngularWeight (xuReflectProfile U) q x = halfAngularWeight U q x := by
  unfold evenAngularWeight halfAngularWeight xuReflectProfile
  rcases le_total 0 x with hx | hx
  · have h := Real.arccos_le_pi_div_two.mpr hx
    rw [abs_of_nonneg hx, min_eq_left (by linarith : Real.arccos x ≤ Real.pi - Real.arccos x)]
  · have h := Real.pi_div_two_le_arccos.mpr hx
    rw [abs_of_nonpos hx, Real.arccos_neg, min_eq_right (by linarith : Real.pi - Real.arccos x ≤ Real.arccos x)]

private theorem xuReflect_angular (U : ℝ → ℝ) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (Real.pi/2)) :
    Real.log (evenAngularWeight (xuReflectProfile U) 1 (Real.cos t)) = U t := by
  unfold evenAngularWeight xuReflectProfile
  rw [Real.log_exp, one_mul, Real.arccos_cos ht.1 (by linarith [ht.2, Real.pi_pos]),
    min_eq_left (by linarith [ht.2] : t ≤ Real.pi-t)]

open Polynomial in
private theorem xuFirstVariation_half_angular {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)] (U : ℝ → ℝ) (hU : AnalyticOnNhd ℝ U (Set.Icc 0 (Real.pi/2))) (hUp : ∀ t ∈ Set.Icc 0 (Real.pi/2), Real.log (evenAngularWeight U₀ 1 (Real.cos t)) = U t) (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, evenAngularMonicOrthogonal U₀ q n (Q q n)) (n : ℕ) :
    (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
      (deriv U (Real.pi/2) * (Q 0 n).eval 0 ^ 2 +
        (∫ θ in (0 : ℝ)..Real.pi/2, deriv (angularWStar U) θ *
          (Q 0 n).eval (Real.cos θ) ^ 2)) / (Q 0 n).eval 1 ^ 2 := by
  let P := Q 0 n
  let Z (t : ℝ) := -Real.sin t * deriv U t
  let B (x : ℝ) := (1-x^2)*P.derivative.eval x ^ 2 - (n : ℝ)*((n : ℝ)+1)*P.eval x ^ 2
  let φ (x : ℝ) := Real.log (evenAngularWeight U₀ 1 x); let K (t : ℝ) := P.eval (Real.cos t)
  let H : Polynomial ℝ := (1-X^2)*P*P.derivative; let F (t : ℝ) := H.eval (Real.cos t)
  have hφ : Continuous φ := ((xuWeight_continuous (U₀ := U₀)) 1).log (fun x => ((xuWeight_pos (U₀ := U₀)) 1 x).ne')
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hZ : AnalyticOnNhd ℝ Z (Set.Icc 0 (Real.pi/2)) := by
    intro t ht; exact Real.analyticAt_sin.neg.mul (hU.deriv t ht)
  have hUD (t : ℝ) (ht : t ∈ Set.Icc 0 (Real.pi/2)) : HasDerivAt U (deriv U t) t :=
    ((hU t ht).differentiableAt).hasDerivAt
  have hZD (t : ℝ) (ht : t ∈ Set.Icc 0 (Real.pi/2)) : HasDerivAt Z (deriv Z t) t :=
    ((hZ t ht).differentiableAt).hasDerivAt
  have hH (x : ℝ) : H.derivative.eval x = B x := by
    rw [show H = P*((1-X^2)*P.derivative) by dsimp [H]; ring,
      derivative_mul,(xuLegendre_equation (U₀ := U₀)) (hQ 0 n)]
    simp only [eval_add,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C,B]; ring
  have hF (t : ℝ) : HasDerivAt F (-(Real.sin t)*B (Real.cos t)) t := by
    have hd := (H.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
    change HasDerivAt F (H.derivative.eval (Real.cos t)*(-Real.sin t)) t at hd; rw [hH,mul_comm] at hd
    exact hd
  have hK (t : ℝ) : HasDerivAt K (P.derivative.eval (Real.cos t)*(-Real.sin t)) t :=
    (P.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have hFc : Continuous F := H.continuous.comp Real.continuous_cos
  have hKc : Continuous K := P.continuous.comp Real.continuous_cos
  have hle : (0 : ℝ) ≤ Real.pi/2 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi/2)
    (f := Real.cos) (f' := fun t => -Real.sin t) (g := fun x => φ x * B x)
    (fun t _ => Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn (hφ.mul hB)
  rw [Real.cos_zero,Real.cos_pi_div_two,intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at hsub
  have hsub' : (∫ x in Set.Ioo (0 : ℝ) 1, φ x * B x ∂volume) =
      -(∫ t in (0 : ℝ)..Real.pi/2, U t * (-Real.sin t * B (Real.cos t))) := by
    have he : (∫ t in (0 : ℝ)..Real.pi/2, (φ (Real.cos t) * B (Real.cos t)) * (-Real.sin t)) =
        ∫ t in (0 : ℝ)..Real.pi/2, U t * (-Real.sin t * B (Real.cos t)) := by
      apply intervalIntegral.integral_congr; intro t ht
      rw [Set.uIcc_of_le hle] at ht
      dsimp only
      rw [show φ (Real.cos t) = U t from hUp t ht]; ring
    rw [← he]
    change (∫ x in Set.Ioo (0 : ℝ) 1, φ x * B x ∂volume) =
      -(∫ t in (0 : ℝ)..Real.pi/2, ((fun x => φ x * B x) ∘ Real.cos) t * (-Real.sin t))
    rw [hsub,neg_neg]
  have hucont := hU.continuousOn; have hzcont := hZ.continuousOn
  have hudcont := hU.deriv.continuousOn; have hzdcont := hZ.deriv.continuousOn
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := Real.pi/2)
    (u := U) (v := F) (u' := deriv U) (v' := fun t => -Real.sin t * B (Real.cos t))
    (by rwa [Set.uIcc_of_le hle]) hFc.continuousOn
    (fun t ht => hUD t (Set.Ioo_subset_Icc_self (by simpa [min_eq_left hle,max_eq_right hle] using ht)))
    (fun t _ => hF t)
    (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hle])
    ((Real.continuous_sin.neg.mul (hB.comp Real.continuous_cos)).intervalIntegrable _ _)
  have hF₀ : F 0 = 0 := by simp [F,H]
  have hFπ : F (Real.pi/2) = 0 := by
    have hp := (xuOrthogonal_parity (U₀ := U₀)) (hQ 0 n) 0
    have hd := (xuOrthogonal_derivative_parity (U₀ := U₀)) (hQ 0 n) 0
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show n+1 = 2*k+1 by omega, pow_succ, pow_mul, neg_zero] at hd
      norm_num at hd
      have hz : P.derivative.eval 0 = 0 := by dsimp [P]; linarith
      simp [F,H,hz]
    · rw [show n = 2*k+1 by omega, pow_succ, pow_mul, neg_zero] at hp
      norm_num at hp
      have hz : P.eval 0 = 0 := by dsimp [P]; rw [hk]; linarith
      simp [F,H,hz]
  rw [hF₀,hFπ,mul_zero,mul_zero,sub_self,zero_sub] at hparts; have hZ₀ : Z 0 = 0 := by simp [Z]
  have hZπ : Z (Real.pi/2) = -deriv U (Real.pi/2) := by simp [Z]
  have heq (t : ℝ) : deriv U t * F t =
      1/2*(Z t * (2*K t *(P.derivative.eval (Real.cos t)*(-Real.sin t)))) := by
    dsimp [F,H,K,Z]; simp only [eval_mul,eval_sub,eval_one,eval_pow,eval_X]
    rw [show 1-Real.cos t^2 = Real.sin t^2 by nlinarith [Real.sin_sq_add_cos_sq t]]
    ring
  have hp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := Real.pi/2) (u := Z) (v := fun t => K t ^ 2)
    (u' := deriv Z) (v' := fun t => 2*K t*(P.derivative.eval (Real.cos t)*(-Real.sin t)))
    (by rwa [Set.uIcc_of_le hle]) (hKc.pow 2).continuousOn
    (fun t ht => hZD t (Set.Ioo_subset_Icc_self (by simpa [min_eq_left hle,max_eq_right hle] using ht)))
    (fun t _ => by convert (hK t).pow 2 using 1; ring)
    (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hle])
    (((continuous_const.mul hKc).mul ((P.derivative.continuous.comp Real.continuous_cos).mul
      Real.continuous_sin.neg)).intervalIntegrable _ _)
  rw [hZ₀,hZπ,zero_mul,sub_zero] at hp2
  have hi : (∫ x in Set.Ioo (0 : ℝ) 1, φ x * B x ∂volume) =
      -(1/2)*(deriv U (Real.pi/2) * P.eval 0^2 + (∫ t in (0 : ℝ)..Real.pi/2, deriv Z t * K t^2)) := by
    rw [hsub',hparts,neg_neg]; simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,hp2]
    simp [K]; ring
  have hEven (x : ℝ) : φ (-x) * B (-x) = φ x * B x := by
    dsimp [φ,B]
    rw [xuWeight_even, show P.eval (-x) = (-1 : ℝ)^n * P.eval x from xuOrthogonal_parity (hQ 0 n) x,
      show P.derivative.eval (-x) = (-1 : ℝ)^(n+1)*P.derivative.eval x from xuOrthogonal_derivative_parity (hQ 0 n) x]
    have hp (k : ℕ) : ((-1 : ℝ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; norm_num
    simp only [mul_pow, hp, neg_sq, one_mul]
  have h := (xuFirstVariation_legendre (U₀ := U₀)) Q hQ n
  change (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
    -(∫ x in Set.Ioo (-1 : ℝ) 1, φ x * B x ∂volume)/P.eval 1^2 at h
  rw [xuEven_half_integral (fun x => φ x * B x) (hφ.mul hB) hEven, hi] at h
  change (2*(n : ℝ)+1)*deriv (fun t => xuD Q t n) 0 =
    (deriv U (Real.pi/2)*P.eval 0^2 + (∫ t in (0 : ℝ)..Real.pi/2, deriv Z t * K t^2))/P.eval 1^2
  rw [h]; ring

open Polynomial in
private theorem xuHalf_profile_split (U : ℝ → ℝ)
    (hU : AnalyticOnNhd ℝ U (Set.Icc 0 (Real.pi/2))) (P : Polynomial ℝ) :
    (∫ s in (0 : ℝ)..Real.pi/2, deriv (angularWStar U) s * P.eval (Real.cos s)^2) =
      angularSlope U * (∫ s in (0 : ℝ)..Real.pi/2, P.eval (Real.cos s)^2) +
      ∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x * P.eval x^2 ∂volume := by
  let Z := angularWStar U
  let t := Real.pi/2
  let K (s : ℝ) := P.eval (Real.cos s)^2
  let f (s : ℝ) := deriv Z s * K s
  change (∫ s in (0 : ℝ)..t, f s) = _
  have ht : 0 < t := by dsimp [t]; positivity
  have htπ : t < Real.pi := by dsimp [t]; linarith [Real.pi_pos]
  have hZ : AnalyticOnNhd ℝ Z (Set.Icc 0 t) := fun v hv =>
    Real.analyticAt_sin.neg.mul (hU.deriv v hv)
  have hK : Continuous K := (P.continuous.comp Real.continuous_cos).pow 2
  have hreg (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      (deriv Z s-angularSlope U)*K s = (xuJStar U (Real.cos s)*K s)*Real.sin s := by
    have h := (xuAngular_regular_derivative (U₀ := U)) s hs; change deriv Z s = _ at h
    rw [h]; ring
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := t) (f := Real.cos) (f' := fun s => -Real.sin s)
    (g := fun x => xuJStar U x*P.eval x^2) Real.continuous_cos.continuousOn
    (fun s _ => Real.hasDerivAt_cos s) (fun s hs => by
      rw [min_eq_left ht.le,max_eq_right ht.le] at hs
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.trans htπ).le))
  rw [Real.cos_zero,show Real.cos t = 0 by simp [t],intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at hsub
  have hregint : (∫ s in (0 : ℝ)..t, (deriv Z s-angularSlope U)*K s) =
      ∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*P.eval x^2 ∂volume := by
    have he : (∫ s in (0 : ℝ)..t, (deriv Z s-angularSlope U)*K s) =
        -(∫ s in (0 : ℝ)..t, ((fun x => xuJStar U x*P.eval x^2) ∘ Real.cos) s * (-Real.sin s)) := by
      rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr_Ioo_of_le ht.le
      intro s hs; dsimp only [Function.comp_apply]
      rw [hreg s hs]; dsimp [K]
      ring
    rw [he,hsub,neg_neg]
  have hi₁ : IntervalIntegrable (fun s => (angularSlope U)*K s) volume 0 t :=
    (continuous_const.mul hK).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun s => (deriv Z s-angularSlope U)*K s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le ht.le]
    exact (hZ.deriv.continuousOn.sub continuousOn_const).mul hK.continuousOn
  have hd : (∫ s in (0 : ℝ)..t, f s) = (angularSlope U)*(∫ s in (0 : ℝ)..t, K s) +
      ∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*P.eval x^2 ∂volume := by
    rw [show f = fun s => (angularSlope U)*K s+(deriv Z s-angularSlope U)*K s by ext s; dsimp [f]; ring,
      intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const_mul,hregint]
  exact hd

private theorem xuLegendre_center_asymptotic {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)]
    (Q : ℕ → Polynomial ℝ) (hQ : ∀ n, evenAngularMonicOrthogonal U₀ 0 n (Q n))
    (n : ℕ) (hn : 2 ≤ n) :
    |((Q n).eval 0 / (Q n).eval 1)^2 - (1+(-1 : ℝ)^n)/(Real.pi*(n : ℝ))| ≤
      2/(Real.pi*(n : ℝ)^2) := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hk' : n = 2*k := by omega
    have hk1 : 1 ≤ k := by omega
    rw [hk', xuLegendre_center_even Q hQ, mul_pow, ← pow_mul,
      show k*2 = 2*k by omega, pow_mul]
    norm_num
    push_cast
    have h := xuCentral_binomial_bounds k hk1
    have he : 2/(Real.pi*(2*(k : ℝ))) = 1/(Real.pi*(k : ℝ)) := by ring
    rw [he, abs_sub_comm, abs_of_nonneg h.1]
    convert h.2 using 1 <;> ring
  · have hk' : n = 2*k+1 := by omega
    rw [hk']
    have h := xuOrthogonal_parity (hQ (2*k+1)) 0
    simp only [neg_zero,pow_succ,pow_mul] at h
    norm_num at h
    have hz : (Q (2*k+1)).eval 0 = 0 := by linarith
    have hp : (-1 : ℝ)^(2*k+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
    rw [hz,hp]
    simp
    positivity

private theorem xuHalf_variation_bound {U₀ : ℝ → ℝ} [Fact (XuCont U₀)] [Fact (XuSymm U₀)]
    (U : ℝ → ℝ) (hU : AnalyticOnNhd ℝ U (Set.Icc 0 (Real.pi/2)))
    (hUp : ∀ t ∈ Set.Icc 0 (Real.pi/2), Real.log (evenAngularWeight U₀ 1 (Real.cos t)) = U t)
    (Q : ℝ → ℕ → Polynomial ℝ)
    (hQ : ∀ q n, evenAngularMonicOrthogonal U₀ q n (Q q n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |deriv (fun q => xuD Q q n) 0 - endpointVariationMainTerm U n / (2*Real.pi*(n : ℝ)^2)| ≤
      C * (Real.log (n : ℝ)/(n : ℝ)^3) := by
  obtain ⟨A,hA,hSing⟩ := xuSingular_bound_of_constant Q (hQ 0) xuCentral_binomial_corrected_sum
  obtain ⟨B,hB,hReg⟩ := xuRegular_integral_bound U hU Q (hQ 0)
  have hI := (xuProfile_integrable_and_integral hU).2
  let a := angularSlope U
  let b := deriv U (Real.pi/2)
  let I := angularProfileIntegral U
  let c := Real.eulerMascheroniConstant + 4*Real.log 2
  let l := Real.log 2
  let E := |a| *A+(B+2*|b| /Real.pi)/l
  let F := (|a| +(|a*c+I| +2*|b|)/l)/(2*Real.pi)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hE : 0 < E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨E+F, by linarith, ?_⟩
  intro n hn
  let N : ℝ := n
  let L := Real.log N
  let D := 2*N+1
  let p := 1+(-1 : ℝ)^n
  let K := (a*(L+c)+I+b*p)/(2*Real.pi)
  let S := (∫ θ in (0 : ℝ)..Real.pi/2, (Q 0 n).eval (Real.cos θ)^2)/(Q 0 n).eval 1^2
  let R := (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar U x*(Q 0 n).eval x^2 ∂volume)/(Q 0 n).eval 1^2
  let T := ((Q 0 n).eval 0/(Q 0 n).eval 1)^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hND : N ≤ D := by dsimp [D]; linarith
  have hL : l ≤ L := Real.log_le_log (by norm_num) (by dsimp [N]; exact_mod_cast hn)
  have hLp : 0 < L := hl.trans_le hL
  have hLratio : 1 ≤ L/l := (le_div_iff₀ hl).mpr (by simpa using hL)
  have hp : |p| ≤ 2 := by
    dsimp [p]
    calc
      _ ≤ |(1 : ℝ)| + |(-1 : ℝ)^n| := abs_add_le _ _
      _ = 2 := by rw [abs_pow]; norm_num
  have hs : |S-(L+c)/(Real.pi*N)| ≤ A*L/N^2 := by
    simpa [S,L,c,N,add_assoc] using hSing n hn
  have hr : |R-I/(Real.pi*N)| ≤ B/N^2 := by
    simpa only [R,I,N,hI] using hReg n hn
  have ht : |T-p/(Real.pi*N)| ≤ 2/(Real.pi*N^2) :=
    xuLegendre_center_asymptotic (Q 0) (hQ 0) n hn
  have he : deriv (fun q => xuD Q q n) 0 = (a*S+R+b*T)/D := by
    have h := xuFirstVariation_half_angular U hU hUp Q hQ n
    rw [xuHalf_profile_split U hU] at h
    apply (eq_div_iff hD.ne').mpr
    dsimp [a,b,S,R,T,D,N]
    rw [mul_comm, h]
    ring
  have hK : 2*K/N = a*((L+c)/(Real.pi*N)) + I/(Real.pi*N) + b*(p/(Real.pi*N)) := by
    dsimp [K]; ring
  have hdiff : |a*S+R+b*T-2*K/N| ≤ E*L/N^2 := by
    rw [hK, show a*S+R+b*T-(a*((L+c)/(Real.pi*N))+I/(Real.pi*N)+b*(p/(Real.pi*N))) =
      (a*(S-(L+c)/(Real.pi*N))+(R-I/(Real.pi*N)))+b*(T-p/(Real.pi*N)) by ring]
    calc
      _ ≤ |a*(S-(L+c)/(Real.pi*N))+(R-I/(Real.pi*N))| + |b*(T-p/(Real.pi*N))| := abs_add_le _ _
      _ ≤ (|a*(S-(L+c)/(Real.pi*N))| +|R-I/(Real.pi*N)|)+|b*(T-p/(Real.pi*N))| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|a| *(A*L/N^2)+B/N^2)+|b| *(2/(Real.pi*N^2)) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hr)
          (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
      _ = |a| *(A*L/N^2)+(B+2*|b| /Real.pi)/N^2 := by ring
      _ ≤ _ := by
        rw [show E*L/N^2 = |a| *(A*L/N^2)+((B+2*|b| /Real.pi)/N^2)*(L/l) by dsimp [E]; ring]
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hLratio)
  have hKbound : |K| ≤ F*L := by
    rw [show K = (a*L+(a*c+I)+b*p)/(2*Real.pi) by dsimp [K]; ring, abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    calc
      _ ≤ |a*L+(a*c+I)| +|b*p| := abs_add_le _ _
      _ ≤ |a*L| +|a*c+I| +|b*p| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |a| *L+|a*c+I| +2*|b| := by
        rw [abs_mul,abs_mul,abs_of_pos hLp, mul_comm (2 : ℝ) |b|]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      _ = |a| *L+(|a*c+I| +2*|b|) := by ring
      _ ≤ |a| *L+(|a*c+I| +2*|b|)*(L/l) :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hLratio)
      _ = F*L*(2*Real.pi) := by dsimp [F]; field_simp
  have hmain : endpointVariationMainTerm U n / (2*Real.pi*(n : ℝ)^2) = K/N^2 := by
    dsimp [endpointVariationMainTerm,K,a,b,I,L,c,N,p]
    ring
  rw [hmain,he,show (a*S+R+b*T)/D-K/N^2 =
    (a*S+R+b*T-2*K/N)/D-K/(N^2*D) by dsimp [D]; field_simp; ring]
  calc
    _ ≤ |(a*S+R+b*T-2*K/N)/D| +|K/(N^2*D)| := abs_sub _ _
    _ ≤ (E*L/N^2)/D+(F*L)/(N^2*D) := by
      rw [abs_div,abs_div,abs_of_pos hD,abs_of_pos (by positivity : 0 < N^2*D)]
      exact add_le_add (div_le_div_of_nonneg_right hdiff hD.le)
        (div_le_div_of_nonneg_right hKbound (by positivity))
    _ = (E+F)*L/(N^2*D) := by ring
    _ ≤ (E+F)*(L/N^3) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc
        N^3 = N^2*N := by ring
        _ ≤ N^2*D := by gcongr


theorem result1 : _root_.part1 :=
  by
    classical
    intro U hU
    have hU' : AnalyticOnNhd ℝ U (Set.Icc 0 (Real.pi/2)) := hU
    let W := xuReflectProfile U
    letI : Fact (XuCont W) := ⟨xuReflect_cont hU'⟩
    letI : Fact (XuSymm W) := ⟨xuReflect_symm U⟩
    refine ⟨(xuProfile_integrable_and_integral hU').1, ?_⟩
    choose Q hQ using (xuOrthogonal_exists (U₀ := W))
    refine ⟨Q, ?_, ?_⟩
    · intro q n
      refine ⟨?_, xuOrthogonal_endpoint_pos (hQ q n)⟩
      have h := hQ q n
      unfold evenAngularMonicOrthogonal at h
      simpa only [W, xuReflect_weight, halfAngularMonicOrthogonal] using h
    · obtain ⟨C,hC,hbound⟩ := xuHalf_variation_bound U hU' (xuReflect_angular U) Q hQ
      exact ⟨C,hC,fun n hn => ⟨(xuD_smooth Q hQ n).differentiable (by norm_num) 0, hbound n hn⟩⟩

