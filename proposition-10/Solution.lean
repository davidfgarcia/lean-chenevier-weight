module

public import SolutionPart1
import all SolutionPart1

public section

open MeasureTheory

open Polynomial in
private theorem xuRecurrence_identities (Q p : ℝ → ℕ → Polynomial ℝ) (a b : ℝ → ℕ → ℝ)
    (hQ : ∀ q n, xuMonicOrthogonal q n (Q q n)) (hp : xuTiltedRecurrence p a b) :
    ∀ q n, 1 ≤ n →
      (a q n)^2 = (1/4 : ℝ)*(1-(xuD Q q n)^2) ∧
      b q n = (1/2 : ℝ)*(xuD Q q n-xuD Q q (n+1)) := by
  classical
  intro q n hn
  have hw := xuWeight_continuous q
  let l := fun k => (p q k).leadingCoeff
  let R := fun k => C (l k)⁻¹*p q k
  let r := fun k => xuEndpointRatio Q q k
  have hl (k : ℕ) : 0 < l k := (hp.1 q k).2
  have hd (k : ℕ) : (p q k).natDegree = k := (hp.1 q k).1
  have hR (k : ℕ) : IsMonicOfDegree (R k) k := by
    refine ⟨?_,?_⟩
    · dsimp only [R]; rw [natDegree_C_mul (inv_ne_zero (hl k).ne'),hd]
    · unfold Monic
      dsimp only [R]; rw [leadingCoeff_mul,leadingCoeff_C,show (p q k).leadingCoeff=l k from rfl,inv_mul_cancel₀ (hl k).ne']
  have hO (k : ℕ) (S : Polynomial ℝ) (hS : S.natDegree < k) :
      (∫ x in Set.Ioo (-1 : ℝ) 1, (R k).eval x*S.eval x*(1-x)*xuWeight q x ∂volume) = 0 := by
    obtain ⟨c,hc⟩ := xuFinite_polynomial_expansion (p q)
      (fun j => ⟨hd j,leadingCoeff_ne_zero.mp (hl j).ne'⟩) (k-1) S (by omega)
    rw [hc]
    simp only [R,eval_mul,eval_C,eval_finsetSum]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [integral_finsetSum _ (fun j _ => xuIntegral_continuous _ (by fun_prop))]
    apply Finset.sum_eq_zero; intro j hj
    rw [show (fun x => (l k)⁻¹*(p q k).eval x*(c j*(p q j).eval x)*(1-x)*xuWeight q x) =
      fun x => ((l k)⁻¹*c j)*((p q k).eval x*(p q j).eval x*xuTiltedWeight q x) from
        funext (fun x => by unfold xuTiltedWeight; ring),integral_const_mul,(hp.2.1 q k j).2,
      if_neg (by have := j.isLt; omega : k ≠ (j : ℕ)),mul_zero]
  have hscale (k : ℕ) : p q k = C (l k)*R k := by
    dsimp only [R]; rw [← mul_assoc,← C_mul,mul_inv_cancel₀ (hl k).ne',C_1,one_mul]
  have hcoef (k : ℕ) : (p q k).coeff k = l k := by
    simpa only [hd k] using (show (p q k).coeff (p q k).natDegree = l k from coeff_natDegree)
  have hzero (i j : ℕ) (hij : i<j) : (p q i).coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hij)
  have ha (k : ℕ) : a q (k+1) = l k/l (k+1) := by
    have he := congrArg (fun F : Polynomial ℝ => F.coeff (k+1)) (hp.2.2.2.2 q k)
    simp only [coeff_X_mul,coeff_add,coeff_C_mul,hcoef,hzero k (k+1) (by omega),mul_zero,add_zero] at he
    have hz : (if k=0 then (0 : Polynomial ℝ) else C (a q k)*p q (k-1)).coeff (k+1) = 0 := by
      split <;> simp only [coeff_zero,coeff_C_mul,hzero (k-1) (k+1) (by omega),mul_zero]
    rw [hz,add_zero] at he
    exact (eq_div_iff (hl (k+1)).ne').2 he.symm
  let h := fun k => ∫ x in Set.Ioo (-1 : ℝ) 1, (Q q k).eval x^2*xuWeight q x ∂volume
  let g := fun k => ∫ x in Set.Ioo (-1 : ℝ) 1, (R k).eval x^2*(1-x)*xuWeight q x ∂volume
  have hg (k : ℕ) : g k = (l k)⁻¹^2 := by
    simp only [g,R,eval_mul,eval_C]
    rw [show (fun x => ((l k)⁻¹*(p q k).eval x)^2*(1-x)*xuWeight q x) =
      fun x => (l k)⁻¹^2*((p q k).eval x*(p q k).eval x*xuTiltedWeight q x) from
      funext (fun x => by unfold xuTiltedWeight; ring),integral_const_mul,(hp.2.1 q k k).2,if_pos rfl,mul_one]
  have hnorm (k : ℕ) : g k = r k*h k :=
    xuChristoffel_norm_of_orthogonal (hQ q k) (hQ q (k+1)) (hR k) (hO k)
  have hr (k : ℕ) : r k > 0 :=
    div_pos (xuOrthogonal_endpoint_pos (hQ q (k+1))) (xuOrthogonal_endpoint_pos (hQ q k))
  have hh (k : ℕ) : h k > 0 :=
    xuNorm_pos _ (xuWeight_continuous q) (fun x _ => xuWeight_pos q x) _ (hQ q k).1.ne_zero
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrat : g (k+1)/g k = r (k+1)*(1-r (k+1)) := by
    rw [hnorm,hnorm,show r (k+1)*h (k+1)/(r k*h k) = r (k+1)/r k*(h (k+1)/h k) by ring,
      xuEndpoint_norm_ratio q (Q q) (hQ q) k]
    change r (k+1)/r k*(r k*(1-r (k+1))) = _
    field_simp [(hr k).ne']
  constructor
  · rw [ha,← show g (k+1)/g k = (l k/l (k+1))^2 by rw [hg,hg]; field_simp [(hl k).ne',(hl (k+1)).ne'] <;> ring,hrat]
    change r (k+1)*(1-r (k+1)) = (1/4 : ℝ)*(1-(1-2*r (k+1))^2)
    ring
  · have hc := xuChristoffel_recurrence q (Q q) R (hQ q) hR hO k
    change X*R (k+1) = R (k+2)+C (r (k+2)-r (k+1))*R (k+1)+
      C (r (k+1)*(1-r (k+1)))*R k at hc
    have he := hp.2.2.2.2 q (k+1)
    rw [if_neg (by omega : k+1≠0),Nat.add_sub_cancel,ha] at he
    simp_rw [hscale] at he
    rw [show X*(C (l (k+1))*R (k+1)) = C (l (k+1))*(X*R (k+1)) by ring,hc] at he
    simp only [mul_add,← mul_assoc,← C_mul,div_mul_cancel₀ _ (hl (k+2)).ne'] at he
    have he' := congrArg (fun F : Polynomial ℝ => F.coeff (k+1)) he
    have hcoeff : (R (k+1)).coeff (k+1)=1 := by
      simpa only [(hR (k+1)).natDegree_eq] using (hR (k+1)).monic.coeff_natDegree
    have hz : (R k).coeff (k+1)=0 := coeff_eq_zero_of_natDegree_lt (by rw [(hR k).natDegree_eq]; omega)
    simp only [coeff_add,coeff_C_mul,hcoeff,hz,mul_one,mul_zero,add_zero] at he'
    have hEq : b q (k+1)=r (k+2)-r (k+1) := by
      apply mul_left_cancel₀ (hl (k+1)).ne'
      linarith
    rw [hEq]
    change r (k+2)-r (k+1) = (1/2 : ℝ)*((1-2*r (k+1))-(1-2*r (k+2)))
    ring

private theorem xuLinear_log_bound (L : ℝ) (hL : Real.log 2 ≤ L) :
    |L/Real.pi^2+xuClin| ≤ (1/Real.pi^2+|xuClin| /Real.log 2)*L := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 := hl.trans_le hL
  calc
    _ ≤ |L/Real.pi^2|+|xuClin| := abs_add_le _ _
    _ = L/Real.pi^2+|xuClin| := by rw [abs_of_nonneg (by positivity : 0 ≤ L/Real.pi^2)]
    _ ≤ L/Real.pi^2+|xuClin| /Real.log 2*L := by
      apply add_le_add_right
      calc
        |xuClin| = |xuClin| /Real.log 2*Real.log 2 := by field_simp
        _ ≤ _ := by gcongr
    _ = _ := by ring

private theorem xuScaled_error_bound (q N L C E : ℝ)
    (hN : 0 < N) (hL : Real.log 2 ≤ L) (hLN : L ≤ N) (hC : 0 ≤ C)
    (hE : |E-q/N^2*(L/Real.pi^2+xuClin)| ≤ C* |q| *L^2/N^3) :
    |N^2*E-q*(L/Real.pi^2+xuClin)| ≤ C* |q| *L^2/N ∧
    |N^2*E| ≤ (C+1/Real.pi^2+|xuClin| /Real.log 2)* |q| *L := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := hlog2.trans_le hL
  have he : |N^2*E-q*(L/Real.pi^2+xuClin)| ≤ C* |q| *L^2/N := by
    rw [show N^2*E-q*(L/Real.pi^2+xuClin) = N^2*(E-q/N^2*(L/Real.pi^2+xuClin)) by field_simp]
    rw [abs_mul,abs_of_pos (by positivity : 0 < N^2)]
    calc
      _ ≤ N^2*(C* |q| *L^2/N^3) := by gcongr
      _ = _ := by field_simp
  refine ⟨he,?_⟩
  calc
    _ ≤ |N^2*E-q*(L/Real.pi^2+xuClin)|+|q*(L/Real.pi^2+xuClin)| := by
      convert abs_add_le (N^2*E-q*(L/Real.pi^2+xuClin)) (q*(L/Real.pi^2+xuClin)) using 2 <;> ring
    _ ≤ C* |q| *L^2/N+|q| *((1/Real.pi^2+|xuClin| /Real.log 2)*L) := by
      rw [abs_mul]
      exact add_le_add he (mul_le_mul_of_nonneg_left (xuLinear_log_bound L hL) (abs_nonneg q))
    _ ≤ C* |q| *L+|q| *((1/Real.pi^2+|xuClin| /Real.log 2)*L) := by
      apply add_le_add_left
      rw [show C* |q| *L^2/N = (C* |q| *L)*(L/N) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hN).2 hLN)
    _ = _ := by ring

private theorem xuNear_half (a d : ℝ) (ha : 0 ≤ a) (h : a^2 = (1/4 : ℝ)*(1-d^2)) :
    |a-1/2| ≤ d^2/2 := by
  have ht : 0 < a+1/2 := by positivity
  have he : |a-1/2| *(a+1/2)=d^2/4 := by
    rw [← abs_of_pos ht,← abs_mul,show (a-1/2)*(a+1/2)=a^2-1/4 by ring,h]
    rw [show (1/4 : ℝ)*(1-d^2)-1/4 = -(d^2/4) by ring,abs_neg,abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg (a-1/2)) ha]

private theorem xuA_pointwise (q q₀ C N L E A A₀ : ℝ)
    (hq₀ : 0 < q₀) (hq : |q| ≤ q₀) (hC : 0 < C) (hN : 2 ≤ N)
    (hL : Real.log 2 ≤ L) (hLN : L ≤ N)
    (hE : |E-q/N^2*(L/Real.pi^2+xuClin)| ≤ C* |q| *L^2/N^3)
    (ha : 0 < A) (ha₀ : 0 < A₀)
    (ha2 : A^2 = (1/4 : ℝ)*(1-(-1/(2*N+1)+E)^2))
    (ha02 : A₀^2 = (1/4 : ℝ)*(1-(-1/(2*N+1))^2)) :
    let K := C+1/Real.pi^2+|xuClin| /Real.log 2
    let D := ((1+K*q₀)^2+1)/2
    |A-A₀-q/(4*N^3)*(L/Real.pi^2+xuClin)| ≤
      (C+K/Real.log 2+K^2*q₀+K*D/Real.log 2)* |q| *L^2/N^4 := by
  intro K D
  let s := L/Real.pi^2+xuClin
  let e := N^2*E
  let t := A+A₀
  have hN0 : 0 < N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := hlog2.trans_le hL
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨he,heb⟩ := xuScaled_error_bound q N L C E hN0 hL hLN hC.le hE
  change |e-q*s| ≤ _ at he
  change |e| ≤ K* |q| *L at heb
  have hs : |s| ≤ K*L := by
    apply (xuLinear_log_bound L hL).trans
    dsimp [K]; linarith [mul_nonneg hC.le hL0.le]
  have hEbound : |E| ≤ K*q₀/N := by
    rw [show E=e/N^2 by dsimp [e]; field_simp,abs_div,abs_of_pos (by positivity : 0 < N^2)]
    calc
      _ ≤ K* |q| *L/N^2 := by gcongr
      _ ≤ K*q₀*N/N^2 := by gcongr
      _ = _ := by field_simp
  have hdb : |-1/(2*N+1)| ≤ 1/N := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*N+1)]
    norm_num
    gcongr
    linarith
  have hd : |-1/(2*N+1)+E| ≤ (1+K*q₀)/N := by
    calc
      _ ≤ |-1/(2*N+1)|+|E| := abs_add_le _ _
      _ ≤ 1/N+K*q₀/N := add_le_add hdb hEbound
      _ = _ := by ring
  have ht : |1-t| ≤ D/N^2 := by
    have h1 := xuNear_half A _ ha.le ha2
    have h0 := xuNear_half A₀ _ ha₀.le ha02
    calc
      _ = |(A-1/2)+(A₀-1/2)| := by rw [← abs_neg]; congr 1; dsimp [t]; ring
      _ ≤ |A-1/2|+|A₀-1/2| := abs_add_le _ _
      _ ≤ (-1/(2*N+1)+E)^2/2+(-1/(2*N+1))^2/2 := add_le_add h1 h0
      _ ≤ ((1+K*q₀)/N)^2/2+(1/N)^2/2 := by
        rw [← sq_abs (-1/(2*N+1)+E),← sq_abs (-1/(2*N+1))]
        gcongr
      _ = _ := by dsimp [D]; ring
  have ht0 : 1/4 ≤ t := by
    have hz : (-1/(2*N+1))^2 ≤ (1/2 : ℝ)^2 := by
      rw [← sq_abs (-1/(2*N+1))]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact hdb.trans (by apply (div_le_iff₀ hN0).2; linarith)
    dsimp [t]
    nlinarith
  have hsq : A^2-A₀^2 = E/(2*(2*N+1))-E^2/4 := by
    rw [ha2,ha02]; field_simp <;> ring
  have hcalc : (4*N^3*(A-A₀)-q*s)*t =
      (e-q*s)-e/(2*N+1)-e^2/N+q*s*(1-t) := by
    dsimp [t,e]
    calc
      _ = 4*N^3*(A^2-A₀^2)-q*s*(A+A₀) := by ring
      _ = _ := by rw [hsq]; field_simp <;> ring
  have hsmall : |e/(2*N+1)| ≤ K/Real.log 2* |q| *L^2/N := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*N+1)]
    calc
      _ ≤ K* |q| *L/(2*N+1) := by gcongr
      _ ≤ K* |q| *L/N := by
        exact div_le_div_of_nonneg_left (by positivity) hN0 (by linarith)
      _ ≤ _ := by
        rw [show K/Real.log 2* |q| *L^2/N = (K* |q| *L/N)*(L/Real.log 2) by ring]
        exact le_mul_of_one_le_right (by positivity) ((le_div_iff₀ hlog2).2 (by simpa using hL))
  have hsqb : |e^2/N| ≤ K^2*q₀* |q| *L^2/N := by
    rw [abs_div,abs_of_pos hN0,abs_pow]
    apply div_le_div_of_nonneg_right _ hN0.le
    calc
      _ ≤ (K* |q| *L)^2 := by gcongr
      _ = K^2* |q| *L^2* |q| := by ring
      _ ≤ K^2* |q| *L^2*q₀ := by gcongr
      _ = _ := by ring
  have hlast : |q*s*(1-t)| ≤ K*D/Real.log 2* |q| *L^2/N := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |q| *(K*L)*(D/N^2) := by gcongr
      _ = (K*D* |q| *L/N)*(1/N) := by ring
      _ ≤ (K*D* |q| *L/N)*1 := by
        gcongr
        exact (div_le_one hN0).2 (by linarith)
      _ ≤ _ := by
        rw [mul_one,show K*D/Real.log 2* |q| *L^2/N = (K*D* |q| *L/N)*(L/Real.log 2) by ring]
        exact le_mul_of_one_le_right (by positivity) ((le_div_iff₀ hlog2).2 (by simpa using hL))
  have hf : (1/4 : ℝ)* |4*N^3*(A-A₀)-q*s| ≤
      (C+K/Real.log 2+K^2*q₀+K*D/Real.log 2)* |q| *L^2/N := by
    calc
      _ ≤ |(4*N^3*(A-A₀)-q*s)*t| := by
        rw [abs_mul,abs_of_nonneg (by linarith [ht0] : 0 ≤ t),mul_comm (1/4 : ℝ)]
        exact mul_le_mul_of_nonneg_left ht0 (abs_nonneg _)
      _ ≤ |e-q*s|+|e/(2*N+1)|+|e^2/N|+|q*s*(1-t)| := by
        rw [hcalc]
        have h1 := abs_sub (e-q*s) (e/(2*N+1))
        have h2 := abs_sub (e-q*s-e/(2*N+1)) (e^2/N)
        have h3 := abs_add_le (e-q*s-e/(2*N+1)-e^2/N) (q*s*(1-t))
        linarith
      _ ≤ _ := by
        calc
          _ ≤ C* |q| *L^2/N+K/Real.log 2* |q| *L^2/N+K^2*q₀* |q| *L^2/N+K*D/Real.log 2* |q| *L^2/N :=
            add_le_add (add_le_add (add_le_add he hsmall) hsqb) hlast
          _ = _ := by ring
  rw [show 4*N^3*(A-A₀)-q*s = 4*N^3*(A-A₀-q/(4*N^3)*s) by field_simp,abs_mul,
    abs_of_pos (by positivity : 0 < 4*N^3)] at hf
  apply (le_div_iff₀ (by positivity : 0 < N^4)).2
  have hh := mul_le_mul_of_nonneg_right hf hN0.le
  change |A-A₀-q/(4*N^3)*s| * N^4 ≤ _
  calc
    _ = (1/4 : ℝ)*(4*N^3*|A-A₀-q/(4*N^3)*s|)*N := by ring
    _ ≤ _ := hh.trans_eq (by field_simp)

private theorem xuLog_tail_step (x : ℝ) (hx : 2 ≤ x) :
    Real.log x/x^3 ≤ (Real.log x+1)/(2*(x-1)^2) -
      (Real.log (x+1)+1)/(2*x^2) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl : Real.log (x+1) ≤ Real.log x+1/x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    rw [Real.log_div (by positivity) hx0.ne',show (x+1)/x-1=1/x by field_simp <;> ring] at h
    linarith
  have hcoef : 1/x^3 ≤ (2*x-1)/(2*(x-1)^2*x^2) := by
    apply (div_le_div_iff₀ (by positivity : 0 < x^3) (by positivity : 0 < 2*(x-1)^2*x^2)).2
    have h : 2*(x-1)^2 ≤ (2*x-1)*x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  calc
    _ ≤ (Real.log x+1)*(1/x^3)-1/(2*x^3) := by
      apply (le_of_sub_nonneg)
      have h : 0 ≤ 1/(2*x^3) := by positivity
      convert h using 1 <;> ring
    _ ≤ (Real.log x+1)*((2*x-1)/(2*(x-1)^2*x^2))-1/(2*x^3) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hcoef (by linarith)) _
    _ = (Real.log x+1)/(2*(x-1)^2)-(Real.log x+1+1/x)/(2*x^2) := by
      field_simp
      <;> ring
    _ ≤ _ := by
      apply sub_le_sub le_rfl
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith

open Filter Topology in
private theorem xuB_frequently (E B : ℕ → ℝ) (q C : ℝ) (hC : 0 < C)
    (hE : ∀ n : ℕ, 2 ≤ n →
      |E n-q/(n : ℝ)^2*(Real.log (n : ℝ)/Real.pi^2+xuClin)| ≤
        C* |q| *(Real.log (n : ℝ))^2/(n : ℝ)^3)
    (hB : ∀ n : ℕ, 2 ≤ n → B n = (E n-E (n+1))/2)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ |q| /Real.pi^2-ε < (n : ℝ)^3* |B n| /Real.log (n : ℝ) := by
  let κ := |q| /Real.pi^2-ε
  let g := fun n : ℕ => (Real.log (n : ℝ)+1)/(2*((n : ℝ)-1)^2)
  let K := C+1/Real.pi^2+|xuClin| /Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl (n : ℕ) (hn : 2 ≤ n) : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hnpos (n : ℕ) (hn : 2 ≤ n) : 0 < (n : ℝ) := by positivity
  have hlogpos (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := hlog2.trans_le (hl n hn)
  have hlN (n : ℕ) (hn : 2 ≤ n) : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (hnpos n hn)).trans (by linarith)
  by_contra! h
  have hκ : 0 ≤ κ := by
    have hh := h (max N 2) (le_max_left _ _) (le_max_right _ _)
    exact (by positivity : 0 ≤ (↑(max N 2) : ℝ)^3* |B (max N 2)| /Real.log (↑(max N 2) : ℝ)).trans hh
  have hstep (n : ℕ) (hn : max N 2 ≤ n) : |E n-E (n+1)| ≤ 2*κ*(g n-g (n+1)) := by
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hpos := hnpos n hn2
    have hb := h n ((le_max_left N 2).trans hn) hn2
    change (n : ℝ)^3* |B n| /Real.log (n : ℝ) ≤ κ at hb
    have hbb : |B n| ≤ κ*(Real.log (n : ℝ)/(n : ℝ)^3) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)^3)).2
      linarith [(div_le_iff₀ (hlogpos n hn2)).mp hb]
    rw [hB n hn2,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)] at hbb
    have hg := xuLog_tail_step (n : ℝ) (by exact_mod_cast hn2)
    have he : g n-g (n+1) =
        (Real.log (n : ℝ)+1)/(2*((n : ℝ)-1)^2)-
          (Real.log ((n : ℝ)+1)+1)/(2*(n : ℝ)^2) := by
      dsimp [g]; push_cast; ring
    rw [he]
    have haux := mul_le_mul_of_nonneg_left hg hκ
    linarith
  have hlimE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _
      (tendsto_const_div_atTop_nhds_zero_nat (K* |q|))
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [sub_zero,Real.norm_eq_abs]
    have hb := (xuScaled_error_bound q (n : ℝ) (Real.log (n : ℝ)) C (E n)
      (hnpos n hn) (hl n hn) (hlN n hn) hC.le (hE n hn)).2
    change |(n : ℝ)^2*E n| ≤ K* |q| *Real.log (n : ℝ) at hb
    rw [abs_mul,abs_of_pos (by positivity : 0 < (n : ℝ)^2)] at hb
    apply (le_div_iff₀ (hnpos n hn)).2
    have hh : (n : ℝ)^2* |E n| ≤ K* |q| *(n : ℝ) :=
      hb.trans (mul_le_mul_of_nonneg_left (hlN n hn) (by dsimp [K]; positivity))
    exact le_of_mul_le_mul_left (by convert hh using 1 <;> ring) (hnpos n hn)
  have htel (n : ℕ) (hn : max N 2 ≤ n) (m : ℕ) :
      |E n-E (n+m)| ≤ 2*κ*(g n-g (n+m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        _ ≤ |E n-E (n+m)|+|E (n+m)-E (n+m+1)| := by
          convert abs_add_le (E n-E (n+m)) (E (n+m)-E (n+m+1)) using 2 <;> ring
        _ ≤ 2*κ*(g n-g (n+m))+2*κ*(g (n+m)-g (n+m+1)) :=
          add_le_add ih (hstep (n+m) (by omega))
        _ = _ := by ring
  have htail (n : ℕ) (hn : max N 2 ≤ n) : |E n| ≤ 2*κ*g n := by
    have he : Tendsto (fun m : ℕ => E (n+m)) atTop (𝓝 0) :=
      hlimE.comp (tendsto_atTop_mono (fun m => show m ≤ n+m by omega) tendsto_id)
    have hlim := (tendsto_const_nhds (x := E n)).sub he |>.abs
    simp only [sub_zero] at hlim
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro m
    have hg : 0 ≤ g (n+m) := by
      dsimp [g]
      have hlog := hlogpos (n+m) (by omega)
      positivity
    exact (htel n hn m).trans (by nlinarith)
  have hine : ∀ᶠ n : ℕ in atTop, |q| /Real.pi^2 ≤
      2*κ*((1+1/Real.log (n : ℝ))/(2*(1-1/(n : ℝ))^2))+
      |q*xuClin| /Real.log (n : ℝ)+C* |q| *(Real.log (n : ℝ)/(n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    let x : ℝ := n
    let L := Real.log x
    have hx : 0 < x := hnpos n hn2
    have hL : 0 < L := hlogpos n hn2
    have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hn2
    have hex : 0 < x-1 := by linarith
    have he := (xuScaled_error_bound q x L C (E n) hx (hl n hn2) (hlN n hn2) hC.le (hE n hn2)).1
    have hs : |q/Real.pi^2| ≤
        |x^2*E n| /L+|q*xuClin| /L+C* |q| *(L/x) := by
      have hA : |q/Real.pi^2*L| ≤ |x^2*E n|+|q*xuClin|+|x^2*E n-q*(L/Real.pi^2+xuClin)| := by
        calc
          _ = |x^2*E n-q*xuClin-(x^2*E n-q*(L/Real.pi^2+xuClin))| := by congr 1; ring
          _ ≤ _ := by
            have h1 := abs_sub (x^2*E n) (q*xuClin)
            have h2 := abs_sub (x^2*E n-q*xuClin) (x^2*E n-q*(L/Real.pi^2+xuClin))
            linarith
      rw [abs_mul,abs_of_pos hL] at hA
      calc
        _ ≤ (|x^2*E n|+|q*xuClin|+C* |q| *L^2/x)/L := (le_div_iff₀ hL).2 (by linarith)
        _ = _ := by field_simp <;> ring
    rw [abs_div,abs_of_pos (by positivity : 0 < Real.pi^2),abs_mul,
      abs_of_pos (by positivity : 0 < x^2)] at hs
    have hbound : x^2* |E n| /L ≤ 2*κ*((1+1/L)/(2*(1-1/x)^2)) := by
      calc
        _ ≤ x^2*(2*κ*g n)/L := by gcongr; exact htail n hn
        _ = _ := by
          change x^2*(2*κ*((L+1)/(2*(x-1)^2)))/L = _
          field_simp [hx.ne',hL.ne',hex.ne'] <;> ring
    exact hs.trans (by linarith)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hinvlog : Tendsto (fun n : ℕ => 1/Real.log (n : ℝ)) atTop (𝓝 0) :=
    hlog.const_div_atTop 1
  have hinvn : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlogdiv : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have hg : Tendsto (fun n : ℕ => (1+1/Real.log (n : ℝ))/(2*(1-1/(n : ℝ))^2)) atTop (𝓝 (1/2 : ℝ)) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).add hinvlog).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hinvn).pow 2 |>.const_mul 2) (by norm_num) using 1 <;> norm_num
  have hf := ((hg.const_mul (2*κ)).add (hlog.const_div_atTop |q*xuClin|)).add
    (hlogdiv.const_mul (C* |q|))
  have hcon := le_of_tendsto_of_tendsto tendsto_const_nhds hf hine
  simp only [add_zero,mul_zero] at hcon
  dsimp [κ] at hcon
  linarith

private theorem xuRecurrence_asymptotics (Q : ℝ → ℕ → Polynomial ℝ) (a b : ℝ → ℕ → ℝ)
    (hD0 : ∀ n : ℕ, xuD Q 0 n = -1/(2*(n : ℝ)+1))
    (ha : ∀ q n, 1 ≤ n → 0 < a q n)
    (hid : ∀ q n, 1 ≤ n →
      (a q n)^2 = (1/4 : ℝ)*(1-(xuD Q q n)^2) ∧
      b q n = (1/2 : ℝ)*(xuD Q q n-xuD Q q (n+1)))
    (hsharp : ∀ q₀ : ℝ, 0 < q₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
        |xuD Q q n - (-(1 : ℝ)/(2*(n : ℝ)+1)+
          q/(n : ℝ)^2*(Real.log (n : ℝ)/Real.pi^2+xuClin))| ≤
          C* |q| *(Real.log (n : ℝ))^2/(n : ℝ)^3) :
    (∀ q₀ : ℝ, 0 < q₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
        |a q n-a 0 n-q/(4*(n : ℝ)^3)*(Real.log (n : ℝ)/Real.pi^2+xuClin)| ≤
          C* |q| *(Real.log (n : ℝ))^2/(n : ℝ)^4) ∧
    (∀ q : ℝ, q ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
        |q|/Real.pi^2-ε < (n : ℝ)^3* |b q n-b 0 n| /Real.log (n : ℝ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro q₀ hq₀
    obtain ⟨C,hC,hC'⟩ := hsharp q₀ hq₀
    let K := C+1/Real.pi^2+|xuClin|/Real.log 2
    let D := ((1+K*q₀)^2+1)/2
    refine ⟨C+K/Real.log 2+K^2*q₀+K*D/Real.log 2, by dsimp [K,D]; positivity,?_⟩
    intro q n hq hn
    let x : ℝ := n
    let L := Real.log x
    let E := xuD Q q n-xuD Q 0 n
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn
    have hx0 : 0 < x := by linarith
    have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
    have hLN : L ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have he : |E-q/x^2*(L/Real.pi^2+xuClin)| ≤ C* |q| *L^2/x^3 := by
      rw [show E-q/x^2*(L/Real.pi^2+xuClin) =
        xuD Q q n-(-1/(2*x+1)+q/x^2*(L/Real.pi^2+xuClin)) by dsimp [E,x]; rw [hD0]; ring]
      exact hC' q n hq hn
    have hEq : -1/(2*x+1)+E = xuD Q q n := by dsimp [E,x]; rw [hD0]; ring
    have h1 : (a q n)^2 = (1/4 : ℝ)*(1-(-1/(2*x+1)+E)^2) := by
      rw [hEq]; exact (hid q n (by omega)).1
    have h0 : (a 0 n)^2 = (1/4 : ℝ)*(1-(-1/(2*x+1))^2) := by
      have h := (hid 0 n (by omega)).1
      rw [hD0] at h
      exact h
    exact xuA_pointwise q q₀ C x L E (a q n) (a 0 n) hq₀ hq hC hx hL hLN he
      (ha q n (by omega)) (ha 0 n (by omega)) h1 h0
  · intro q hq ε hε N
    obtain ⟨C,hC,hC'⟩ := hsharp (|q|+1) (by positivity)
    let E := fun n => xuD Q q n-xuD Q 0 n
    let B := fun n => b q n-b 0 n
    have he (n : ℕ) (hn : 2 ≤ n) :
      |E n-q/(n : ℝ)^2*(Real.log (n : ℝ)/Real.pi^2+xuClin)| ≤
        C* |q| *(Real.log (n : ℝ))^2/(n : ℝ)^3 := by
      have hh := hC' q n (by linarith) hn
      rw [← hD0 n] at hh
      convert hh using 1 <;> congr 1 <;> dsimp [E] <;> ring
    have hb (n : ℕ) (hn : 2 ≤ n) : B n = (E n-E (n+1))/2 := by
      dsimp [B,E]
      rw [(hid q n (by omega)).2,(hid 0 n (by omega)).2]
      ring
    exact xuB_frequently E B q C hC he hb ε hε N


theorem proposition_10_sharp_recurrence_coefficient_asymptotics : _root_.part1 :=
  by
    classical
    choose Q hQ using xuOrthogonal_exists
    refine ⟨⟨Q, fun q n => ⟨hQ q n, xuOrthogonal_endpoint_pos (hQ q n)⟩⟩,
      xuTilted_exists Q hQ, xuJStar_integrable, ?_⟩
    intro Q' p a b hQ' hp
    have h := fun q n => (hQ' q n).1
    have hi := xuRecurrence_identities Q' p a b h hp
    exact ⟨hi, xuRecurrence_asymptotics Q' a b (xuD_zero Q' (h 0)) hp.2.2.2.1 hi
      (xuSharpD Q' h)⟩

