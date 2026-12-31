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


theorem proposition_10_sharp_recurrence_coefficient_asymptotics : _root_.part1 :=
  by sorry
