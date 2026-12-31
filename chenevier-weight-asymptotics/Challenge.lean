module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open MeasureTheory

/-- For real $q$ and $x$, this is $w_q(x) = 1$ if $x = 0$ and $w_q(x) =
\exp\left(q\log\left(\frac{\arcsin x}{x}\right)\right)$ otherwise. For $0 < |x| \leq 1$ this equals
$\left(\frac{\arcsin x}{x}\right)^q$. Lean also defines it for $|x| > 1$, where $\arcsin x$ takes
the constant value $\frac{\pi}{2}$ for $x > 1$ and $-\frac{\pi}{2}$ for $x < -1$. -/
noncomputable def xuWeight (q x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.exp (q * Real.log (Real.arcsin x / x))

/-- For real $q$, a natural number $n$ and a real polynomial $P$, this is the property that $P$ is monic
of degree $n$ and that, for every natural number $k < n$, the function $P(x)\,x^k\,w_q(x)$ is
Lebesgue integrable on $(-1,1)$ with integral $0$. Here $w_q$ is the weight xuWeight. For $n = 0$
the integral conditions are empty and the property says $P = 1$. -/
noncomputable def xuMonicOrthogonal (q : ℝ) (n : ℕ) (P : Polynomial ℝ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
  ∀ k : ℕ, k < n →
    IntegrableOn (fun x : ℝ => P.eval x * x ^ k * xuWeight q x) (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * xuWeight q x ∂volume) = 0

/-- For a family $Q$ of real polynomials $Q_{q,n}$ indexed by real $q$ and natural $n$, this is the real
quotient $\frac{Q_{q,n+1}(1)}{Q_{q,n}(1)}$ of the values at $1$ of two consecutive members. It is
$0$ by Lean's convention if $Q_{q,n}(1) = 0$. -/
noncomputable def xuEndpointRatio (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  (Q q (n + 1)).eval 1 / (Q q n).eval 1

/-- For a family $Q$ of real polynomials $Q_{q,n}$ indexed by real $q$ and natural $n$, this is the real
number $1 - 2\,\frac{Q_{q,n+1}(1)}{Q_{q,n}(1)}$. If $Q_{q,n}(1) = 0$, the quotient is $0$ by Lean's
convention and the value is $1$. -/
noncomputable def xuD (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  1 - 2 * xuEndpointRatio Q q n

/-- This is the real function $J(x) = \frac{x}{\sqrt{1-x^2}\,\arcsin x} + \frac{1}{(\arcsin x)^2} -
\frac{1}{x^2} - 1 - \frac{2}{\pi\sqrt{1-x^2}}$, defined for every real $x$. Lean sets any quotient
with zero denominator to $0$, so $J(0) = -1 - \frac{2}{\pi}$, and for $|x| \geq 1$, where Lean's
square root of $1 - x^2$ is $0$, the first and last terms are $0$. On $0 < |x| < 1$ the formula has
its ordinary meaning. -/
noncomputable def xuJStar (x : ℝ) : ℝ :=
  x / (Real.sqrt (1 - x ^ 2) * Real.arcsin x) +
  1 / (Real.arcsin x) ^ 2 - 1 / x ^ 2 - 1 -
  2 / (Real.pi * Real.sqrt (1 - x ^ 2))

/-- This is the real constant $\frac{\gamma + 4\log 2}{\pi^2} + \frac{1}{2\pi}\int_{(0,1)}
\frac{J(x)}{\sqrt{1-x^2}}\,dx$, where $\gamma$ is the Euler-Mascheroni constant and $J$ is the
function xuJStar. The integral is a Lebesgue integral, which Lean would set to $0$ if the integrand
were not integrable. -/
noncomputable def xuClin : ℝ :=
  (Real.eulerMascheroniConstant + 4 * Real.log 2) / Real.pi ^ 2 +
  (1 / (2 * Real.pi)) *
    (∫ x in Set.Ioo (0 : ℝ) 1, xuJStar x / Real.sqrt (1 - x ^ 2) ∂volume)

def part1 : Prop :=
  IntegrableOn (fun x : ℝ => xuJStar x / Real.sqrt (1 - x ^ 2)) (Set.Ioo 0 1) volume ∧
  ∃ Q : ℝ → ℕ → Polynomial ℝ,
    (∀ (q : ℝ) (n : ℕ),
      xuMonicOrthogonal q n (Q q n) ∧
      0 < (Q q n).eval 1 ∧
      (∀ P : Polynomial ℝ, xuMonicOrthogonal q n P → P = Q q n)) ∧
    ∀ q₀ : ℝ, 0 < q₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
          |xuD Q q n -
            (-(1 : ℝ) / (2 * (n : ℝ) + 1) +
              q / (n : ℝ) ^ 2 *
                (Real.log (n : ℝ) / Real.pi ^ 2 + xuClin))| ≤
            C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 3


end
public section
open MeasureTheory


theorem theorem_1_xus_asymptotic_conjecture : _root_.part1 :=
  by sorry
