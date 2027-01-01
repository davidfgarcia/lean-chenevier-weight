module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open MeasureTheory

/-- For a function $W : \mathbb{R} \to \mathbb{R}$ and real $q$, $x$, this is the positive real number
$\exp(q W(\arccos x))$. Lean extends $\arccos$ to all real arguments, with value $\pi$ for $x \le
-1$ and $0$ for $x \ge 1$; the definition does not require $W$ to be even. -/
noncomputable def evenAngularWeight (W : ℝ → ℝ) (q x : ℝ) : ℝ :=
  Real.exp (q * W (Real.arccos x))

/-- For real $\alpha$, $\delta$, $q$, $x$ and a function $W : \mathbb{R} \to \mathbb{R}$, this is the
real number $(1-x)^{\alpha} (1+x)^{\delta} \exp(q W(\arccos x))$. It is defined for every real $x$
through Lean's conventions for real powers and $\arccos$, but for $x \in (-1,1)$ both bases are
positive and the formula has its ordinary meaning. -/
noncomputable def jacobiAngularWeight (α δ : ℝ) (W : ℝ → ℝ) (q x : ℝ) : ℝ :=
  Real.rpow (1 - x) α * Real.rpow (1 + x) δ * evenAngularWeight W q x

/-- For real $\alpha$, $\delta$, a function $W : \mathbb{R} \to \mathbb{R}$ and a family of real
polynomials $p_{q,n}$ indexed by real $q$ and natural $n \ge 0$, this is the property that, for
every $q$ and $n$, $p_{q,n}$ has degree $n$ and positive leading coefficient, and that, for every
$q$, the sequence is orthonormal on $(-1,1)$ for the weight $w_q(x) = (1-x)^{\alpha} (1+x)^{\delta}
\exp(q W(\arccos x))$. Orthonormality means that each product $p_{q,i} p_{q,j} w_q$ is Lebesgue
integrable on $(-1,1)$, with integral $1$ if $i = j$ and $0$ otherwise. -/
noncomputable def jacobiAngularOrthonormal (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) : Prop :=
  (∀ (q : ℝ) (n : ℕ), (p q n).natDegree = n ∧ 0 < (p q n).leadingCoeff) ∧
  (∀ (q : ℝ) (i j : ℕ),
    IntegrableOn (fun x : ℝ => (p q i).eval x * (p q j).eval x * jacobiAngularWeight α δ W q x) (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, (p q i).eval x * (p q j).eval x * jacobiAngularWeight α δ W q x ∂volume) = (if i = j then 1 else 0))

/-- For given $\alpha$, $\delta$, $W$, a polynomial family $p_{q,n}$ and real $q$, this is the real
sequence in $n$ whose value at $n = 0$ is $0$ and whose value at $n \ge 1$ is $\int_{-1}^{1} x \,
p_{q,n-1}(x) p_{q,n}(x) w_q(x) \, dx$, where $w_q(x) = (1-x)^{\alpha} (1+x)^{\delta} \exp(q
W(\arccos x))$. The definition accepts any polynomial family, and Lean gives the integral the value
$0$ if the integrand is not integrable. -/
noncomputable def jacobiAngularA (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∫ x in Set.Ioo (-1 : ℝ) 1, x * (p q n).eval x * (p q (n + 1)).eval x * jacobiAngularWeight α δ W q x ∂volume

/-- For given $\alpha$, $\delta$, $W$, a polynomial family $p_{q,n}$, real $q$ and natural $n \ge 0$,
this is the real number $\int_{-1}^{1} x \, p_{q,n}(x)^2 w_q(x) \, dx$, where $w_q(x) =
(1-x)^{\alpha} (1+x)^{\delta} \exp(q W(\arccos x))$. The definition accepts any polynomial family,
and Lean gives the integral the value $0$ if the integrand is not integrable. -/
noncomputable def jacobiAngularB (α δ : ℝ) (W : ℝ → ℝ) (p : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (-1 : ℝ) 1, x * ((p q n).eval x) ^ 2 * jacobiAngularWeight α δ W q x ∂volume

def part1 : Prop :=
  ∀ (α δ : ℝ) (W : ℝ → ℝ),
    -(1 / 2 : ℝ) ≤ α → -(1 / 2 : ℝ) ≤ δ →
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, AnalyticAt ℝ W θ) →
    ∃ p : ℝ → ℕ → Polynomial ℝ,
      jacobiAngularOrthonormal α δ W p ∧
      (∀ p' : ℝ → ℕ → Polynomial ℝ, jacobiAngularOrthonormal α δ W p' → p' = p) ∧
      ∀ q₀ : ℝ, 0 < q₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ (q : ℝ) (n : ℕ), |q| ≤ q₀ → 2 ≤ n →
            |jacobiAngularA α δ W p q n - jacobiAngularA α δ W p 0 n| ≤ C * |q| * Real.log (n : ℝ) / (n : ℝ) ^ 3 ∧
            |jacobiAngularB α δ W p q n - jacobiAngularB α δ W p 0 n| ≤ C * |q| * Real.log (n : ℝ) / (n : ℝ) ^ 3


end
public section
open MeasureTheory


theorem result1 : _root_.part1 :=
  by sorry
