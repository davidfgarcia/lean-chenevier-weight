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


theorem lemma_2_simultaneous_index_differences_at_the_jacobi_weight : _root_.part1 :=
  by sorry

theorem lemma_3_propagation_of_simultaneous_differences_and_diagonal : _root_.part2 :=
  by sorry
