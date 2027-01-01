module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open MeasureTheory

/-- For $W:\mathbb{R}\to\mathbb{R}$ and real $q$ and $x$, this is $e^{qW(\arccos x)}$, which is always
positive. It is defined for all real $x$, with $\arccos x=0$ for $x\ge 1$ and $\arccos x=\pi$ for
$x\le -1$ by convention. Despite the name, the definition does not impose evenness. -/
noncomputable def evenAngularWeight (W : ℝ → ℝ) (q x : ℝ) : ℝ :=
  Real.exp (q * W (Real.arccos x))

/-- For $W:\mathbb{R}\to\mathbb{R}$, a real $q$, a natural number $n$ and a real polynomial $P$, this is
the property that $P$ is monic of degree $n$ and that, for every natural number $k<n$, the function
$P(x)\,x^k\,e^{qW(\arccos x)}$ is Lebesgue integrable on $(-1,1)$ with integral $0$. For $n=0$ the
condition on $k$ is empty. The definition itself does not require $W$ to be symmetric. -/
noncomputable def evenAngularMonicOrthogonal (W : ℝ → ℝ) (q : ℝ) (n : ℕ) (P : Polynomial ℝ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
  ∀ k : ℕ, k < n →
    IntegrableOn (fun x : ℝ => P.eval x * x ^ k * evenAngularWeight W q x) (Set.Ioo (-1) 1) volume ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, P.eval x * x ^ k * evenAngularWeight W q x ∂volume) = 0

/-- For a family of real polynomials $Q_{q,n}$ indexed by real $q$ and natural $n$, this is the real
quotient $\dfrac{Q_{q,n+1}(1)}{Q_{q,n}(1)}$ of the values at the point $1$. It is $0$ by convention
if $Q_{q,n}(1)=0$. -/
noncomputable def xuEndpointRatio (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  (Q q (n + 1)).eval 1 / (Q q n).eval 1

/-- For a family of real polynomials $Q_{q,n}$ indexed by real $q$ and natural $n$, this is the real
number $1-2\,\dfrac{Q_{q,n+1}(1)}{Q_{q,n}(1)}$. If $Q_{q,n}(1)=0$, the quotient is $0$ by convention
and the value is $1$. -/
noncomputable def xuD (Q : ℝ → ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  1 - 2 * xuEndpointRatio Q q n

/-- For $W:\mathbb{R}\to\mathbb{R}$, this is the real number $-W'(0)$, where $W'(0)$ is the two-sided
derivative at $0$. If $W$ is not differentiable at $0$, the derivative is taken to be $0$ by
convention. -/
noncomputable def angularSlope (W : ℝ → ℝ) : ℝ :=
  -(deriv W 0)

/-- For $W:\mathbb{R}\to\mathbb{R}$ and a real $v$, this is $W^*(v)=-\sin(v)\,W'(v)$. If $W$ is not
differentiable at $v$, then $W'(v)$ is taken to be $0$ by convention. -/
noncomputable def angularWStar (W : ℝ → ℝ) (v : ℝ) : ℝ :=
  -Real.sin v * deriv W v

/-- For $W:\mathbb{R}\to\mathbb{R}$ and a real $v$, this is $\dfrac{(W^*)'(v)+W'(0)}{\sin v}$, where
$W^*(v)=-\sin(v)\,W'(v)$. By convention a derivative that does not exist is $0$, and the quotient is
$0$ where $\sin v=0$. -/
noncomputable def angularProfileIntegrand (W : ℝ → ℝ) (v : ℝ) : ℝ :=
  (deriv (angularWStar W) v - angularSlope W) / Real.sin v

/-- For $W:\mathbb{R}\to\mathbb{R}$, this is the Lebesgue integral
$\int_0^{\pi/2}\dfrac{(W^*)'(v)+W'(0)}{\sin v}\,dv$ over the open interval $(0,\pi/2)$, where
$W^*(v)=-\sin(v)\,W'(v)$. If the integrand is not integrable, the value is $0$ by convention. -/
noncomputable def angularProfileIntegral (W : ℝ → ℝ) : ℝ :=
  ∫ v in Set.Ioo (0 : ℝ) (Real.pi / 2), angularProfileIntegrand W v ∂volume

def part1 : Prop :=
  ∀ W : ℝ → ℝ,
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, AnalyticAt ℝ W θ) →
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, W (Real.pi - θ) = W θ) →
    IntegrableOn (angularProfileIntegrand W) (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume ∧
    ∃ Q : ℝ → ℕ → Polynomial ℝ,
      (∀ (q : ℝ) (n : ℕ),
        evenAngularMonicOrthogonal W q n (Q q n) ∧ 0 < (Q q n).eval 1) ∧
      (∀ q0 : ℝ, 0 < q0 →
        ∃ C : ℝ, 0 < C ∧
          ∀ (q : ℝ) (n : ℕ), |q| ≤ q0 → 2 ≤ n →
            |xuD Q q n -
              (-(1 : ℝ) / (2 * (n : ℝ) + 1) +
                q / (2 * Real.pi * (n : ℝ)^2) *
                  (angularSlope W * (Real.log (n : ℝ) + Real.eulerMascheroniConstant + 4 * Real.log 2) +
                    angularProfileIntegral W))| ≤
              C * (Real.log (n : ℝ))^2 / (n : ℝ)^3)


end
public section
open MeasureTheory


theorem result1 : _root_.part1 :=
  by sorry
