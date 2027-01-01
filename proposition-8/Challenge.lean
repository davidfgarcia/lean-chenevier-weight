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


theorem result1 : _root_.part1 :=
  by sorry
