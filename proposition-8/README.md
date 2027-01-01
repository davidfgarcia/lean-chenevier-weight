# First variation of endpoint ratios for orthogonal polynomials with even angular weights

Let U be a real-valued function analytic in a neighborhood of [0, π/2]. For every real q and nonnegative integer m, there exist monic orthogonal polynomials Qₘ(x;q) of degree m for the weight exp(qU(arccos|x|)) on (−1,1), with Qₘ(1;q) > 0. Define dₘ(q) = 1 − 2Qₘ₊₁(1;q)/Qₘ(1;q), a = −U′(0), b = U′(π/2), and W₊(v) = −sin(v)U′(v). The integral I = ∫₀^{π/2} (W₊′(v) − a)/sin(v) dv is convergent. For every integer m ≥ 2, dₘ is differentiable at q = 0 and dₘ′(0) = [a(log m + γ + 4 log 2) + I + b(1 + (−1)ᵐ)]/(2πm²) + O(m⁻³ log m), where γ is the Euler–Mascheroni constant. The implied constant may depend on U but is independent of m.

## Scope

Covers Proposition 8 (Endpoint ratio) in full, including the parity-dependent contribution arising when the even weight has a corner at the origin. The submission concerns the first variation at the Legendre point. Theorem 1, Theorem A, the nonlinear remainder estimates, and the sharpness results for recurrence coefficients are outside its scope.

## Results

**Proposition 8 (Endpoint ratio)** · `result1`

Let $U:\mathbb{R}\to\mathbb{R}$ be any function that is real analytic at every point $v$ of the closed interval $[0,\pi/2]$, meaning that around each such $v$, including the two endpoints, $U$ is given by a convergent power series on a two-sided open neighbourhood of $v$ in $\mathbb{R}$. Put $s=-U'(0)$ and $U^*(v)=-\sin(v)\,U'(v)$, and let $g(v)=\dfrac{(U^*)'(v)-s}{\sin v}$. Then two things hold. First, $g$ is Lebesgue integrable on the open interval $(0,\pi/2)$. Second, there is a family of real polynomials $Q_{q,m}$, indexed by all real $q$ and all natural numbers $m\ge 0$, with the following properties. For every real $q$ and every $m\ge 0$, the polynomial $Q_{q,m}$ is monic of degree exactly $m$, satisfies $Q_{q,m}(1)>0$, and for every natural number $k<m$ the function $x\mapsto Q_{q,m}(x)\,x^k\,e^{qU(\arccos|x|)}$ is Lebesgue integrable on $(-1,1)$ with $$\int_{-1}^{1}Q_{q,m}(x)\,x^k\,e^{qU(\arccos|x|)}\,dx=0.$$ Moreover, write $D_m(q)=1-2\,\dfrac{Q_{q,m+1}(1)}{Q_{q,m}(1)}$ and $$M_m=s\,(\log m+\gamma+4\log 2)+\int_0^{\pi/2}g(v)\,dv+U'(\pi/2)\,(1+(-1)^m),$$ where $\gamma$ is the Euler–Mascheroni constant and $\log$ is the natural logarithm. Then there is a real constant $C>0$ such that for every natural number $m\ge 2$ the function $q\mapsto D_m(q)$ is differentiable at $q=0$ and $$\left|D_m'(0)-\frac{M_m}{2\pi m^2}\right|\le C\,\frac{\log m}{m^3}.$$ The constant $C$ is chosen after $U$ and the family $Q$, so it may depend on them, but it does not depend on $m$. No uniformity in $U$ is asserted, and no value or bound for $C$ is given. The derivative in $q$ is asserted only at $q=0$.

## Relationship to the source

The formal statement explicitly establishes existence of the monic orthogonal polynomial family, positivity of its endpoint values, integrability of the profile integrand, and differentiability of the endpoint ratio expression at q = 0. These properties are implicit or established separately in the paper. The asymptotic formula and its error order agree with Proposition 8. In the proof, the singular Legendre integral is estimated by direct convolution with summable correction terms, replacing the paper's difference equation and subsequent determination of the constant. The required elliptic integral asymptotics are established directly. The first-variation identity also uses an explicit monic polynomial for the modified weight and the norm-ratio identity in place of the Christoffel–Darboux calculation. The regular integral is bounded with the scalar Chebyshev recurrence instead of finite matrix compressions. The values of the Legendre polynomials at zero come from the three-term recurrence, with Wallis bounds in place of Stirling's formula, and the integration by parts is done in the angular variable on the half interval. Before the proof session, Claude wrote a proof plan that builds on the earlier formalization for general even weights, and it was available to Codex during the session.

## Verification

Run `lake build` and `lake comparator` with the pinned toolchain and dependencies. Challenge.lean contains the intentional proof holes. Solution.lean supplies the proofs. See formalization.yaml for sources, model contributions and review scope.

## Licence

Copyright (c) 2027 David Figueiras-Garcia. Released under MIT. See LICENSE.
