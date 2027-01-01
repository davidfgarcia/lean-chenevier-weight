# Endpoint ratio asymptotics for even angular-analytic weights

Let W: ℝ → ℝ be real analytic in a neighborhood of [0, π] and satisfy W(π − θ) = W(θ) throughout that interval. For every real q, there exist monic orthogonal polynomials Qₙ of degree n for the weight exp(qW(arccos x)) on (−1, 1), with Qₙ(1) > 0. Define dₙ(q) = 1 − 2Qₙ₊₁(1)/Qₙ(1), a = −W′(0), F(v) = −sin(v)W′(v), and I = ∫₀^{π/2} (F′(v) − a)/sin(v) dv. The integral is convergent, and dₙ(q) = −1/(2n+1) + q(a(log n + γ + 4 log 2) + I)/(2πn²) + O((log n)²/n³), uniformly for |q| ≤ q₀ and n ≥ 2, for every q₀ > 0. Here γ is the Euler–Mascheroni constant, and the implicit error constant may depend on W and q₀.

## Scope

Covers the complete general even-weight asymptotic statement in the remark following Theorem A, including the existence of the orthogonal polynomials, positivity of their endpoint values, integrability of the profile integrand and uniformity of the asymptotic estimate. Theorem 1 is the case of Chenevier's weight. That specialization is not carried out here: Theorem 1 is proved in the earlier formalization listed below. No formalization of Theorem A, the general Jacobi-weight estimates, the sharpness propositions or the numerical observations is claimed here.

## Results

**Unnumbered remark following Theorem A (general even factors)** · `result1`

Let $W:\mathbb{R}\to\mathbb{R}$ be any function that is real analytic at every point of the closed interval $[0,\pi]$ (so it has a convergent power series expansion in a two-sided real neighbourhood of each such point, including $0$ and $\pi$) and that satisfies $W(\pi-\theta)=W(\theta)$ for every real $\theta\in[0,\pi]$. Define the real number $s=-W'(0)$, the function $W^*(v)=-\sin(v)\,W'(v)$ of a real variable $v$, and the function $g(v)=\dfrac{(W^*)'(v)-s}{\sin v}$. Then two things are asserted. First, $g$ is Lebesgue integrable on the open interval $(0,\pi/2)$. Write $I=\int_0^{\pi/2} g(v)\,dv$. Second, there exists a family of real polynomials $Q_{q,n}$, indexed by all real $q$ and all natural numbers $n\ge 0$, with the following two properties. (a) For every real $q$ and every natural number $n\ge 0$, the polynomial $Q_{q,n}$ is monic of degree $n$, it satisfies $Q_{q,n}(1)>0$, and for every natural number $k<n$ the function $Q_{q,n}(x)\,x^k\,e^{qW(\arccos x)}$ is Lebesgue integrable on $(-1,1)$ with $\int_{-1}^{1}Q_{q,n}(x)\,x^k\,e^{qW(\arccos x)}\,dx=0$. (b) For every real $q_0>0$ there exists a real constant $C>0$ such that, for every real $q$ with $|q|\le q_0$ and every natural number $n\ge 2$, the quantity $D_{q,n}=1-2\,\dfrac{Q_{q,n+1}(1)}{Q_{q,n}(1)}$ satisfies $$\left|D_{q,n}-\left(-\frac{1}{2n+1}+\frac{q}{2\pi n^2}\Bigl(s\,(\log n+\gamma+4\log 2)+I\Bigr)\right)\right|\le \frac{C(\log n)^2}{n^3}.$$ Here $\gamma$ is the Euler–Mascheroni constant and $\log$ is the natural logarithm. The family $Q$ is chosen after $W$ and before $q_0$, and it is the same family for all $q_0$. The constant $C$ may depend on $W$, on the family $Q$ and on $q_0$, but not on $q$ or $n$. Only the existence of the family is asserted; its uniqueness is not stated.

## Relationship to the source

The formal statement makes explicit the existence of a single family of monic orthogonal polynomials for all real deformation parameters, positivity of their endpoint values and Lebesgue integrability of the profile integrand. Its uniform error bound expresses the paper's big-O estimate by an explicit existential constant. These additions preserve the mathematical content of the remark. The proof generalizes the earlier formalization of Theorem 1 from Chenevier's weight to a general even factor. It performs integration by parts in the angular variable, evaluates the central-binomial convolution through summable corrections and Wallis inequalities, and replaces the complex contour decomposition with real resolvent integrals. It treats the two required Jacobi weights directly, uses finite Neumann expansions for Gram matrix inversion and applies successive mean-value estimates for deformation propagation and the nonlinear remainder. It obtains the first derivative bound from the second derivative bound and the first variation at zero deformation, avoiding the separate common-limit argument for diagonal multiplication matrix entries. Before the proof session, Claude wrote a proof plan for this generalization, and Codex followed it.

## Verification

Run `lake build` and `lake comparator` with the pinned toolchain and dependencies. Challenge.lean contains the intentional proof holes. Solution.lean supplies the proofs. See formalization.yaml for sources, model contributions and review scope.

## Licence

Copyright (c) 2026 David Figueiras-Garcia. Released under MIT. See LICENSE.
