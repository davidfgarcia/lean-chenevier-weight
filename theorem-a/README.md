# Recurrence coefficient stability for angle-analytic Jacobi-type weights

Let α and δ be real numbers with α, δ ≥ −1/2, and let W: ℝ → ℝ be real analytic in a neighborhood of [0, π]. For every real q, the weight (1−x)^α (1+x)^δ exp(qW(arccos x)) on (−1, 1) admits a unique sequence of orthonormal polynomials with positive leading coefficients. Their off-diagonal and diagonal recurrence coefficients aₙ(q) and bₙ(q) differ from those of the undeformed Jacobi weight by O(|q| log(n)/n³), uniformly for |q| ≤ q₀ and n ≥ 2, for every q₀ > 0. The implied constant may depend on α, δ, W and q₀.

## Scope

The formalization covers the whole of Theorem A, including both recurrence coefficient estimates and all admissible Jacobi exponents and angular profiles. Theorem 1 concerning Chenevier's weight, the general endpoint ratio expansions, the separate estimates for multiplication matrices, the sharpness propositions and the numerical results are outside the scope of this submission.

## Results

**Theorem A** · `result1`

Let $\alpha$ and $\delta$ be real numbers with $\alpha \ge -\frac{1}{2}$ and $\delta \ge -\frac{1}{2}$, and let $W : \mathbb{R} \to \mathbb{R}$ be a function that is real analytic at every point $\theta$ of the closed interval $[0,\pi]$, meaning that around each such point $W$ is given by a convergent power series on a real neighbourhood. For real $q$ and $x \in (-1,1)$ put $w_q(x) = (1-x)^{\alpha} (1+x)^{\delta} \exp(q W(\arccos x))$. Then there exists a family of real polynomials $p_{q,n}$, indexed by all real $q$ and all natural numbers $n \ge 0$, with the following three properties. First, for every real $q$ and every $n$, the polynomial $p_{q,n}$ has degree $n$ and positive leading coefficient, and for all $i, j \ge 0$ the function $p_{q,i} p_{q,j} w_q$ is Lebesgue integrable on $(-1,1)$ with $\int_{-1}^{1} p_{q,i}(x) p_{q,j}(x) w_q(x) \, dx$ equal to $1$ if $i = j$ and $0$ if $i \ne j$. Second, the family is unique: any family indexed by all real $q$ and all $n \ge 0$ with the first property equals it. Third, define $a_n(q) = \int_{-1}^{1} x \, p_{q,n-1}(x) p_{q,n}(x) w_q(x) \, dx$ for $n \ge 1$ and $b_n(q) = \int_{-1}^{1} x \, p_{q,n}(x)^2 w_q(x) \, dx$ for $n \ge 0$. Then for every real $q_0 > 0$ there is a real constant $C > 0$ such that, for every real $q$ with $|q| \le q_0$ and every natural number $n \ge 2$, both $|a_n(q) - a_n(0)| \le \frac{C |q| \log n}{n^3}$ and $|b_n(q) - b_n(0)| \le \frac{C |q| \log n}{n^3}$ hold, where $\log$ is the natural logarithm. The constant $C$ may depend on $\alpha$, $\delta$, $W$ and $q_0$, but not on $q$ or $n$, and the same $C$ serves both inequalities.

## Relationship to the source

The formal statement additionally establishes existence and uniqueness of the normalized orthogonal polynomial family for every real deformation parameter. It expresses both recurrence coefficient estimates through explicit inequalities sharing a positive uniform constant. The estimates and substantive hypotheses agree with the paper. The formal proof derives the classical Jacobi recurrence formulas directly, replaces the cited pointwise Jacobi polynomial bounds with direct resolvent estimates, and uses real resolvent integrals and cosine expansions in place of complex contour integration. The diagonal recurrence coefficient deformation equation is obtained through consecutive subleading monic coefficients. Before the proof sessions, Claude wrote a proof plan for Theorem A, and Codex followed it.

## Verification

Run `lake build` and `lake comparator` with the pinned toolchain and dependencies. Challenge.lean contains the intentional proof holes. Solution.lean supplies the proofs. See formalization.yaml for sources, model contributions and review scope.

## Licence

Copyright (c) 2027 David Figueiras-Garcia. Released under MIT. See LICENSE.
