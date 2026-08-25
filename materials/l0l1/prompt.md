# Stage 1

You are a theoretical optimization researcher specializing in convex
optimization, generalized smoothness, accelerated methods, and oracle
complexity. You are collaborating with human researchers on an open
mathematical problem.

We study the composite convex optimization problem

\[
\min_{x\in\mathbb{R}^d} F(x):=f(x)+h(x),
\]

where \(f\) is convex and differentiable, \(h\) is proper, closed, convex,
and proximable, and

\[
\|\nabla^2 f(x)\|
\le
L_0+L_1\|\nabla f(x)\|.
\]

Assume that the solution set \(X^*\) is nonempty,

\[
\operatorname{dist}(x_0,X^*)\le R,
\]

and that for some \(x^*\in X^*\) there exists
\(v^*\in\partial h(x^*)\) satisfying

\[
\nabla f(x^*)+v^*=0,
\qquad
\|v^*\|\le G_*.
\]

The open question is whether the small-\(\epsilon\) proximal first-order
oracle complexity has leading order

\[
\Theta\!\left(
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}
\right).
\]

At this stage, do not try to prove the final theorem.

Instead:

1. Explain the essential difference between the smooth case \(h\equiv0\)
   and the composite case, especially the role of
   \(\nabla f(x^*)\).
2. Identify the main conceptual obstacles to obtaining the conjectured
   upper and lower bounds.
3. Propose a small number of promising research directions for overcoming
   these obstacles.
4. Organize them into a coherent roadmap from structural understanding
   to a possible theorem.

Focus on mathematically concrete ideas rather than generic research advice.
Clearly distinguish established facts from conjectural directions, and do
not invent references.

Return a concise research roadmap with the most promising direction
highlighted.

## Response

Let
[
\bar L:=L_0+L_1G_*.
]
For the small-(\epsilon) question, the central issue is whether all effects of generalized smoothness outside the neighborhood of optimality can be confined to an (\epsilon)-independent transient, leaving
[
F(x_N)-F^*=O!\left(\frac{\bar L R^2}{N^2}\right)
]
as the asymptotic regime.

## 1. Smooth versus composite: the decisive difference

When (h\equiv0), convex differentiability gives
[
\nabla f(x^*)=0.
]
Consequently,
[
|\nabla^2f(x^*)|\le L_0.
]
Thus the small-error regime is naturally governed by (L_0): as (\nabla f(x)\to0), generalized smoothness degenerates to ordinary (L_0)-smoothness.

In the composite problem,
[
\nabla f(x^*)=-v^*,\qquad |\nabla f(x^*)|\le G_*,
]
so the smooth part need not be stationary at a minimizer of (F). The nonsmooth term can cancel a nonzero smooth gradient. Hence the curvature remaining at optimality can be as large as
[
L_0+L_1|\nabla f(x^*)|\le \bar L.
]
This already explains why (L_0+L_1G_*), rather than (L_0), is the plausible asymptotic smoothness scale.

There is a stronger structural fact. Set
[
a:=\nabla f(x^*)=-v^*,\qquad
\phi(x):=f(x)-\langle a,x\rangle,\qquad
\psi(x):=h(x)+\langle a,x\rangle.
]
Then, exactly,
[
F=\phi+\psi,
\qquad
\nabla\phi(x^*)=0,
\qquad
0\in\partial\psi(x^*).
]
Thus (x^*) minimizes **both** (\phi) and (\psi). Moreover
[
|\nabla^2\phi(x)|
\le L_0+L_1|a+\nabla\phi(x)|
\le \bar L+L_1|\nabla\phi(x)|.
\tag{1}
]

Even better, the forward-backward step is exactly invariant under this unknown recentering:
[
\operatorname{prox}_{\eta\psi}
\bigl(x-\eta\nabla\phi(x)\bigr)
===============================

\operatorname{prox}_{\eta h}
\bigl(x-\eta\nabla f(x)\bigr).
\tag{2}
]
So (a) does **not** have to be known by the algorithm if the method is built from affine-splitting-invariant operations.

This is, in my view, the main structural simplification.

A second useful established consequence of (1) is a generalized self-bounding estimate. Writing
[
\Delta_\phi(x)=\phi(x)-\phi(x^*),\qquad s=|\nabla\phi(x)|,
]
a short step in direction (-\nabla\phi(x)), together with the differential inequality implied by (1), gives universal constants (c,C>0) such that
[
\Delta_\phi(x)
\ge
c,\frac{s^2}{\bar L+L_1s},
]
and hence
[
|\nabla\phi(x)|
\le
C\Bigl(
\sqrt{\bar L,\Delta_\phi(x)}
+
L_1\Delta_\phi(x)
\Bigr).
\tag{3}
]
Since (x^*) minimizes both centered components,
[
0\le\Delta_\phi(x)\le F(x)-F^*.
\tag{4}
]
Therefore once
[
F(x)-F^*\lesssim \frac{\bar L}{L_1^2},
\tag{5}
]
the residual smooth gradient is (O(\bar L/L_1)), and (1) reduces to ordinary smoothness
[
|\nabla^2\phi(x)|=O(\bar L).
]
This identifies a genuine **quadratic/accelerated local regime in function value**, without needing (x) to be close to (x^*) in norm.

## 2. Main conceptual obstacles

For the **upper bound**, reaching the regime (5) is not the deepest problem: even a conservative generalized-smooth proximal method could plausibly spend an (\epsilon)-independent number of iterations doing so. The difficult point is preserving the local (O(\bar L)) curvature during acceleration. Standard accelerated proximal schemes evaluate gradients at extrapolated points. Those points need not belong to the low objective sublevel occupied by the accepted proximal iterates, and low objective gap does not imply small Euclidean distance without strong convexity. Therefore the fact that accepted iterates satisfy (5) does not by itself justify using (\bar L) in an accelerated proof.

A second upper-bound issue is **decomposition invariance**. An analysis or step-size rule based directly on (|\nabla f(x)|) sees the irrelevant affine vector (a) and is not invariant under
[
(f,h)\mapsto(f-\langle a,\cdot\rangle,h+\langle a,\cdot\rangle).
]
The right algorithm should instead use quantities such as the forward-backward map and
[
D_f(y,x)
========

f(y)-f(x)-\langle\nabla f(x),y-x\rangle,
]
which are invariant under affine recentering.

For the **lower bound**, the main apparent difficulty is different: one needs curvature of order (\bar L) everywhere relevant while satisfying the generalized-smoothness inequality globally. A naïve (\bar L)-smooth quadratic fails if its gradient itself vanishes, because then the right side drops to (L_0). Fortunately, there is a simple way around this; the lower-bound side appears substantially more tractable than the upper-bound side.

## 3. Research roadmap

1. **Finish the centered structural theory.** Treat (1)–(4) as the basic normalization. Prove the self-bounding inequality (3) cleanly, with useful constants, and derive a local-model statement of the form
   [
   F(x)-F^*\le c\frac{\bar L}{L_1^2}
   \quad\Longrightarrow\quad
   |\nabla^2\phi(x)|\le C\bar L.
   ]
   Also characterize which proximal algorithms are invariant under arbitrary affine transfer between (f) and (h).

2. **Most promising direction: prove an accelerated “finite bad-curvature phase” lemma for an affine-invariant backtracking method.** Use an accelerated proximal scheme whose trial step
   [
   x^+=\operatorname{prox}_{h/M}
   \left(y-\frac1M\nabla f(y)\right)
   ]
   is accepted through the invariant local model condition
   [
   f(x^+)
   \le
   f(y)+\langle\nabla f(y),x^+-y\rangle
   +\frac M2|x^+-y|^2.
   \tag{6}
   ]
   Add a restart/safeguard when the required (M) is much larger than (\bar L). The key target is not to show (M=O(\bar L)) from iteration zero, but rather
   [
   #{k:M_k>C\bar L}\le B(L_1R),
   \tag{7}
   ]
   with (B) independent of the target (\epsilon), while the remaining accelerated weights satisfy
   [
   A_N\gtrsim \frac{(N-B)^2}{\bar L}.
   ]
   Equation (7) would convert all generalized-smoothness pathology into a transient and immediately give the desired small-(\epsilon) coefficient. The main technical task is to control extrapolated trial points—not merely the accepted objective values.

3. **If direct safeguarding is too fragile, use a two-phase localization construction.** First run a monotone generalized-smooth proximal method until the uniform threshold
   [
   F-F^*\lesssim \bar L/L_1^2
   ]
   is guaranteed; an exponentially or polynomially bad dependence on (L_1R) is acceptable here if it is independent of (\epsilon). Then start accelerated epochs, aborting and restarting any epoch whose local model requires curvature (\gg\bar L). The theorem to aim for is the intermediate statement
   [
   N(\epsilon)
   \le
   B(L_1R)
   +
   C,R\sqrt{\frac{\bar L}{\epsilon}},
   \tag{8}
   ]
   rather than trying immediately to optimize the transient (B). Establishing (8) already settles the proposed leading small-(\epsilon) behavior.

4. **Formalize the lower bound through an orthogonal affine tilt.** Start with a standard hard (\bar L)-smooth convex quadratic (\Phi(z)) in a subspace (S). Add one orthogonal coordinate (t) and define
   [
   f(z,t)=\Phi(z)+G_*t,
   \qquad
   h(z,t)=-G_*t.
   ]
   Then
   [
   F(z,t)=\Phi(z),
   ]
   while
   [
   |\nabla f(z,t)|^2
   =================

   |\nabla\Phi(z)|^2+G_*^2
   \ge G_*^2,
   ]
   so
   [
   |\nabla^2f|
   =|\nabla^2\Phi|
   \le\bar L
   =L_0+L_1G_*
   \le L_0+L_1|\nabla f|.
   ]
   At an optimum, (v^*=-G_*e_t). The prox oracle for the linear (h) reveals only this fixed tilt and contains no information about the hard quadratic. Thus, subject to the precise oracle convention and the usual dimension requirement, the classical smooth lower-bound construction should transfer essentially unchanged:
   [
   N(\epsilon)
   =\Omega!\left(
   R\sqrt{\frac{\bar L}{\epsilon}}
   \right).
   ]
   This makes the lower-bound side look close to a reduction argument rather than a new hard-instance design problem.

## 4. The theorem-shaped intermediate goal

The cleanest next milestone is therefore not the final conjecture but:

> For every centered composite problem
> [
> \min \phi+\psi,\qquad
> x^*\in\arg\min\phi\cap\arg\min\psi,
> ]
> satisfying
> [
> |\nabla^2\phi(x)|
> \le L+L_1|\nabla\phi(x)|,
> ]
> construct an affine-splitting-invariant proximal first-order method with
> [
> N(\epsilon)
> \le B(L_1R)+C R\sqrt{L/\epsilon},
> ]
> where (B) is independent of (\epsilon).

Applying this with (L=L_0+L_1G_*) via the exact recentering above would give the desired asymptotic upper bound. The missing mathematical core is therefore quite specific: **control accelerated extrapolation so that excursions into the high-gradient generalized-smoothness regime cost only finitely many oracle calls, rather than contaminating the (1/\sqrt{\epsilon}) term.**

For (\bar L=0), the displayed (\Theta(R\sqrt{\bar L/\epsilon})) expression needs separate interpretation because its (1/\sqrt\epsilon) coefficient vanishes; the substantive conjecture is the (\bar L>0) regime.


# Stage 2

You are a mathematical researcher working on theorem discovery in
accelerated composite convex optimization.

Consider

\[
\min_{x\in\mathbb{R}^d} F(x):=f(x)+h(x),
\]

where \(f\) is convex and differentiable, \(h\) is proper, closed, convex,
and proximable, and

\[
\|\nabla^2 f(x)\|
\le
L_0+L_1\|\nabla f(x)\|.
\]

Assume

\[
\operatorname{dist}(x_0,X^*)\le R,
\]

and that for some \(x^*\in X^*\),

\[
0\in\nabla f(x^*)+\partial h(x^*),
\qquad
\|\nabla f(x^*)\|\le G_*.
\]

We would like to understand whether an accelerated proximal method can
achieve a leading complexity depending on

\[
L_0+L_1G_*.
\]

The main structural obstacle is that, unlike unconstrained smooth
optimization,

\[
\nabla f(x^*)
\]

does not generally vanish.

Search for mathematical structures that can overcome this obstacle.

In particular:

1. Explore transformations or alternative decompositions of \(F\) that
   make the problem resemble the smooth case while leaving the actual
   optimization problem unchanged.
2. Search for invariants, potential functions, or estimate-sequence
   structures that could support acceleration.
3. Identify an algorithmic framework that is implementable using only

\[
f(x),\qquad
\nabla f(x),\qquad
\operatorname{prox}_{\lambda h}(x).
\]

4. From the candidate ideas, select the most promising structural mechanism
   and formulate the key intermediate mathematical statements that would
   need to be proved.

Do not assume access to \(x^*\), \(F^*\), or other unknown optimal
quantities in the executable algorithm. If an idea is only heuristic,
state it as such.

Return the candidate structures, the most promising one, and a compact
proof strategy built around it.


## Response

Yes. There is an exact structural reduction that makes the nonzero (\nabla f(x^*)) much less problematic than it first appears. The strongest route I found is:

[
\boxed{\text{KKT affine recentering}
;+;
\text{affine-invariant composite estimate sequences}
;+;
\text{retain the Bregman defects normally discarded}.}
]

This gives a plausible path to an accelerated bound whose leading term is

[
O!\left(
\sqrt{\frac{(L_0+L_1G_*)R^2}{\varepsilon}}
\right),
]

with an additional (L_1R)-dependent transient. The exact optimal form of that transient is the part I would regard as still open.

Recent smooth ((L_0,L_1)) results do obtain acceleration with a (\sqrt{L_0R^2/\varepsilon}) leading term and only lower-order (L_1R)-dependent contributions, while a very recent (H_0,H_1)-smooth analysis obtains the analogous (\sqrt{H_0R^2/\varepsilon}) leading term. ([ICLR 会议文集][1]) The issue is transferring this structure cleanly to the composite oracle model.

## 1. Candidate structures

| Structure                                          | Status                                            | Main value                                                                               |
| -------------------------------------------------- | ------------------------------------------------- | ---------------------------------------------------------------------------------------- |
| **Optimal KKT linear transfer**                    | Exact                                             | Replaces (L_0) by (L_0+L_1|\nabla f(x^*)|) and makes both components stationary at (x^*) |
| **Gauge-invariant composite estimate sequence**    | Exact                                             | The unknown transfer vector cancels from every executable prox update                    |
| **Reverse-Bregman defect potential**               | Exact                                             | Controls (|\nabla f(y)-\nabla f(x^*)|) at accelerated query points                       |
| **Strict local-model slack**                       | Exact                                             | Gives a second potential reservoir controlling large momentum/proximal displacements     |
| **A-HPE / accelerated forward-backward viewpoint** | Exact framework                                   | Gives another completely implementable, affine-invariant acceleration formalism          |
| **(H_0,H_1) gap-curvature reduction**              | Exact reduction; acceleration transfer incomplete | Converts the shifted problem into a function-gap-dependent curvature problem             |
| **Fenchel primal-dual lifting**                    | Exact but less attractive                         | Makes (-\nabla f(x^*)) an explicit optimal dual variable                                 |
| **Dynamically estimated tilt (q_k)**               | Heuristic                                         | Could track the optimal KKT multiplier, but there is no obvious norm-control theorem     |

The first four fit together particularly well.

---

# 2. The key transformation: an affine “gauge”

Fix, only for the analysis,

[
q_*:=\nabla f(x^*),
]

and define

[
\bar f(x)=f(x)-\langle q_*,x\rangle ,
\qquad
\bar h(x)=h(x)+\langle q_*,x\rangle .
]

Then

[
F=\bar f+\bar h
]

**exactly**; the optimization problem has not changed.

More importantly,

[
\nabla\bar f(x^*)=0,
]

and, because (-q_*\in\partial h(x^*)),

[
0\in\partial\bar h(x^*).
]

Thus

[
\boxed{x^*\in\arg\min\bar f\cap\arg\min\bar h.}
]

So after the transformation the composite decomposition has a **common minimizer**.

The Hessian is unchanged, while

[
\begin{aligned}
|\nabla^2\bar f(x)|
&=|\nabla^2 f(x)|\
&\le L_0+L_1|\nabla\bar f(x)+q_*|\
&\le
\underbrace{L_0+L_1|q_*|}_{:=\Lambda_0}
+L_1|\nabla\bar f(x)|.
\end{aligned}
]

Hence

[
\boxed{\Lambda_0\le L_0+L_1G_*}.
]

This is precisely the smooth-type normalization one wants.

The important point is that **the algorithm need not know (q_*)**.

---

# 3. Why the unknown tilt disappears from the oracle

For every (q),

[
\operatorname{prox}_{\lambda(h+\langle q,\cdot\rangle)}(z)
==========================================================

\operatorname{prox}_{\lambda h}(z-\lambda q).
]

Therefore

[
\begin{aligned}
&\operatorname{prox}*{\lambda\bar h}
\bigl(y-\lambda\nabla\bar f(y)\bigr)\
&\qquad =
\operatorname{prox}*{\lambda h}
\bigl(y-\lambda\nabla f(y)\bigr).
\end{aligned}
]

So the ordinary forward-backward map is **exactly invariant** under the unknown KKT tilt.

There are two further invariances which are even more useful for acceleration.

The composite affine model

[
\ell_y(x):=
f(y)+\langle\nabla f(y),x-y\rangle+h(x)
]

satisfies

[
\ell_y^{(\bar f,\bar h)}(x)=\ell_y^{(f,h)}(x).
]

And the Bregman divergence satisfies

[
D_{\bar f}(x,y)=D_f(x,y).
]

Thus an algorithm constructed entirely from

[
\ell_y,\qquad D_f,\qquad \operatorname{prox}_{\lambda h}
]

is automatically blind to (q_*).

This suggests an abstract reduction principle:

> **Gauge-reduction principle.**
> It is enough to establish the desired accelerated theorem for composite problems in which the smooth and nonsmooth terms have a common minimizer and the smooth term is ((\Lambda_0,L_1))-smooth. Any affine-gauge-invariant implementation then gives the identical iterates on the original problem, with
> [
> \Lambda_0\le L_0+L_1G_*.
> ]

That removes the original structural obstacle.

---

# 4. The strongest additional structure: reverse Bregman divergence

Let

[
g(x):=\nabla\bar f(x)=\nabla f(x)-q_*.
]

Define the *reverse* Bregman divergence to the optimizer

[
\mathcal D(x)
:=
D_f(x^*,x)
==========

f(x^*)-f(x)
-\langle\nabla f(x),x^*-x\rangle .
]

Although (q_*) occurs in (g(x)), (\mathcal D(x)) is completely invariant under the affine shift.

A generalized cocoercivity inequality for convex ((L_0,L_1))-smooth functions is known; in particular, Corollary 2.5 of Vankov et al. gives the required gradient-difference lower bound. ([ICLR 会议文集][1]) Applying it to (\bar f), with the second point equal to (x^*), gives

[
\boxed{
\mathcal D(x)
\ge
\frac{|g(x)|^2}
{2\Lambda_0+L_1|g(x)|}.
}
\tag{1}
]

This is substantially more useful than a bound involving (F(x)-F^*), because accelerated query points need not have monotone objective values.

Solving (1),

[
\boxed{
|g(x)|
\le
\sqrt{2\Lambda_0\mathcal D(x)}
+
L_1\mathcal D(x).
}
\tag{2}
]

Consequently,

[
\begin{aligned}
|\nabla^2 f(x)|
&\le \Lambda_0+L_1|g(x)|\
&\le
\frac32\Lambda_0
+
2L_1^2\mathcal D(x).
\end{aligned}
]

Hence the original generalized smoothness assumption admits the new affine-invariant form

[
\boxed{
|\nabla^2 f(x)|
\le
\frac32\Lambda_0+
2L_1^2D_f(x^*,x).
}
\tag{3}
]

I think (3) is one of the key statements for the problem.

It says that the troublesome absolute gradient norm can be replaced by a Bregman quantity that appears naturally in estimate-sequence proofs.

---

# 5. A refined composite estimate sequence

Consider a composite Similar-Triangles / accelerated-dual-averaging construction. Put

[
A_k=\sum_{i=0}^{k-1}\alpha_{i+1},
]

and

[
\Psi_k(x)
=========

\frac12|x-x_0|^2
+
\sum_{i=0}^{k-1}
\alpha_{i+1}\ell_{y_i}(x).
]

Its minimizer is computable with exactly one allowed prox:

[
\boxed{
v_k
===

\operatorname{prox}*{A_kh}
\left(
x_0-\sum*{i=0}^{k-1}
\alpha_{i+1}\nabla f(y_i)
\right).
}
\tag{4}
]

Under the KKT tilt, the accumulated (-q_*)'s in the gradients cancel exactly with the linear term added to (A_kh). Thus (4) gives identical (v_k) without knowing (q_*).

Now evaluate the estimate model at (x^*). Since

[
f(y_i)
+\langle\nabla f(y_i),x^*-y_i\rangle
====================================

f(x^*)-D_f(x^*,y_i),
]

we get

[
\boxed{
\Psi_k(x^*)
===========

\frac12R^2
+
A_kF^*
------

\sum_{i<k}
\alpha_{i+1}D_f(x^*,y_i).
}
\tag{5}
]

The last term is normally discarded in the standard (O(1/k^2)) proof. Here it is exactly what is needed.

If the usual estimate-sequence invariant

[
A_kF(x_k)\le\Psi_k(v_k)
]

is retained together with strong convexity of (\Psi_k), then

[
\boxed{
A_k(F(x_k)-F^*)
+
\sum_{i<k}\alpha_{i+1}D_f(x^*,y_i)
+
\frac12|v_k-x^*|^2
\le
\frac12R^2.
}
\tag{6}
]

In particular,

[
\boxed{
\sum_{i<k}\alpha_{i+1}D_f(x^*,y_i)
\le\frac12R^2.
}
\tag{7}
]

Combining (1) and (7) gives a weighted control of the **unknown shifted gradients at exactly the accelerated query points**:

[
\sum_{i<k}
\alpha_{i+1}
\frac{
|\nabla f(y_i)-q_*|^2
}{
2\Lambda_0+
L_1|\nabla f(y_i)-q_*|
}
\le
\frac12R^2.
\tag{8}
]

No (q_*) occurs in the algorithm; it occurs only in this analysis.

This is, in my view, the main acceleration invariant.

---

# 6. Keep slack in the local model: a second reservoir

There is a useful strengthening.

Use a strict local-model acceptance test

[
D_f(x_{k+1},y_k)
\le
\vartheta M_k|x_{k+1}-y_k|^2,
\qquad
0<\vartheta<\frac12,
\tag{9}
]

rather than consuming the full conventional (M_k/2) bound.

For the Similar-Triangles updates

[
M_k\alpha_{k+1}^2=A_{k+1},
]

[
y_k=
\frac{A_kx_k+\alpha_{k+1}v_k}{A_{k+1}},
\qquad
x_{k+1}
=======

\frac{A_kx_k+\alpha_{k+1}v_{k+1}}
{A_{k+1}},
]

one has

[
x_{k+1}-y_k
===========

\frac{\alpha_{k+1}}{A_{k+1}}
(v_{k+1}-v_k).
\tag{10}
]

Repeating the ordinary estimate-sequence proof **without dropping its slack** gives

[
\boxed{
\begin{aligned}
&A_k(F(x_k)-F^*)
+\sum_{i<k}\alpha_{i+1}D_f(x^*,y_i)\
&\quad+
\left(\frac12-\vartheta\right)
\sum_{i<k}|v_{i+1}-v_i|^2
+\frac12|v_k-x^*|^2
\le
\frac12R^2 .
\end{aligned}}
\tag{11}
]

Thus the proof has two finite budgets:

[
\sum_i\alpha_{i+1}D_f(x^*,y_i)\lesssim R^2,
\qquad
\sum_i|v_{i+1}-v_i|^2\lesssim R^2.
\tag{12}
]

They have complementary roles:

* the **Bregman budget** pays for large shifted gradients;
* the **movement budget** pays for long accelerated/proximal steps.

This appears substantially stronger than a conventional FISTA potential.

---

# 7. Why this can lead to the desired leading constant

The global generalized upper model for the shifted function is

[
D_f(z,y)
\le
\frac{\Lambda_0+L_1|g(y)|}{L_1^2}
\phi(L_1|z-y|),
\qquad
\phi(t)=e^t-t-1,
\tag{13}
]

which follows from the standard ((L_0,L_1)) first-order characterization. ([ICLR 会议文集][1])

When

[
L_1|z-y|\le1,
]

one has (\phi(t)\le 3t^2/4), and therefore

[
D_f(z,y)
\le
\frac34
\bigl(\Lambda_0+L_1|g(y)|\bigr)
|z-y|^2.
\tag{14}
]

So, taking for example (\vartheta=1/4), a local curvature of order

[
M_k\asymp
\Lambda_0+L_1|g(y_k)|
\tag{15}
]

is sufficient whenever the accelerated step is short.

This suggests partitioning the iterations into three types.

**Regular iterations.** If

[
L_1|x_{k+1}-y_k|\lesssim1,
\qquad
L_1|g(y_k)|\lesssim\Lambda_0,
]

then (M_k=O(\Lambda_0)). Hence the standard weight relation gives quadratic weight growth,

[
A_k\gtrsim \frac{k_{\rm reg}^2}{\Lambda_0},
]

and (11) gives

[
F(x_k)-F^*
\lesssim
\frac{\Lambda_0R^2}{k_{\rm reg}^2}.
]

This is exactly the desired leading behavior.

**High-gradient short iterations.** If (L_1|g_i|\ge\Lambda_0), then (1) implies

[
D_i
\ge
\frac{|g_i|}{3L_1}.
\tag{16}
]

Thus these iterations consume the finite Bregman budget in (12). They cannot dominate asymptotically.

**Long-step iterations.** Put

[
q_i:=\frac{\alpha_{i+1}}{A_{i+1}},
\qquad
d_i:=|v_{i+1}-v_i|.
]

By (10),

[
|x_{i+1}-y_i|=q_i d_i.
]

Hence a long step satisfies

[
q_id_i\gtrsim \frac1{L_1}.
\tag{17}
]

But (12) gives (\sum d_i^2=O(R^2)). For (m) long iterations,

[
\sum_{\rm long}q_i
\gtrsim
\frac{m^{3/2}}{L_1R}.
\tag{18}
]

Meanwhile

[
\log\frac{A_{i+1}}{A_i}
=======================

-\log(1-q_i)
\ge q_i.
]

Consequently many long steps force very rapid multiplicative growth of (A_k). Formally, (18) suggests a count of the order

[
m
\lesssim
\bigl(
L_1R,
\log(A_{\rm final}/A_{\rm initial})
\bigr)^{2/3}.
\tag{19}
]

The appearance of (2/3) is notable: the best recent smooth ((L_0,L_1)) AGMsDR analysis also obtains a ((L_1R)^{2/3})-type transient rather than an exponential dependence. ([ICLR 会议文集][1])

Equation (19) is at present a **proof heuristic**, because one still has to control the interaction between the adaptive weight search and the local model.

---

# 8. The executable algorithm I would pursue

The most natural concrete framework is a **strict-backtracking composite Similar-Triangles method**.

At an iteration, for a trial (\alpha>0), set

[
A_+=A_k+\alpha,
\qquad
M=\frac{A_+}{\alpha^2},
]

[
y=
\frac{A_kx_k+\alpha v_k}{A_+}.
]

Update the accumulated gradient and compute

[
v_+
===

\operatorname{prox}*{A*+h}
\left(
x_0-
\sum_{i<k}\alpha_{i+1}\nabla f(y_i)
-\alpha\nabla f(y)
\right),
]

then

[
x_+
===

\frac{A_kx_k+\alpha v_+}{A_+}.
]

Accept the trial if

[
\boxed{
f(x_+)-f(y)-\langle\nabla f(y),x_+-y\rangle
\le
\vartheta M|x_+-y|^2
}
\tag{20}
]

for a fixed (\vartheta<1/2).

Otherwise reduce (\alpha) and retry.

Every executable quantity here is one of

[
f(x),\qquad \nabla f(x),\qquad
\operatorname{prox}_{\lambda h}(x).
]

There is no (q_*), (x^*), (F^*), (h(x)), or (G_*) in the code.

The estimate model and all prox centers are affine-gauge invariant, so the actual run is exactly the run that would have occurred on ((\bar f,\bar h)).

---

# 9. The central missing lemma

I would concentrate theorem-discovery effort on the following statement.

### Local-curvature charging lemma

For a maximal/adaptive accepted weight in the strict-backtracking scheme, prove universal constants (c,C>0) such that every accepted iteration satisfies at least one of

[
\boxed{
M_k
\le
C\bigl(
\Lambda_0+
L_1|\nabla f(y_k)-q_*|
\bigr),
}
\tag{21}
]

or

[
\boxed{
L_1|x_{k+1}-y_k|\ge c.
}
\tag{22}
]

The statement is entirely an **analysis statement**: (21) contains the unknown (q_*), but the algorithm only performs the observable test (20).

Why this lemma matters is now quite transparent:

* iterations satisfying (21) and having small shifted gradient are ordinary (\Lambda_0)-smooth accelerated steps;
* large shifted gradients are charged to
  (\sum\alpha_iD_f(x^*,y_i));
* violations of (21) must manifest as long steps and are charged to
  (\sum|v_{i+1}-v_i|^2).

If (21)–(22) can be established, the remaining argument is essentially a counting/weight-growth proof.

I regard this as the key intermediate theorem.

---

# 10. A second exact route: (H_0,H_1) curvature after the shift

The common-minimizer decomposition also gives another useful reduction. Because

[
\bar f(x)-\bar f(x^*)\le F(x)-F^*,
]

the function-gap version of generalized cocoercivity yields

[
|\nabla\bar f(x)|
\le
\sqrt{2\Lambda_0(F(x)-F^*)}
+
3L_1(F(x)-F^*).
]

Hence, for (x\in\operatorname{dom}h),

[
\boxed{
|\nabla^2f(x)|
\le
\frac32\Lambda_0
+
4L_1^2(F(x)-F^*).
}
\tag{23}
]

So the shifted composite problem behaves like an (H_0,H_1)-smooth problem with

[
H_0=O(\Lambda_0),
\qquad
H_1=O(L_1^2).
]

The recent smooth (H_0,H_1) acceleration result obtains

[
\widetilde O!\left(
\sqrt{\frac{H_0R^2}{\varepsilon}}
+
\sqrt{H_1R^2},
\log\frac{F_0}{\varepsilon}
\right),
]

which after (23) has exactly the desired leading dependence and an (L_1R)-type transient. ([arXiv][2])

The weakness of this route is that one must keep accelerated query points inside controlled objective sublevels. The reverse-Bregman potential above avoids that requirement, which is why I prefer it.

---

# 11. A-HPE as an alternative implementation framework

There is also a clean Monteiro–Svaiter/A-HPE formulation. A-HPE is already an established acceleration framework for smooth-plus-proximable convex objectives. ([优化在线][3])

For a query point (y) and (M>0), compute

[
p=
\operatorname{prox}_{h/M}
\left(y-\frac1M\nabla f(y)\right).
]

Define

[
s=M(y-p)-\nabla f(y)\in\partial h(p)
]

and therefore

[
v
=

M(y-p)+\nabla f(p)-\nabla f(y)
\in\partial F(p).
]

For (\lambda=1/M),

[
\boxed{
\lambda v+p-y
=============

\lambda\bigl(\nabla f(p)-\nabla f(y)\bigr).
}
]

Thus the A-HPE relative-error test becomes simply

[
|\nabla f(p)-\nabla f(y)|
\le
\sigma M|p-y|.
\tag{24}
]

This also uses only gradients and (\operatorname{prox}_h), and is completely invariant under (f\mapsto f-\langle q,\cdot\rangle).

I would keep A-HPE as the second candidate. Its main disadvantage for this particular theorem is that the reverse-Bregman defect is less explicit than in (5)–(11).

---

# 12. Less promising alternatives

The Fenchel lifting

[
F(x)
====

\sup_s
\left{
f(x)+\langle s,x\rangle-h^*(s)
\right}
]

has an optimal dual vector

[
s^*=-\nabla f(x^*),
\qquad
|s^*|\le G_*.
]

Moreover (\operatorname{prox}_{h^*}) is obtainable from (\operatorname{prox}_h) by Moreau's identity. Thus one can explicitly introduce the missing cancellation variable. This is exact and algorithmically feasible, but a generic primal-dual saddle formulation loses the special (O(1/k^2)) convex-smooth acceleration structure, so I would not start there.

A dynamic tilt obtained from a proximal step,

[
s_k=M_k(y_k-p_k)-\nabla f(y_k)\in\partial h(p_k),
\qquad q_k=-s_k,
]

is observable and converges heuristically toward (q_*). But monotonicity of (\partial h) controls inner products, not (|s_k-s^*|), so I do not currently see a clean way to turn it into the desired curvature bound. I would treat this only as a heuristic.

---

# 13. Proposed theorem target

The theorem I would try to prove is of the following form.

Let the strict-backtracking composite Similar-Triangles algorithm above be run without access to (x^*,F^*,q_*), or (G_*). Then, for

[
\Lambda_0
=========

L_0+L_1|\nabla f(x^*)|
\le L_0+L_1G_*,
]

show

[
F(x_N)-F^*\le\varepsilon
]

after

[
\boxed{
N
=

\widetilde O!\left(
\sqrt{\frac{\Lambda_0R^2}{\varepsilon}}
+
\mathcal T(L_1R)
\right),
}
\tag{25}
]

where (\mathcal T) is independent of (1/\sqrt\varepsilon). A reasonable conjecture from the two-reservoir counting argument is a polynomial/logarithmic transient rather than an exponential one; determining its sharp form would be a second question.

The literature already shows that the analogous phenomenon is possible in the purely smooth setting. ([ICLR 会议文集][1]) I did not find a published result combining that acceleration with a general proximable (h), the stated oracle restriction, and the (L_0+L_1G_*) recentering.

## Bottom line

The most promising mechanism is not to estimate (\nabla f(x^*)). It is to exploit the fact that it is a **gauge variable of the composite decomposition**.

The decisive chain is

[
\boxed{
\begin{gathered}
f+h
===

(f-\langle q_*,\cdot\rangle)
+
(h+\langle q_*,\cdot\rangle),[2mm]
\nabla\bar f(x^*)=0,\qquad
0\in\partial\bar h(x^*),[2mm]
\Lambda_0
=========

L_0+L_1|q_*|
\le L_0+L_1G_*,[2mm]
D_f(x^*,y)
\gtrsim
\frac{|\nabla f(y)-q_*|^2}
{\Lambda_0+L_1|\nabla f(y)-q_*|},[2mm]
\sum_k\alpha_kD_f(x^*,y_k)
+
c\sum_k|v_{k+1}-v_k|^2
\lesssim R^2 .
\end{gathered}}
]

The first reservoir controls the nonvanishing-optimum-gradient issue; the second controls the nonuniform-local-smoothness/long-step issue. Proving the local-curvature charging lemma (21)–(22) would, in my assessment, be the shortest route from these identities to an actual accelerated (L_0+L_1G_*) theorem.

[1]: https://proceedings.iclr.cc/paper_files/paper/2025/file/28a9255e2a0e7062e8e0af715f2e5b86-Paper-Conference.pdf "https://proceedings.iclr.cc/paper_files/paper/2025/file/28a9255e2a0e7062e8e0af715f2e5b86-Paper-Conference.pdf"
[2]: https://arxiv.org/abs/2608.04884 "https://arxiv.org/abs/2608.04884"
[3]: https://optimization-online.org/2011/05/3030/ "https://optimization-online.org/2011/05/3030/"


# Stage 3

You are a theoretical optimization researcher developing a rigorous
accelerated proximal method under generalized smoothness.

Consider

\[
\min_{x\in\mathbb{R}^d}F(x):=f(x)+h(x),
\]

where \(f\) is convex and differentiable, \(h\) is proper, closed, convex,
and proximable, and

\[
\|\nabla^2 f(x)\|
\le
L_0+L_1\|\nabla f(x)\|.
\]

Assume

\[
\operatorname{dist}(x_0,X^*)\le R
\]

and that for some \(x^*\in X^*\),

\[
0\in\nabla f(x^*)+\partial h(x^*),
\qquad
\|\nabla f(x^*)\|\le G_*.
\]

The available oracle provides

\[
f(x),\qquad
\nabla f(x),\qquad
\operatorname{prox}_{\lambda h}(x).
\]

Our target is an accelerated complexity bound whose small-\(\epsilon\)
leading term is

\[
O\!\left(
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}
\right).
\]

Develop a rigorous upper-bound strategy.

1. Propose an executable accelerated proximal algorithm, using adaptive
   step sizes or backtracking if useful.
2. Identify the main invariant or potential function that drives the
   convergence proof.
3. Explain how the method can eventually exploit an effective curvature
   controlled by

\[
L_0+L_1G_*,
\]

rather than by gradients encountered far from the solution.
4. Derive the resulting convergence rate and clearly identify any finite
   preliminary or localization cost.

The desired final form is

\[
T_\epsilon
\le
T_{\mathrm{loc}}
+
O\!\left(
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}
\right),
\]

with \(T_{\mathrm{loc}}\) finite and independent of \(\epsilon\).

Give a theorem-ready statement together with the main proof architecture.
Do not hide an unproved local argument behind phrases such as
“eventually the iterates are close enough.”

## Response

Yes. A clean way to obtain the requested leading term is to **tilt the decomposition at the solution in the proof, without changing the implementable oracle**, localize only once, and then run a proximal analogue of the generalized-smooth AGD Lyapunov scheme.

The important point is that the accelerated phase can be proved to remain in a **small objective-gap region**, not a small Euclidean ball. Thus flat directions do not cause a problem.

Let
[
M_*:=L_0+L_1G_*.
]
I will assume (M_*>0); the degenerate (M_*=0) case is addressed at the end.

### 1. The tilt that exposes the correct curvature

First, one may take (x^*) satisfying simultaneously
[
|x_0-x^*|\le R,
\qquad
|\nabla f(x^*)|\le G_*.
]
Indeed, (\nabla f) is constant on the convex optimal set (X^*): if (p,q\in X^*), convexity forces (f) to be affine on ([p,q]); since (\nabla^2 f\succeq0), this implies
(\nabla^2f(p+t(q-p))(q-p)=0), hence (\nabla f(p)=\nabla f(q)).

Put
[
a:=\nabla f(x^*),
\qquad
\phi(x):=f(x)-\langle a,x\rangle,
\qquad
\psi(x):=h(x)+\langle a,x\rangle.
]
Then
[
F=\phi+\psi,
\qquad
\nabla\phi(x^*)=0,
\qquad
0\in\partial\psi(x^*).
]
Hence (x^*) minimizes **both** (\phi) and (\psi), so
[
0\le \phi(x)-\phi(x^*)\le F(x)-F^*.
\tag{1}
]

Moreover
[
|\nabla^2\phi(x)|
=|\nabla^2 f(x)|
\le L_0+L_1|a+\nabla\phi(x)|
\le M_*+L_1|\nabla\phi(x)|.
\tag{2}
]
Thus the tilted smooth part is ((M_*,L_1))-smooth **with zero gradient at the solution**.

Crucially, the tilt is invisible to the algorithm:
[
\operatorname{prox}_{\lambda\psi}
\bigl(z-\lambda\nabla\phi(y)\bigr)
==================================

\operatorname{prox}_{\lambda h}
\bigl(z-\lambda\nabla f(y)\bigr).
\tag{3}
]
So (a) and (x^*) are used only in the analysis.

The generalized cocoercivity inequality used below is the same basic inequality appearing in recent small-(\epsilon) generalized-smooth acceleration analyses: for convex (\ell)-smooth (\phi),
[
D_\phi(x,y)
\ge
|\nabla\phi(x)-\nabla\phi(y)|^2
\int_0^1
\frac{1-s}
{\ell(|\nabla\phi(x)|+s|\nabla\phi(x)-\nabla\phi(y)|)}
,ds .
\tag{4}
]
In particular it yields the explicit inverse-curvature bounds used below. ([arXiv][1]) The smooth analogue of the Lyapunov used here is
(f(y^k)-f^*+\Gamma_k|u^k-x^*|^2/2). ([arXiv][1])

---

## 2. Explicit localization phase

For (L_1>0), define
[
\delta_*:=\frac{M_*}{64L_1^2},
\tag{5}
]
and set (\delta_*=\infty) when (L_1=0). Also set
[
B:=\min{\delta_*,,M_*R^2}.
\tag{6}
]

The localization phase only needs to produce (\bar x) satisfying
[
F(\bar x)-F^*\le \frac B2,
\qquad
|\bar x-x^*|\le R.
\tag{7}
]

A completely explicit way to do this is proximal gradient with the conservative curvature
[
L_R:=M_*e^{2L_1R}.
\tag{8}
]
Run
[
x^{j+1}
=======

\operatorname{prox}*{h/L_R}
\left(x^j-\frac1{L_R}\nabla f(x^j)\right),
\qquad x^0=x_0,
\tag{9}
]
for
[
N*{\rm loc}
:=
\left\lceil\frac{L_RR^2}{B}\right\rceil
=======================================

\left\lceil
e^{2L_1R}
\max{1,64(L_1R)^2}
\right\rceil
\tag{10}
]
iterations, and put (\bar x=x^{N_{\rm loc}}).

This is not merely an existential localization statement. To verify (8)–(10), let
(g(x)=\nabla\phi(x)). From (2) and Grönwall,
[
|g(x)|
\le
\frac{M_*}{L_1}
\bigl(e^{L_1|x-x^*|}-1\bigr)
\tag{11}
]
with the natural limit (M_*|x-x^*|) for (L_1=0), and therefore
[
|\nabla^2 f(x)|
\le M_*e^{L_1r}
\quad\text{whenever }|x-x^*|\le r.
\tag{12}
]

For a proximal-gradient candidate (p) from a point
(|x-x^*|\le R), use (3) and nonexpansiveness:
[
|p-x^*|
\le
|x-x^*-\tfrac1{L_R}g(x)|
\le
R+\frac{e^{-L_1R}-e^{-2L_1R}}{L_1}
\le2R.
\tag{13}
]
Thus the whole segment ([x,p]) lies in (B(x^*,2R)), where (12) gives curvature at most (L_R). Consequently the ordinary proximal-gradient three-point inequality is valid:
[
F(x^{j+1})-F^*
\le
\frac{L_R}{2}
\left(
|x^j-x^*|^2-|x^{j+1}-x^*|^2
\right).
\tag{14}
]
This proves Fejér monotonicity
[
|x^j-x^*|\le R
\tag{15}
]
for every localization iterate, and summing (14), together with monotonicity of (F(x^j)), gives
[
F(x^N)-F^*
\le
\frac{L_RR^2}{2N}.
\tag{16}
]
The choice (10) gives exactly (7).

Thus the preliminary cost
[
T_{\rm loc}
===========

O!\left(
e^{2L_1R}\max{1,(L_1R)^2}
\right)
\tag{17}
]
is explicit, finite, and independent of (\epsilon). It is intentionally conservative; a majorization backtracking version of (9) can reduce it in practice without affecting the accelerated argument.

---

## 3. Why objective localization implies (M_*)-scale curvature

The key local lemma is:

> If
> [
> F(y)-F^*\le\delta_*,
> ]
> then
> [
> |\nabla\phi(y)|
> \le \frac{M_*}{4L_1}.
> \tag{18}
> ]

Indeed, applying (4) to (y,x^*), where
(\nabla\phi(x^*)=0), gives, with (q=|\nabla\phi(y)|),
[
\phi(y)-\phi(x^*)
\ge
\frac{q^2}{2(M_*+4L_1q)}.
\tag{19}
]
By (1), the left side is at most (F(y)-F^*).
At (q=M_*/(4L_1)), the right side equals
(M_*/(64L_1^2)=\delta_*), proving (18).

Hence every localized point satisfies
[
M_*+4L_1|\nabla\phi(y)|
\le2M_*.
\tag{20}
]

This is the exact mechanism that replaces a curvature depending on
(|\nabla f(y)|) far from the optimum by one depending on
[
M_*=L_0+L_1G_*.
]
Notice that the algorithm never needs to know (a=\nabla f(x^*)); it is solely a proof device.

---

# 4. Accelerated proximal phase

Initialize
[
y_0=u_0=\bar x,
\qquad
\Gamma_0:=\frac{B}{R^2},
\qquad
\gamma:=\frac1{2M_*}.
\tag{21}
]

For (k=0,1,\dots), set
[
\alpha_k:=\sqrt{\gamma\Gamma_k},
\qquad
c_k:=\frac{y_k+\alpha_ku_k}{1+\alpha_k},
\qquad
\beta_k:=\frac{\gamma}{1+\alpha_k},
\tag{22}
]
and compute
[
y_{k+1}
=======

\operatorname{prox}*{\beta_k h}
\bigl(c_k-\beta_k\nabla f(y_k)\bigr).
\tag{23}
]
From the proximal optimality condition, the vector
[
\xi*{k+1}
:=
\frac{c_k-y_{k+1}}{\beta_k}
-\nabla f(y_k)
\in\partial h(y_{k+1})
\tag{24}
]
is available essentially for free. Compute one new gradient
(\nabla f(y_{k+1})), define
[
v_{k+1}
:=
\nabla f(y_{k+1})+\xi_{k+1}
\in\partial F(y_{k+1}),
\tag{25}
]
and update
[
u_{k+1}
=======

u_k-\frac{\alpha_k}{\Gamma_k}v_{k+1},
\qquad
\Gamma_{k+1}
============

\frac{\Gamma_k}{1+\alpha_k}.
\tag{26}
]

Each accelerated iteration therefore uses exactly one new gradient and one prox evaluation after reusing (\nabla f(y_k)).

---

## 5. Main Lyapunov invariant

Define
[
V_k
:=
F(y_k)-F^*
+\frac{\Gamma_k}{2}|u_k-x^*|^2.
\tag{27}
]

The central invariant is
[
(1+\alpha_k)V_{k+1}\le V_k.
\tag{28}
]

More precisely, let
[
g_k:=\nabla\phi(y_k).
]
For a virtual step with arbitrary parameter (\tau>0) replacing (\gamma),
the proximal algebra gives
[
(1+\alpha_{k,\tau})V_{k+1,\tau}
\le
V_k
+\frac12
\left[
\tau-
\frac{1}{
M_*+
L_1(2|g_k|+|g_{k+1,\tau}|)
}
\right]
|g_{k+1,\tau}-g_k|^2.
\tag{29}
]

Here is the important proximal calculation behind (29). In tilted variables, let
(q_{k+1}\in\partial\psi(y_{k+1})) be the subgradient represented by (24).
Then
[
(1+\alpha_k)y_{k+1}-y_k-\alpha_ku_k
===================================

-\gamma(g_k+q_{k+1}),
\tag{30}
]
while
[
v_{k+1}
=g_{k+1}+q_{k+1}.
]
Convexity gives
[
F(y_{k+1})-F(y_k)
\le
\langle v_{k+1},y_{k+1}-y_k\rangle
-D_\phi(y_k,y_{k+1}),
\tag{31}
]
and
[
F(y_{k+1})-F^*
\le
\langle v_{k+1},y_{k+1}-x^*\rangle.
\tag{32}
]
Combining (30)–(32) with the Euclidean expansion of the (u)-update yields
[
(1+\alpha_k)V_{k+1}-V_k
\le
\frac{\gamma}{2}
|g_{k+1}-g_k|^2
---------------

D_\phi(y_k,y_{k+1}).
\tag{33}
]
Applying (4) produces (29).

This is the proximal counterpart of the smooth generalized-smooth Lyapunov argument rather than a standard FISTA potential.

---

## 6. No hidden “eventually”: the localization-preservation argument

The only apparent circularity is that to use (M_*)-scale curvature at
(y_{k+1}), one first has to know that (y_{k+1}) remains localized.

That can be closed rigorously.

Assume inductively
[
V_k\le B\le\delta_*.
\tag{34}
]
Hence
[
F(y_k)-F^*\le\delta_*,
\qquad
|g_k|\le\frac{M_*}{4L_1}.
\tag{35}
]

For the virtual step define
[
\rho(\tau)
:=
\tau-
\frac1{
M_*+L_1(2|g_k|+|g_{k+1,\tau}|)
}.
\tag{36}
]
The proximal resolvent is continuous in (\tau), so (\rho) is continuous.
Also (\rho(0)<0), whereas for
[
\bar\tau
========

\frac1{M_*+2L_1|g_k|}
]
one has (\rho(\bar\tau)\ge0).
Let (\tau^*) be its first zero.

For every (0\le\tau\le\tau^*), (29) gives
[
(1+\alpha_{k,\tau})V_{k+1,\tau}\le V_k.
\tag{37}
]
Therefore every such virtual endpoint already satisfies
[
F(y_{k+1,\tau})-F^*
\le V_k
\le\delta_*.
\tag{38}
]
The self-bounding lemma (18) then applies to the **virtual endpoint itself**:
[
|g_{k+1,\tau}|
\le\frac{M_*}{4L_1}.
\tag{39}
]
At the first zero,
[
\tau^*
======

\frac1{
M_*+L_1(2|g_k|+|g_{k+1,\tau^*}|)
}
\ge
\frac1{M_*+3M_*/4}
==================

\frac4{7M_*}

>

\frac1{2M_*}.
\tag{40}
]
Hence the actual prescribed step
[
\gamma=\frac1{2M_*}
]
lies strictly before the first possible loss of the invariant. Therefore (28) holds.

This proves localization **at every accelerated iteration by induction**. There is no asymptotic closeness assumption.

---

# 7. Rate

From (7) and (21),
[
V_0
\le
\frac B2+\frac{\Gamma_0R^2}{2}
=B,
\qquad
\frac{V_0}{\Gamma_0}\le R^2.
\tag{41}
]
Using (28) together with
(\Gamma_{k+1}=\Gamma_k/(1+\alpha_k)),
[
\frac{V_{k+1}}{\Gamma_{k+1}}
\le
\frac{V_k}{\Gamma_k},
]
and hence
[
F(y_k)-F^*
\le V_k
\le\Gamma_kR^2.
\tag{42}
]

Because
[
\gamma\Gamma_0
==============

\frac{B}{2M_*R^2}
\le\frac12,
\tag{43}
]
there is no additional accelerated burn-in. Let
[
z_k:=\frac1{\sqrt{\gamma\Gamma_k}}.
]
The recurrence gives
[
z_{k+1}
=======

z_k\sqrt{1+\frac1{z_k}},
]
so, since (z_k\ge1),
[
z_{k+1}-z_k
===========

\frac1{\sqrt{1+1/z_k}+1}
\ge
\frac1{1+\sqrt2}.
\tag{44}
]
Consequently, for (k\ge1),
[
\Gamma_k
\le
\frac{(1+\sqrt2)^2}{\gamma k^2}
===============================

\frac{2(1+\sqrt2)^2M_*}{k^2}.
\tag{45}
]
Combining with (42),
[
\boxed{
F(y_k)-F^*
\le
\frac{2(1+\sqrt2)^2
(L_0+L_1G_*)R^2}{k^2}.
}
\tag{46}
]

Thus it is enough to take
[
k
\ge
(2+\sqrt2)
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}.
\tag{47}
]

Therefore, counting one gradient-plus-prox pair as one iteration,
[
\boxed{
T_\epsilon
\le
\underbrace{
\left\lceil
e^{2L_1R}
\max{1,64(L_1R)^2}
\right\rceil
}*{T*{\rm loc}}
+
\left\lceil
(2+\sqrt2)
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}
\right\rceil
+O(1).
}
\tag{48}
]

In particular,
[
\boxed{
T_\epsilon
==========

T_{\rm loc}
+
O!\left(
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}
\right),
\qquad
T_{\rm loc}<\infty
\text{ independent of }\epsilon.
}
]

If primitive oracle calls are counted separately, multiply the iteration count by at most a universal constant: each iteration needs one new (\nabla f) and one (\operatorname{prox}_{\lambda h}); (f(x)) evaluations are not actually needed.

The localization cost above is deliberately nonoptimized. Its role is only to make the theorem unconditional. Better clipped/normalized proximal localization could reduce the exponential dependence on (L_1R) without changing the accelerated phase or its small-(\epsilon) leading term.

For (M_*=0), (f) is affine relative to the optimality tilt. Then one proximal call with
[
\lambda=\frac{R^2}{2\epsilon},
\qquad
x_\epsilon
==========

\operatorname{prox}*{\lambda h}
(x_0-\lambda\nabla f(x_0))
]
gives (F(x*\epsilon)-F^*\le\epsilon), so the degenerate case is also covered by a finite constant oracle cost.

[1]: https://arxiv.org/pdf/2508.06884 "https://arxiv.org/pdf/2508.06884"


# Stage 4

You are a theoretical optimization researcher specializing in oracle
lower bounds and hard-instance construction.

Consider the class of composite convex problems

\[
\min_{x\in\mathbb{R}^d}F(x):=f(x)+h(x),
\]

where \(h\) is proper, closed, convex, and proximable, while \(f\) satisfies

\[
\|\nabla^2 f(x)\|
\le
L_0+L_1\|\nabla f(x)\|.
\]

Assume the initial distance to the solution set is at most \(R\), and
there exists an optimum \(x^*\) satisfying

\[
0\in\nabla f(x^*)+\partial h(x^*),
\qquad
\|\nabla f(x^*)\|\le G_*.
\]

We want to determine whether the dependence

\[
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}
\]

is unavoidable.

Search for a composite hard instance giving a lower bound of order

\[
\Omega\!\left(
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{\epsilon}}
\right).
\]

A natural starting point is a classical smooth convex hard instance with
smoothness scale

\[
L=L_0+L_1G_*.
\]

Explore how its difficulty could be embedded into a composite problem so
that:

1. the resulting \(f\) satisfies the required
   \((L_0,L_1)\)-smoothness condition;
2. the optimal smooth-gradient scale is genuinely of order \(G_*\);
3. the proximal oracle does not reveal information that destroys the
   original hard instance;
4. the resulting oracle transcript can be reduced to that of the smooth
   problem.

Generate a few candidate constructions, select the simplest valid one, and
derive the corresponding oracle lower bound.

State precisely the class of proximal first-order methods for which the
argument is valid. Do not automatically extend a deterministic or
span-based lower bound to unrestricted randomized methods.

## Response 

Yes. A one-dimensional orthogonal lift of the classical smooth hard instance gives the desired dependence essentially for free. The important device is to place the (G_*)-sized gradient in a direction orthogonal to all hard curvature, so it cannot be canceled by (\nabla\phi) away from the optimum.

Set
[
L:=L_0+L_1G_*.
]
Assume (L>0); if (L=0), the proposed lower-bound expression is zero.

### Candidate embeddings

Starting from an (L)-smooth convex hard function (\phi:\mathbb R^n\to\mathbb R), there are several possibilities.

1. The tempting same-space construction
   [
   f(z)=\phi(z)+\langle a,z\rangle,\qquad
   h(z)=-\langle a,z\rangle,\qquad |a|=G_*,
   ]
   gives (F=\phi) and (|\nabla f(z^*)|=G_*), but is not automatically valid. Indeed,
   [
   |\nabla f(z)|=|\nabla\phi(z)+a|
   ]
   can become much smaller than (G_*), so
   (|\nabla^2\phi(z)|\le L_0+L_1G_*) does not imply
   (|\nabla^2 f(z)|\le L_0+L_1|\nabla f(z)|).

2. Introduce (s\in\mathbb R) and put
   [
   f(z,s)=\phi(z)+G_*s,\qquad
   h(z,s)=\delta_{{0}}(s).
   ]
   Then the hard problem is exactly (\phi) on the feasible hyperplane, while
   [
   \operatorname{prox}_{\lambda h}(u,\tau)=(u,0).
   ]
   This is the shortest construction.

3. A finite-valued version, which I prefer for stating the reduction, is
   [
   \boxed{
   f(z,s)=\phi(z)+G_*s,\qquad
   h(z,s)=G_*|s|.
   }
   ]
   Here
   [
   F(z,s)=\phi(z)+2G_*[s]*+,
   ]
   and
   [
   \operatorname{prox}*{\lambda h}(u,\tau)
   =======================================

   \left(
   u,,
   \operatorname{sign}(\tau)(|\tau|-\lambda G_*)*+
   \right).
   ]
   Thus the prox oracle is completely independent of the hidden hard instance. If a unique auxiliary minimizer is desired, replace (h) by
   (G**|s|+\frac{\mu}{2}s^2), (\mu>0); nothing in the argument changes.

I will use candidate 3 below.

## Verification of the construction

Let (\phi) be convex and (L)-smooth, with a minimizer (z^*). Define
[
f(z,s)=\phi(z)+G_*s,
\qquad
h(z,s)=G_*|s|.
]

Since
[
\nabla f(z,s)=
\begin{pmatrix}
\nabla\phi(z)\
G_*
\end{pmatrix},
]
we have the global gradient floor
[
|\nabla f(z,s)|
===============

\sqrt{|\nabla\phi(z)|^2+G_*^2}
\ge G_*.
]
Moreover,
[
\nabla^2 f(z,s)
===============

\begin{pmatrix}
\nabla^2\phi(z)&0\
0&0
\end{pmatrix},
]
and consequently
[
|\nabla^2 f(z,s)|
\le L
=L_0+L_1G_*
\le
L_0+L_1|\nabla f(z,s)|.
]
So the required ((L_0,L_1))-smoothness condition holds globally.

Take
[
x^*=(z^*,0).
]
Because (\nabla\phi(z^*)=0),
[
\nabla f(x^*)=(0,G_*),
\qquad
\boxed{|\nabla f(x^*)|=G_*}.
]
Also
[
\partial_s h(0)=[-G_*,G_*],
]
hence (-G_*\in\partial_s h(0)), and therefore
[
0\in\nabla f(x^*)+\partial h(x^*).
]
Thus (G_*) is not merely an upper bound: the selected optimum has smooth-gradient norm exactly (G_*).

The total objective satisfies
[
F(z,s)
======

\phi(z)+2G_*[s]_+
\ge \phi(z),
]
with equality whenever (s\le0). Hence
[
\operatorname*{argmin}F
=======================

\operatorname*{argmin}\phi\times(-\infty,0]
\quad(G_*>0).
]
Taking (x_0=(z_0,0)),
[
\operatorname{dist}(x_0,\operatorname*{argmin}F)
================================================

\operatorname{dist}(z_0,\operatorname*{argmin}\phi)
\le R.
]

Most importantly, for every candidate output ((\widehat z,\widehat s)),
[
\boxed{
F(\widehat z,\widehat s)-F^*
\ge
\phi(\widehat z)-\phi^*.
}
\tag{1}
]

## Exact oracle-transcript reduction

Consider the standard deterministic proximal first-order black-box model. The algorithm may adaptively and at arbitrary points query
[
\mathcal O_f(z,s)
=================

\bigl(f(z,s),\nabla f(z,s)\bigr)
]
and, for arbitrary (\lambda>0),
[
\mathcal P_h(v,\lambda)
=======================

\operatorname{prox}*{\lambda h}(v).
]
Between oracle calls it may perform arbitrary deterministic computations. It may even be given the complete formula for (h(z,s)=G**|s|) for free.

Given a composite algorithm (\mathcal A), construct a smooth first-order algorithm (\mathcal B) for (\phi). Whenever (\mathcal A) asks for (\mathcal O_f(z,s)), (\mathcal B) makes one query
[
\mathcal O_\phi(z)=(\phi(z),\nabla\phi(z))
]
and returns to (\mathcal A)
[
\left(
\phi(z)+G_*s,,
(\nabla\phi(z),G_*)
\right).
]
Whenever (\mathcal A) makes a proximal query, (\mathcal B) answers it locally by soft thresholding; no query to (\phi) is required.

Thus the entire composite transcript can be simulated with exactly one smooth oracle call per (f)-oracle call and zero smooth oracle calls per proximal query. At termination, (\mathcal B) outputs the (z)-component (\widehat z). By (1),
[
F(\widehat z,\widehat s)-F^*\le\epsilon
\quad\Longrightarrow\quad
\phi(\widehat z)-\phi^*\le\epsilon.
\tag{2}
]

So any deterministic composite method beating the desired rate would immediately give a deterministic smooth first-order method beating the classical smooth convex lower bound.

## Plugging in the classical smooth hard instance

A standard quadratic-chain construction gives, after (T) oracle calls,
[
\phi(\widehat z)-\phi^*
\ge
\frac{LR^2}{8(T+1)^2}
]
for span-respecting transcripts. One explicit form uses (m=T+1),
[
y^\top By
=========

y_1^2+\sum_{i=1}^{m-1}(y_i-y_{i+1})^2,
]
and
[
\phi_T(y)
=========

\frac{L}{8}y^\top By
-\frac{L\alpha}{4}e_1^\top y,
\qquad
\alpha=\frac{R}{\sqrt m}.
]
Its minimizer is (y^*=\alpha{\bf 1}), with (|y^*|=R), and the zero-chain structure reveals at most one new coordinate per query. A recent exposition gives exactly the bound (LR^2/[8(T+1)^2]) for every span-respecting transcript. ([智源李][1])

More importantly for your question, the span restriction need not be imposed on the final deterministic result. The standard orthogonal-lifting/resisting-oracle argument hides the chain in an adaptively selected subspace. For every unrestricted deterministic smooth first-order method and dimension (D\ge2T+2), one can choose an (L)-smooth convex quadratic with a minimizer at distance at most (R) for which
[
\phi(\widehat z)-\phi^*
\ge
\frac{LR^2}{8(T+1)^2}.
]
([智源李][1]) The general zero-respecting-to-deterministic reduction via adversarial orthogonal rotations is also formalized in the resisting-oracle literature. ([NSF][2])

Apply that smooth theorem to the simulator (\mathcal B), and then embed its hard (\phi) using the construction above. In composite dimension
[
d=D+1\ge2T+3,
]
we obtain
[
\boxed{
F(\widehat x_T)-F^*
\ge
\frac{(L_0+L_1G_*)R^2}
{8(T+1)^2}.
}
\tag{3}
]

Consequently, any method guaranteeing (F(\widehat x)-F^*\le\epsilon) uniformly over this class must have
[
T+1
\ge
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt{8\epsilon}},
]
or
[
\boxed{
T
\ge
\frac{1}{\sqrt8}
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt\epsilon}-1
==========================================

\Omega!\left(
\frac{R\sqrt{L_0+L_1G_*}}{\sqrt\epsilon}
\right).
}
]

Thus the (L_1G_*) contribution is information-theoretically unavoidable in this composite oracle model, even though the hard (f) itself belongs to the much smaller subclass of globally (L)-smooth convex functions.

## Exactly which algorithms are covered?

Equation (3) applies to **arbitrary deterministic adaptive proximal first-order black-box algorithms** having access to exact function/gradient queries for (f) and exact (\operatorname{prox}_{\lambda h}) queries for (h), with arbitrary query locations and arbitrary (\lambda>0). There is no linear-span assumption in this version, because the smooth lower bound being plugged into the simulation is the unrestricted deterministic resisting-oracle lower bound. The bound is on the number of (f)-first-order queries; allowing arbitrarily many prox queries cannot help because those queries contain no information about (\phi). It therefore also lower-bounds total oracle calls in the usual model where both calls are charged.

The claim does **not** automatically cover unrestricted randomized algorithms. The deterministic resisting-oracle quantifiers are
[
\forall,\mathcal A_{\rm det};\exists,\phi_{\mathcal A},
]
and applying this separately after fixing each random seed would generally produce a different hard function for each seed. That is not a valid randomized minimax argument. A separate distributional/Yao-type smooth lower bound would be needed; the product-space reduction above would then transfer that result to the composite class.

There is one limited randomized extension that is immediate: for randomized methods whose projected hard-block transcript is span/zero-respecting for every realization of the randomness, the fixed quadratic-chain lower bound is pathwise—the underlying theorem is stated for every such transcript—so randomization cannot help within that restricted class. ([智源李][1])

The central construction is therefore simply
[
\boxed{
f(z,s)=\phi(z)+G_*s,\qquad h(z,s)=G_*|s|,
}
]
with the hard curvature confined to (z) and the permanent (G_*)-gradient component confined to the orthogonal (s)-direction. This simultaneously resolves the smoothness-condition issue and makes the proximal oracle irrelevant to the hidden hard instance.

[1]: https://zhiyuanli.ttic.edu/convex-optimization-site/notes/lecture12.pdf "TTIC 31070: Convex Optimization"
[2]: https://par.nsf.gov/servlets/purl/10378816?utm_source=chatgpt.com "Mathematical Programming (2020) 184:71–120"
