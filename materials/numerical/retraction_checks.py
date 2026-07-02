"""Numerical checks for the 5-factor Grover-compatible retraction.

This script extracts and cleans up the NumPy code that was generated during the
property-constrained synthesis step of the Grover-compatible Riemannian
optimization case study.

It checks the two numerical properties used in the manuscript:

    (P2) gamma(0; x, y) = I,
    (P3) (gamma(h; x, y) - I) / h ~= x X0 + y Y0,

where X0 = [H, psi0] and Y0 = i[H, X0].

The default run uses the canonical 2-by-2 noncommuting projector pair from the
recorded prompt output. An optional random high-dimensional projector test is
also provided as an adversarial check.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from typing import Iterable

import numpy as np


Array = np.ndarray


@dataclass(frozen=True)
class RetractionCheckResult:
    """One finite-difference check result."""

    x: float
    y: float
    p2_error: float
    p3_error: float
    p2_pass: bool
    p3_pass: bool


def exp_projector(theta: float, projector: Array) -> Array:
    """Compute exp(i theta P) for a projector P."""

    n = projector.shape[0]
    identity = np.eye(n, dtype=complex)
    return identity + (np.exp(1j * theta) - 1.0) * projector


def gamma_5factor(t: float, x: float, y: float, h_projector: Array, psi0: Array) -> Array:
    """Compute the 5-factor product gamma(t; x, y)."""

    n = h_projector.shape[0]
    identity = np.eye(n, dtype=complex)

    if x == 0.0 and y == 0.0:
        return identity

    radius = np.sqrt(x * x + y * y)
    phi = np.arctan2(y, x)
    a = np.sqrt(radius)
    b = -np.sqrt(radius)
    sqrt_t = np.sqrt(t)

    u1 = exp_projector(phi + a * sqrt_t, h_projector)
    u2 = exp_projector(b * sqrt_t, psi0)
    u3 = exp_projector(-a * sqrt_t, h_projector)
    u4 = exp_projector(-b * sqrt_t, psi0)
    u5 = exp_projector(-phi, h_projector)
    return u1 @ u2 @ u3 @ u4 @ u5


def compute_x0_y0(h_projector: Array, psi0: Array) -> tuple[Array, Array]:
    """Compute X0 = [H, psi0] and Y0 = i[H, X0]."""

    x0 = h_projector @ psi0 - psi0 @ h_projector
    y0 = 1j * (h_projector @ x0 - x0 @ h_projector)
    return x0, y0


def default_seed_set() -> list[tuple[float, float]]:
    """Seed points used in the original finite-difference test."""

    return [
        (0.0, 0.0),
        (1.0, 0.0),
        (0.0, 1.0),
        (1.0, 2.0),
        (-1.5, 0.7),
        (0.3, -0.8),
    ]


def canonical_two_by_two_pair(theta: float = 0.7) -> tuple[Array, Array]:
    """Return the canonical noncommuting 2-by-2 projector pair."""

    c = np.cos(theta)
    s = np.sin(theta)
    h_projector = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
    psi_vec = np.array([[c], [s]], dtype=complex)
    psi0 = psi_vec @ psi_vec.conj().T
    return h_projector, psi0


def random_projector_pair(n: int, rank_h: int, seed: int) -> tuple[Array, Array]:
    """Generate a random projector H and a random rank-one projector psi0."""

    if not 1 <= rank_h < n:
        raise ValueError("rank_h must satisfy 1 <= rank_h < n")

    rng = np.random.default_rng(seed)
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    q, _ = np.linalg.qr(z)
    diagonal = np.diag([1.0] * rank_h + [0.0] * (n - rank_h))
    h_projector = q @ diagonal @ q.conj().T

    v = rng.normal(size=(n, 1)) + 1j * rng.normal(size=(n, 1))
    v = v / np.linalg.norm(v)
    psi0 = v @ v.conj().T
    return h_projector, psi0


def check_retraction(
    h_projector: Array,
    psi0: Array,
    seed_set: Iterable[tuple[float, float]] | None = None,
    h: float = 1e-6,
    eps_p2: float = 1e-12,
    eps_p3: float = 5e-3,
) -> list[RetractionCheckResult]:
    """Run (P2) and (P3) checks on a seed set."""

    if seed_set is None:
        seed_set = default_seed_set()

    n = h_projector.shape[0]
    identity = np.eye(n, dtype=complex)
    x0, y0 = compute_x0_y0(h_projector, psi0)

    results: list[RetractionCheckResult] = []
    for x, y in seed_set:
        gamma_zero = gamma_5factor(0.0, x, y, h_projector, psi0)
        p2_error = np.linalg.norm(gamma_zero - identity, ord="fro")

        gamma_h = gamma_5factor(h, x, y, h_projector, psi0)
        finite_difference = (gamma_h - identity) / h
        target_velocity = x * x0 + y * y0
        p3_error = np.linalg.norm(finite_difference - target_velocity, ord="fro")

        results.append(
            RetractionCheckResult(
                x=x,
                y=y,
                p2_error=float(p2_error),
                p3_error=float(p3_error),
                p2_pass=bool(p2_error <= eps_p2),
                p3_pass=bool(p3_error <= eps_p3),
            )
        )

    return results


def print_results(
    label: str,
    results: Iterable[RetractionCheckResult],
    eps_p2: float,
    eps_p3: float,
) -> bool:
    """Print results and return True iff all checks pass."""

    print(f"\n{label}")
    print("-" * len(label))
    all_pass = True
    for result in results:
        row_pass = result.p2_pass and result.p3_pass
        all_pass = all_pass and row_pass
        status = "PASS" if row_pass else "FAIL"
        print(
            f"(x,y)=({result.x:7.3f},{result.y:7.3f}) "
            f"P2={result.p2_error:.3e} "
            f"P3={result.p3_error:.3e} "
            f"{status}"
        )

    print(f"tolerances: eps_p2={eps_p2:.1e}, eps_p3={eps_p3:.1e}")
    return all_pass


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run finite-difference checks for the 5-factor retraction."
    )
    parser.add_argument("--h", type=float, default=1e-6, help="finite-difference step")
    parser.add_argument("--eps-p2", type=float, default=1e-12, help="P2 tolerance")
    parser.add_argument("--eps-p3", type=float, default=5e-3, help="P3 tolerance")
    parser.add_argument(
        "--random",
        action="store_true",
        help="also run a random high-dimensional projector test",
    )
    parser.add_argument("--n", type=int, default=6, help="dimension for random test")
    parser.add_argument("--rank-h", type=int, default=2, help="rank of random H")
    parser.add_argument("--seed", type=int, default=2026, help="random seed")
    return parser.parse_args()


def main() -> int:
    args = parse_args()

    h_projector, psi0 = canonical_two_by_two_pair()
    canonical_results = check_retraction(
        h_projector,
        psi0,
        h=args.h,
        eps_p2=args.eps_p2,
        eps_p3=args.eps_p3,
    )
    ok = print_results("Canonical 2x2 projector test", canonical_results, args.eps_p2, args.eps_p3)

    if args.random:
        h_random, psi0_random = random_projector_pair(args.n, args.rank_h, args.seed)
        random_results = check_retraction(
            h_random,
            psi0_random,
            h=args.h,
            eps_p2=args.eps_p2,
            eps_p3=args.eps_p3,
        )
        ok = (
            print_results(
                f"Random projector test (n={args.n}, rank_h={args.rank_h}, seed={args.seed})",
                random_results,
                args.eps_p2,
                args.eps_p3,
            )
            and ok
        )

    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
