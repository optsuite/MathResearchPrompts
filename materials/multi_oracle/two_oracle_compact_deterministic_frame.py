from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np


PATTERNS = [(0, 0), (1, 0), (0, 1), (1, 1)]
H1 = np.diag([b[0] for b in PATTERNS]).astype(complex)
H2 = np.diag([b[1] for b in PATTERNS]).astype(complex)
AAVG = 0.5 * (H1 + H2)
WEIGHTS = np.array([sum(b) for b in PATTERNS])
G_SET = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)]
OUT_DIR = Path(__file__).resolve().parents[1] / "notes" / "figs"
OUT_DIR.mkdir(parents=True, exist_ok=True)
LINE_SEARCH_MAX_STEP = 2.0


def projector_phase_on_state(state, vector, theta):
    return state + (np.exp(1j * theta) - 1.0) * vector * np.vdot(vector, state)


def h_phase_on_state(state, hmat, theta):
    return state + (np.exp(1j * theta) - 1.0) * (hmat @ state)


def compact_word(g, epsilon):
    g1, g2 = g
    return [
        ("H1", 0.5 * np.pi * g1),
        ("H2", 0.5 * np.pi * g2),
        ("P0", 0.5 * np.pi),
        ("H1", 0.25 * np.pi * epsilon),
        ("H2", 0.25 * np.pi * epsilon),
    ]


def apply_word(psi0, word):
    """Apply the matrix product W to psi0; hence the rightmost gate acts first."""
    state = psi0.copy()
    for gate, theta in reversed(word):
        if gate == "H1":
            state = h_phase_on_state(state, H1, theta)
        elif gate == "H2":
            state = h_phase_on_state(state, H2, theta)
        elif gate == "P0":
            state = projector_phase_on_state(state, psi0, theta)
        else:
            raise ValueError(gate)
    return state / np.linalg.norm(state)


def compact_frame_states(psi0):
    return [apply_word(psi0, compact_word(g, eps)) for g in G_SET for eps in (0, 1)]


def mat_to_realvec(mat):
    return np.concatenate([mat.real.reshape(-1), mat.imag.reshape(-1)])


def frame_matrix(frame_states):
    return np.column_stack(
        [mat_to_realvec(1j * np.outer(phi, phi.conj())) for phi in frame_states]
    )


def wavg_basis():
    basis = []
    for b in range(4):
        for c in range(b + 1, 4):
            if WEIGHTS[b] == WEIGHTS[c]:
                continue
            ebc = np.zeros((4, 4), dtype=complex)
            ecb = np.zeros((4, 4), dtype=complex)
            ebc[b, c] = 1.0
            ecb[c, b] = 1.0
            basis.append(ebc - ecb)
            basis.append(1j * (ebc + ecb))
    return basis


BAVG = np.column_stack([mat_to_realvec(z) for z in wavg_basis()])


def frame_condition_metrics(probs):
    psi0 = np.sqrt(np.array(probs, dtype=float)).astype(complex)
    frame_states = compact_frame_states(psi0)
    bmat = frame_matrix(frame_states)
    singular_values = np.linalg.svd(bmat, compute_uv=False)
    rank = int(np.sum(singular_values > 1e-10))
    rank_aug = int(np.sum(np.linalg.svd(np.column_stack([bmat, BAVG]), compute_uv=False) > 1e-10))
    max_residual = 0.0
    max_coeff_norm = 0.0
    for j in range(BAVG.shape[1]):
        coeffs, *_ = np.linalg.lstsq(bmat, BAVG[:, j], rcond=None)
        max_residual = max(max_residual, np.linalg.norm(bmat @ coeffs - BAVG[:, j]))
        max_coeff_norm = max(max_coeff_norm, np.linalg.norm(coeffs))
    nonzero = singular_values[singular_values > 1e-12]
    cond = float(nonzero[0] / nonzero[-1])
    return rank, rank_aug, max_residual, float(singular_values[-1]), cond, max_coeff_norm


def average_gradient(state):
    rho = np.outer(state, state.conj())
    return AAVG @ rho - rho @ AAVG


def objective(state):
    probs = np.abs(state) ** 2
    return float(np.real(np.vdot(state, AAVG @ state))), float(probs[3]), probs


def apply_frame_retraction(state, frame_states, coeffs, step):
    out = state.copy()
    for coeff, phi in zip(coeffs, frame_states):
        if abs(coeff) > 1e-14:
            out = projector_phase_on_state(out, phi, step * coeff)
    return out / np.linalg.norm(out)


def line_search(state, frame_states, coeffs, current_f, max_step=3.0):
    grid = np.linspace(0.0, max_step, 121)
    values = [
        objective(apply_frame_retraction(state, frame_states, coeffs, step))[0]
        for step in grid
    ]
    best_idx = int(np.argmax(values))
    best_step = float(grid[best_idx])
    best_value = float(values[best_idx])

    lo = grid[max(0, best_idx - 1)]
    hi = grid[min(len(grid) - 1, best_idx + 1)]
    gr = (np.sqrt(5.0) - 1.0) / 2.0
    x1 = hi - gr * (hi - lo)
    x2 = lo + gr * (hi - lo)
    f1 = objective(apply_frame_retraction(state, frame_states, coeffs, x1))[0]
    f2 = objective(apply_frame_retraction(state, frame_states, coeffs, x2))[0]
    for _ in range(35):
        if f1 < f2:
            lo = x1
            x1 = x2
            f1 = f2
            x2 = lo + gr * (hi - lo)
            f2 = objective(apply_frame_retraction(state, frame_states, coeffs, x2))[0]
        else:
            hi = x2
            x2 = x1
            f2 = f1
            x1 = hi - gr * (hi - lo)
            f1 = objective(apply_frame_retraction(state, frame_states, coeffs, x1))[0]
    refined_step = 0.5 * (lo + hi)
    refined_value = objective(apply_frame_retraction(state, frame_states, coeffs, refined_step))[0]
    if refined_value > best_value:
        best_step = float(refined_step)
        best_value = float(refined_value)

    if best_value <= current_f + 1e-14:
        step = min(max_step, 1.0)
        for _ in range(50):
            value = objective(apply_frame_retraction(state, frame_states, coeffs, step))[0]
            if value > current_f + 1e-12:
                return step, value
            step *= 0.5
        return 0.0, current_f
    return best_step, best_value


def run_rga(seed, max_iter=400, tol=1e-10):
    rng = np.random.default_rng(seed)
    probs = rng.dirichlet(np.array([0.7, 0.9, 0.8, 0.35]))
    probs = 0.96 * probs + 0.01
    probs = probs / probs.sum()
    psi0 = np.sqrt(probs).astype(complex)
    frame_states = compact_frame_states(psi0)
    bmat = frame_matrix(frame_states)
    pinv = np.linalg.pinv(bmat, rcond=1e-10)
    state = psi0.copy()
    max_coeff_residual = 0.0
    max_coeff_norm = 0.0
    history = []

    for iteration in range(max_iter):
        fval, p11, _ = objective(state)
        omega = average_gradient(state)
        grad_norm = np.linalg.norm(omega, "fro")
        history.append((fval, p11, grad_norm))
        if 1.0 - p11 < tol or grad_norm < tol:
            break
        coeffs = pinv @ mat_to_realvec(omega)
        max_coeff_residual = max(max_coeff_residual, np.linalg.norm(bmat @ coeffs - mat_to_realvec(omega)))
        max_coeff_norm = max(max_coeff_norm, np.linalg.norm(coeffs))
        step, _ = line_search(state, frame_states, coeffs, fval, max_step=LINE_SEARCH_MAX_STEP)
        if step == 0.0:
            break
        state = apply_frame_retraction(state, frame_states, coeffs, step)

    fval, p11, _ = objective(state)
    return {
        "seed": seed,
        "iters": len(history) - 1,
        "init_f": history[0][0],
        "init_p11": history[0][1],
        "final_f": fval,
        "final_p11": p11,
        "final_grad": float(np.linalg.norm(average_gradient(state), "fro")),
        "coeff_residual": max_coeff_residual,
        "max_coeff_norm": max_coeff_norm,
    }


def run_rga_history(seed, max_iter=120, tol=1e-10):
    rng = np.random.default_rng(seed)
    probs = rng.dirichlet(np.array([0.7, 0.9, 0.8, 0.35]))
    probs = 0.96 * probs + 0.01
    probs = probs / probs.sum()
    psi0 = np.sqrt(probs).astype(complex)
    frame_states = compact_frame_states(psi0)
    bmat = frame_matrix(frame_states)
    pinv = np.linalg.pinv(bmat, rcond=1e-10)
    state = psi0.copy()
    history = {"f": [], "p11": [], "grad": [], "step": [], "coeff_residual": []}

    for _ in range(max_iter):
        fval, p11, _ = objective(state)
        omega = average_gradient(state)
        grad_norm = np.linalg.norm(omega, "fro")
        history["f"].append(fval)
        history["p11"].append(p11)
        history["grad"].append(grad_norm)
        if 1.0 - p11 < tol or grad_norm < tol:
            break
        coeffs = pinv @ mat_to_realvec(omega)
        history["coeff_residual"].append(np.linalg.norm(bmat @ coeffs - mat_to_realvec(omega)))
        step, _ = line_search(state, frame_states, coeffs, fval, max_step=LINE_SEARCH_MAX_STEP)
        history["step"].append(step)
        if step == 0.0:
            break
        state = apply_frame_retraction(state, frame_states, coeffs, step)
    return history


def plot_convergence():
    seeds = list(range(100, 108))
    histories = {seed: run_rga_history(seed) for seed in seeds}

    plt.rcParams.update({
        "font.size": 10,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "lines.linewidth": 1.7,
    })
    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.4))
    colors = plt.cm.viridis(np.linspace(0.05, 0.9, len(seeds)))

    for color, seed in zip(colors, seeds):
        h = histories[seed]
        k = np.arange(len(h["f"]))
        axes[0, 0].plot(k, h["f"], color=color, label=f"seed {seed}")
        axes[0, 1].semilogy(k, np.maximum(1.0 - np.array(h["f"]), 1e-16), color=color)
        axes[1, 0].semilogy(k, np.maximum(1.0 - np.array(h["p11"]), 1e-16), color=color)
        axes[1, 1].semilogy(k, np.maximum(np.array(h["grad"]), 1e-16), color=color)

    axes[0, 0].set_title(r"Objective $f_{\mathrm{avg}}$")
    axes[0, 0].set_xlabel("iteration")
    axes[0, 0].set_ylabel(r"$f_{\mathrm{avg}}$")
    axes[0, 0].set_ylim(0.15, 1.02)
    axes[0, 0].legend(ncol=2, fontsize=7)

    axes[0, 1].set_title(r"Distance $1-f_{\mathrm{avg}}$")
    axes[0, 1].set_xlabel("iteration")
    axes[0, 1].set_ylabel(r"$1-f_{\mathrm{avg}}$")

    axes[1, 0].set_title(r"Intersection error $1-p_{11}$")
    axes[1, 0].set_xlabel("iteration")
    axes[1, 0].set_ylabel(r"$1-p_{11}$")

    axes[1, 1].set_title(r"Riemannian gradient norm")
    axes[1, 1].set_xlabel("iteration")
    axes[1, 1].set_ylabel(r"$\|[\bar H,\psi_k]\|_F$")

    fig.tight_layout()
    path = OUT_DIR / "two_oracle_compact_frame_rga_convergence.pdf"
    fig.savefig(path, bbox_inches="tight")
    plt.close(fig)
    return path, histories


def make_full_data(counts):
    n = int(np.sum(counts))
    h1diag = np.empty(n)
    h2diag = np.empty(n)
    q_basis = np.zeros((n, 4), dtype=complex)
    start = 0
    for idx, (count, b) in enumerate(zip(counts, PATTERNS)):
        stop = start + int(count)
        h1diag[start:stop] = b[0]
        h2diag[start:stop] = b[1]
        q_basis[start:stop, idx] = 1.0 / np.sqrt(count)
        start = stop
    psi0 = np.ones(n, dtype=complex) / np.sqrt(n)
    return psi0, h1diag, h2diag, q_basis


def h_phase_diag_state(state, hdiag, theta):
    return state + (np.exp(1j * theta) - 1.0) * hdiag * state


def apply_word_general(psi0, h1diag, h2diag, word):
    state = psi0.copy()
    for gate, theta in reversed(word):
        if gate == "H1":
            state = h_phase_diag_state(state, h1diag, theta)
        elif gate == "H2":
            state = h_phase_diag_state(state, h2diag, theta)
        elif gate == "P0":
            state = projector_phase_on_state(state, psi0, theta)
        else:
            raise ValueError(gate)
    return state / np.linalg.norm(state)


def compact_frame_states_general(psi0, h1diag, h2diag):
    return [
        apply_word_general(psi0, h1diag, h2diag, compact_word(g, eps))
        for g in G_SET
        for eps in (0, 1)
    ]


def frame_matrix_general(frame_states):
    return np.column_stack(
        [mat_to_realvec(1j * np.outer(phi, phi.conj())) for phi in frame_states]
    )


def average_gradient_diag(state, diag):
    rho = np.outer(state, state.conj())
    return np.diag(diag) @ rho - rho @ np.diag(diag)


def objective_full(state, a_diag, q_basis):
    coords = q_basis.conj().T @ state
    fval = float(np.real(np.vdot(state, a_diag * state)))
    return fval, float(abs(coords[3]) ** 2), coords


def run_classical_full_history(seed=410, n=64, max_iter=80):
    rng = np.random.default_rng(seed)
    counts = rng.multinomial(n - 4, rng.dirichlet(np.ones(4))) + 1
    q = counts / counts.sum()

    alpha = np.sqrt(q).astype(complex)
    full_state, h1_full, h2_full, q_basis = make_full_data(counts)
    a_full = 0.5 * (h1_full + h2_full)

    frame_red = compact_frame_states(alpha)
    frame_full = compact_frame_states_general(full_state, h1_full, h2_full)
    bmat_red = frame_matrix(frame_red)
    bmat_full = frame_matrix_general(frame_full)
    pinv_red = np.linalg.pinv(bmat_red, rcond=1e-10)
    pinv_full = np.linalg.pinv(bmat_full, rcond=1e-10)

    history = {
        "f_red": [],
        "f_full": [],
        "p11_red": [],
        "p11_full": [],
        "grad_red": [],
        "grad_full": [],
        "state_gap": [],
        "f_gap": [],
        "p11_gap": [],
        "coeff_gap": [],
        "counts": counts,
    }

    for _ in range(max_iter):
        f_red, p11_red, _ = objective(alpha)
        f_full, p11_full, coords_full = objective_full(full_state, a_full, q_basis)
        omega_red = average_gradient(alpha)
        omega_full = average_gradient_diag(full_state, a_full)
        coeff_red = pinv_red @ mat_to_realvec(omega_red)
        coeff_full = pinv_full @ mat_to_realvec(omega_full)

        history["f_red"].append(f_red)
        history["f_full"].append(f_full)
        history["p11_red"].append(p11_red)
        history["p11_full"].append(p11_full)
        history["grad_red"].append(np.linalg.norm(omega_red, "fro"))
        history["grad_full"].append(np.linalg.norm(omega_full, "fro"))
        history["state_gap"].append(np.linalg.norm(coords_full - alpha))
        history["f_gap"].append(abs(f_full - f_red))
        history["p11_gap"].append(abs(p11_full - p11_red))
        history["coeff_gap"].append(np.linalg.norm(coeff_full - coeff_red))

        if 1.0 - p11_red < 1e-9:
            break
        step, _ = line_search(alpha, frame_red, coeff_red, f_red, max_step=LINE_SEARCH_MAX_STEP)
        alpha = apply_frame_retraction(alpha, frame_red, coeff_red, step)
        full_state = apply_frame_retraction(full_state, frame_full, coeff_red, step)
    return history


def plot_classical_full_comparison():
    h = run_classical_full_history()
    k = np.arange(len(h["f_red"]))

    plt.rcParams.update({
        "font.size": 10,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "lines.linewidth": 1.8,
    })
    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.4))

    axes[0, 0].plot(k, h["f_red"], label="reduced 4D", color="#1f77b4")
    axes[0, 0].plot(k, h["f_full"], "--", label="full matrix", color="#ff7f0e")
    axes[0, 0].set_title("Objective comparison")
    axes[0, 0].set_xlabel("iteration")
    axes[0, 0].set_ylabel(r"$f_{\mathrm{avg}}$")
    axes[0, 0].legend(fontsize=8)

    axes[0, 1].semilogy(k, np.maximum(1.0 - np.array(h["f_red"]), 1e-16), label="reduced 4D")
    axes[0, 1].semilogy(k, np.maximum(1.0 - np.array(h["f_full"]), 1e-16), "--", label="full matrix")
    axes[0, 1].set_title("Distance to optimum")
    axes[0, 1].set_xlabel("iteration")
    axes[0, 1].set_ylabel(r"$1-f_{\mathrm{avg}}$")

    axes[1, 0].semilogy(k, np.maximum(np.array(h["grad_red"]), 1e-16), label="reduced 4D")
    axes[1, 0].semilogy(k, np.maximum(np.array(h["grad_full"]), 1e-16), "--", label="full matrix")
    axes[1, 0].set_title("Gradient norm")
    axes[1, 0].set_xlabel("iteration")
    axes[1, 0].set_ylabel(r"$\|[\bar H,\psi_k]\|_F$")

    axes[1, 1].semilogy(k, np.maximum(np.array(h["f_gap"]), 1e-18), label=r"$f$ gap")
    axes[1, 1].semilogy(k, np.maximum(np.array(h["p11_gap"]), 1e-18), label=r"$p_{11}$ gap")
    axes[1, 1].semilogy(k, np.maximum(np.array(h["state_gap"]), 1e-18), label="state gap")
    axes[1, 1].semilogy(k, np.maximum(np.array(h["coeff_gap"]), 1e-18), label="coeff gap")
    axes[1, 1].set_title("Reduced vs full discrepancies")
    axes[1, 1].set_xlabel("iteration")
    axes[1, 1].set_ylabel("gap")
    axes[1, 1].legend(fontsize=8)

    fig.suptitle(f"Compact deterministic frame, counts={list(map(int, h['counts']))}")
    fig.tight_layout()
    path = OUT_DIR / "two_oracle_compact_classical_full_comparison.pdf"
    fig.savefig(path, bbox_inches="tight")
    plt.close(fig)
    return path, h


def proportions_for_n(n):
    if n < 8 or n % 4 != 0:
        raise ValueError("n must be a multiple of 4 and at least 8")
    counts = np.array([n // 2 - 1, n // 4, n // 4, 1], dtype=float)
    return counts / counts.sum(), counts.astype(int)


def run_scaling_case(n, max_iter=3000, tol=1e-8):
    q, counts = proportions_for_n(n)
    psi0 = np.sqrt(q).astype(complex)
    frame_states = compact_frame_states(psi0)
    bmat = frame_matrix(frame_states)
    pinv = np.linalg.pinv(bmat, rcond=1e-10)
    singular_values = np.linalg.svd(bmat, compute_uv=False)
    state = psi0.copy()
    max_coeff_residual = 0.0
    max_coeff_norm = 0.0

    stop_iter = max_iter
    for iteration in range(max_iter + 1):
        fval, p11, _ = objective(state)
        omega = average_gradient(state)
        grad_norm = np.linalg.norm(omega, "fro")
        if 1.0 - p11 < tol or grad_norm < 1e-10:
            stop_iter = iteration
            break
        coeffs = pinv @ mat_to_realvec(omega)
        max_coeff_residual = max(max_coeff_residual, np.linalg.norm(bmat @ coeffs - mat_to_realvec(omega)))
        max_coeff_norm = max(max_coeff_norm, np.linalg.norm(coeffs))
        step, _ = line_search(state, frame_states, coeffs, fval, max_step=LINE_SEARCH_MAX_STEP)
        if step == 0.0:
            stop_iter = iteration
            break
        state = apply_frame_retraction(state, frame_states, coeffs, step)

    final_f, final_p11, _ = objective(state)
    final_grad = np.linalg.norm(average_gradient(state), "fro")
    per_iter_gate_units = len(G_SET) * 2 * (2 * 5 + 1)
    nonzero = singular_values[singular_values > 1e-12]
    return {
        "N": int(n),
        "sqrtN": float(np.sqrt(n)),
        "counts": counts,
        "iters": int(stop_iter),
        "relative_depth": int(stop_iter * per_iter_gate_units),
        "final_f": final_f,
        "final_p11": final_p11,
        "final_grad": final_grad,
        "coeff_residual": max_coeff_residual,
        "max_coeff_norm": max_coeff_norm,
        "frame_cond": float(nonzero[0] / nonzero[-1]),
    }


def fit_scaling(results):
    sqrt_n = np.array([r["sqrtN"] for r in results])
    iters = np.array([r["iters"] for r in results], dtype=float)
    slope, intercept = np.linalg.lstsq(
        np.column_stack([sqrt_n, np.ones_like(sqrt_n)]), iters, rcond=None
    )[0]
    predicted = slope * sqrt_n + intercept
    r2 = 1.0 - np.sum((iters - predicted) ** 2) / np.sum((iters - iters.mean()) ** 2)
    log_slope, log_intercept = np.polyfit(
        np.log(np.array([r["N"] for r in results], dtype=float)), np.log(iters), 1
    )
    return {
        "slope": float(slope),
        "intercept": float(intercept),
        "r2": float(r2),
        "log_slope": float(log_slope),
        "log_intercept": float(log_intercept),
    }


def plot_scaling(results, fit):
    sqrt_n = np.array([r["sqrtN"] for r in results])
    nvals = np.array([r["N"] for r in results], dtype=float)
    iters = np.array([r["iters"] for r in results], dtype=float)
    fit_line = fit["slope"] * sqrt_n + fit["intercept"]
    log_fit_line = np.exp(fit["log_intercept"]) * nvals ** fit["log_slope"]

    plt.rcParams.update({
        "font.size": 10,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "lines.linewidth": 1.8,
    })
    fig, axes = plt.subplots(1, 2, figsize=(10.2, 4.1))

    axes[0].plot(sqrt_n, iters, "o", label="measured iterations")
    axes[0].plot(
        sqrt_n,
        fit_line,
        "--",
        label=rf"$K\approx {fit['slope']:.2f}\sqrt{{N}}{fit['intercept']:+.2f}$",
    )
    axes[0].set_xlabel(r"$\sqrt{N}$")
    axes[0].set_ylabel("iterations to success")
    axes[0].set_title(r"Iteration count vs $\sqrt{N}$")
    axes[0].legend(fontsize=8)
    axes[0].text(
        0.04,
        0.92,
        rf"$R^2={fit['r2']:.3f}$",
        transform=axes[0].transAxes,
        ha="left",
        va="top",
    )

    axes[1].loglog(nvals, iters, "o", label="measured iterations")
    axes[1].loglog(
        nvals,
        log_fit_line,
        "--",
        label=rf"log-log slope $={fit['log_slope']:.3f}$",
    )
    axes[1].set_xlabel(r"$N$")
    axes[1].set_ylabel("iterations to success")
    axes[1].set_title("Log-log scaling check")
    axes[1].legend(fontsize=8)

    fig.tight_layout()
    path = OUT_DIR / "two_oracle_compact_frame_sqrtN_scaling.pdf"
    fig.savefig(path, bbox_inches="tight")
    plt.close(fig)
    return path


def main():
    print("Compact deterministic frame condition checks")
    cases = {
        "balanced": [0.25, 0.25, 0.25, 0.25],
        "note_q": [0.21, 0.27, 0.19, 0.33],
        "skew1": [0.01, 0.21, 0.33, 0.45],
        "skew2": [1e-4, 0.1999, 0.3, 0.5],
        "tiny_intersection": [0.45, 0.3, 0.2499, 1e-4],
    }
    print("case rank rank_aug max_residual min_sv cond max_coeff_norm")
    for name, probs in cases.items():
        rank, rank_aug, residual, min_sv, cond, coeff_norm = frame_condition_metrics(probs)
        print(
            f"{name:18s} {rank:4d} {rank_aug:8d} {residual:.3e} "
            f"{min_sv:.3e} {cond:.3e} {coeff_norm:.3e}"
        )

    rng = np.random.default_rng(20260530)
    worst_residual = 0.0
    min_sv = np.inf
    max_cond = 0.0
    failures = 0
    for _ in range(200):
        probs = rng.dirichlet(np.ones(4))
        rank, rank_aug, residual, sv, cond, _ = frame_condition_metrics(probs)
        worst_residual = max(worst_residual, residual)
        min_sv = min(min_sv, sv)
        max_cond = max(max_cond, cond)
        if not (rank == 14 and rank_aug == 14 and residual < 1e-9):
            failures += 1
    print(
        f"random200 failures={failures} worst_residual={worst_residual:.3e} "
        f"min_sv={min_sv:.3e} max_cond={max_cond:.3e}"
    )

    print("\nRGA with the compact deterministic frame")
    print("seed iters init_f init_p11 final_f final_p11 final_grad coeff_res max_coeff_norm")
    results = [run_rga(seed) for seed in range(100, 116)]
    for r in results:
        print(
            f"{r['seed']:4d} {r['iters']:5d} {r['init_f']:.6f} {r['init_p11']:.6f} "
            f"{r['final_f']:.10f} {r['final_p11']:.10f} {r['final_grad']:.2e} "
            f"{r['coeff_residual']:.1e} {r['max_coeff_norm']:.2e}"
        )
    successes = sum(1 for r in results if 1.0 - r["final_p11"] < 1e-8)
    print(f"success {successes}/{len(results)} max_iter {max(r['iters'] for r in results)}")

    p_conv, histories = plot_convergence()
    print(f"\nconvergence_plot {p_conv}")

    p_cmp, comparison = plot_classical_full_comparison()
    print(f"classical_full_plot {p_cmp}")
    print(
        "classical_full_max_gaps "
        f"state={max(comparison['state_gap']):.3e} "
        f"f={max(comparison['f_gap']):.3e} "
        f"p11={max(comparison['p11_gap']):.3e} "
        f"coeff={max(comparison['coeff_gap']):.3e}"
    )

    ns = np.array([64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], dtype=int)
    scaling_results = [run_scaling_case(int(n)) for n in ns]
    fit = fit_scaling(scaling_results)
    print("\nCompact deterministic frame sqrtN scaling")
    print("N sqrtN counts                 iters final_p11 final_grad coeff_res max_coeff_norm frame_cond rel_depth")
    for r in scaling_results:
        counts = "[" + ",".join(str(int(x)) for x in r["counts"]) + "]"
        print(
            f"{r['N']:6d} {r['sqrtN']:8.3f} {counts:22s} {r['iters']:5d} "
            f"{r['final_p11']:.10f} {r['final_grad']:.2e} "
            f"{r['coeff_residual']:.1e} {r['max_coeff_norm']:.2e} "
            f"{r['frame_cond']:.2e} {r['relative_depth']:8d}"
        )
    print(
        "linear_fit "
        f"iters = {fit['slope']:.6f} * sqrt(N) {fit['intercept']:+.6f}, "
        f"R2 = {fit['r2']:.6f}"
    )
    print(f"loglog_slope {fit['log_slope']:.6f}")
    p_scaling = plot_scaling(scaling_results, fit)
    print(f"sqrtN_plot {p_scaling}")


if __name__ == "__main__":
    main()
