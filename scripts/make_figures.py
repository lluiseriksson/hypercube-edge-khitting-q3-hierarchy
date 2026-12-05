"""Generate publication-quality 2-panel figure for Cycle 32:
  (a) Lower Q_3 edge k-hitting hierarchy c_e^(k)(Q_3) for 1 <= k <= 6
      (distinguishing prior companion bounds k=1,2 [dashed] from this work k=3,4,5 [solid],
       and exact c_e^(6)(Q_3) = 1/2).
  (b) Explicit all-n finite-dimension envelopes for k=3 (<3/4 for n>=35), k=4 (<2/3 for n>=64),
      k=5 (<7/12 for n>=38), and Q_3 \\ P_3 (<3/4 for n>=145), with labeled thresholds.
"""

import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4), dpi=220)
    plt.rcParams.update({"font.size": 9.5, "axes.labelsize": 10, "axes.titlesize": 10.5})

    # --- Panel (a): Lower Q_3 edge k-hitting hierarchy (1 <= k <= 6) ---
    ks = np.arange(1, 7)
    # k=1: C28 > 0.1602, k=2: C29 > 0.2329, k=3..5: this work, k=6: 1/2 exact
    lbs = [0.1602, 1490841 / 6400000, 77060223 / 256000000, 1532271 / 4000000, 702872917 / 1536000000, 0.5]
    ubs = [0.25, 1.0 / 3.0, 1.0 / 3.0, 0.5, 0.5, 0.5]
    triv = ks / 12.0

    ax1.plot(ks, triv, color="#888888", ls=":", lw=1.4, marker="x", ms=5, label=r"Trivial $Q_3$-averaging ($k/12$)")
    for i, k in enumerate(ks):
        if ubs[i] > lbs[i] + 1e-9:
            is_prior = k in (1, 2)
            bar_col = "#ff7f0e" if is_prior else "#1f77b4"
            lb_col = "#d95f02" if is_prior else "#d62728"
            ls_lb = "--" if is_prior else "-"
            ax1.bar(k, ubs[i] - lbs[i], bottom=lbs[i], width=0.44, color=bar_col, alpha=0.22,
                    edgecolor=bar_col, lw=1.1, ls="--" if is_prior else "-")
            ax1.plot([k - 0.24, k + 0.24], [lbs[i], lbs[i]], color=lb_col, lw=2.3, ls=ls_lb)
            ax1.plot([k - 0.24, k + 0.24], [ubs[i], ubs[i]], color="#2ca02c", lw=2.0)
        else:
            ax1.scatter([k], [lbs[i]], color="#d62728", s=72, zorder=6, edgecolor="#111111", lw=0.9)

    ax1.plot([], [], color="#d62728", lw=2.4, label=r"This work: certified LB on $c_e^{(k)}(Q_3)$ ($3\leq k\leq 5$)")
    ax1.plot([], [], color="#d95f02", lw=2.2, ls="--", label=r"Prior companion LB ($k=1,2$)")
    ax1.plot([], [], color="#2ca02c", lw=2.0, label=r"Coloring/layer UB ($1/4, 1/3, 1/2$)")
    ax1.scatter([], [], color="#d62728", s=55, edgecolor="#111111", lw=0.9, label=r"Exact parity value ($c_e^{(6)}(Q_3)=1/2$)")

    ax1.axhline(0.25, color="#ff7f0e", ls="--", lw=1.0, alpha=0.75)
    ax1.axhline(1.0 / 3.0, color="#9467bd", ls="--", lw=1.0, alpha=0.75)
    ax1.annotate(r"Strict jumps:" + "\n" + r"$c_e^{(1)}\leq 1/4 < 3/10 < c_e^{(3)}$" + "\n" + r"$c_e^{(3)}\leq 1/3 < 38/100 < c_e^{(4)}$",
                 xy=(3.0, 0.3010), xytext=(1.12, 0.385),
                 arrowprops=dict(arrowstyle="->", color="#b01010", lw=1.05), fontsize=7.6, fontweight="bold",
                 color="#900c0c", bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#d62728", alpha=0.93))
    ax1.set_xticks(ks)
    ax1.set_xticklabels([f"$k={k}$" for k in ks])
    ax1.set_ylim(0.05, 0.56)
    ax1.set_ylabel(r"Edge $k$-hitting density $c_e^{(k)}(Q_3)$")
    ax1.set_title(r"(a) Lower $Q_3$ Edge $k$-Hitting Hierarchy ($1 \leq k \leq 6$)")
    ax1.legend(loc="lower right", fontsize=7.0, framealpha=0.93)
    ax1.grid(axis="y", ls=":", alpha=0.35)

    # --- Panel (b): Explicit all-n finite-dimension envelopes ---
    ns = np.unique(np.concatenate([np.arange(14, 180, 1), np.geomspace(180, 10000, 250).astype(int)]))
    def env_curve(lim, c1, c2, c3, c4):
        return lim + c1 / (ns - 1.0) + c2 / (ns - 2.0) + c3 / (ns - 3.0) + c4 / ((ns - 2.0) * (ns - 3.0))

    e_adj = env_curve(23356387 / 32000000, 1 / 640000, 18237333 / 8000000, 2294103 / 4000000, 313209 / 8000000)
    e_k3 = env_curve(178939777 / 256000000, 567009 / 16000000, 19113107 / 16000000, 1262633 / 3200000, 153567 / 4000000)
    e_k4 = env_curve(2467729 / 4000000, 0.0, 1074313 / 400000, 5508409 / 16000000, 0.0)
    e_k5 = env_curve(833127083 / 1536000000, 0.0, 4125693 / 3200000, 1419333 / 8000000, 0.0)

    ax2.plot(ns, e_adj, color="#ff7f0e", lw=2.0, label=r"$Q_3 \setminus P_3$ ($<3/4$ for $n\geq 145$)")
    ax2.plot(ns, e_k3, color="#1f77b4", lw=1.9, ls="-.", label=r"$3$-hitting ($<3/4$ for $n\geq 35$)")
    ax2.plot(ns, e_k4, color="#d62728", lw=2.0, label=r"$4$-hitting ($<2/3$ for $n\geq 64$)")
    ax2.plot(ns, e_k5, color="#2ca02c", lw=1.9, ls="--", label=r"$5$-hitting ($<7/12$ for $n\geq 38$)")

    ax2.axhline(0.75, color="#666666", ls="--", lw=1.0, alpha=0.8)
    ax2.axhline(2.0 / 3.0, color="#9467bd", ls=":", lw=1.1, alpha=0.85)
    ax2.axhline(7.0 / 12.0, color="#2ca02c", ls=":", lw=1.1, alpha=0.8)
    ax2.text(16, 0.754, r"$3/4$", fontsize=7.8, color="#555555")
    ax2.text(9000, 2.0 / 3.0 + 0.005, r"$2/3$", fontsize=7.8, color="#6b3fa0", ha="right")
    ax2.text(9000, 7.0 / 12.0 + 0.005, r"$7/12$", fontsize=7.8, color="#1f7a1f", ha="right")

    for px, py, txt, off in [
        (35, 0.75, r"$n=35$", (-34, -18)),
        (145, 0.75, r"$n=145$", (10, 12)),
        (64, 2.0 / 3.0, r"$n=64$", (10, 12)),
        (38, 7.0 / 12.0, r"$n=38$", (-34, -18)),
    ]:
        ax2.scatter([px], [py], color="#111111", s=22, zorder=5)
        ax2.annotate(txt, (px, py), xytext=off, textcoords="offset points", fontsize=7.8,
                     arrowprops=dict(arrowstyle="->", lw=0.7, color="#333333"))

    ax2.set_xscale("log")
    ax2.set_xlim(15, 10000)
    ax2.set_ylim(0.52, 0.88)
    ax2.set_xlabel(r"Hypercube dimension $n$ (log scale)")
    ax2.set_ylabel(r"Certified upper bound on $\mathrm{ex}_e(Q_n, \mathcal{F})/e(Q_n)$")
    ax2.set_title(r"(b) Explicit All-$n$ Finite-Dimension Envelopes")
    ax2.legend(loc="upper right", fontsize=7.2, framealpha=0.93)
    ax2.grid(True, which="both", ls=":", alpha=0.32)

    fig.tight_layout()
    out_dir = root / "paper" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_dir / "q3_edge_khitting_hierarchy.pdf", bbox_inches="tight")
    fig.savefig(out_dir / "q3_edge_khitting_hierarchy.png", bbox_inches="tight", dpi=200)
    print("Saved q3_edge_khitting_hierarchy.pdf/.png successfully!")


if __name__ == "__main__":
    main()
