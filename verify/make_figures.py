"""
Generate publication-quality vector figures for paper/main.tex using exact rational data
read directly from certificates/retract_certificates.json.
"""

from fractions import Fraction
import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Ellipse

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = REPO_ROOT / "certificates" / "retract_certificates.json"
PAPER_DIR = REPO_ROOT / "paper"
PAPER_DIR.mkdir(parents=True, exist_ok=True)


def make_fig_sandwich():
    fig, ax = plt.subplots(figsize=(9.2, 3.6))
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 4.2)
    ax.axis("off")

    def box(x, y, w, h, title, sub, fc="#eef4fb", ec="#24527a"):
        p = FancyBboxPatch(
            (x, y), w, h,
            boxstyle="round,pad=0.08,rounding_size=0.14",
            facecolor=fc, edgecolor=ec, linewidth=1.4
        )
        ax.add_patch(p)
        ax.text(x + w / 2, y + h * 0.64, title, ha="center", va="center",
                fontsize=11, fontweight="bold", color="#10253a")
        ax.text(x + w / 2, y + h * 0.28, sub, ha="center", va="center",
                fontsize=8.6, color="#2b3f52")

    # Top row: S_W -> S -> R -> S -> S_W
    box(0.25, 2.55, 1.85, 1.1, r"$S_W$", r"$K[x_i : i \in W]$", "#eef4fb", "#24527a")
    box(3.95, 2.55, 2.05, 1.1, r"$S$", r"$K[x_1,\dots,x_n]$", "#f7f7f7", "#555555")
    box(7.85, 2.55, 1.85, 1.1, r"$R$", r"$K[y_1,\dots,y_m]$", "#eef8f0", "#216143")

    # Bottom box: ideal sandwich collapse
    box(1.15, 0.25, 7.65, 1.25,
        r"Ideal Sandwich Collapse for Every $W \in \mathcal{P}(P)$",
        r"$\psi_W(I_W) = \beta_W(\alpha_W(I_W)) \;\subseteq\; \beta_W(J) = \pi_W(\tilde{\theta}(J)) \;\subseteq\; \pi_W(I) = I_W$"
        + "\n"
        + r"Degree-wise $\dim_k(S_W)_d < \infty$ (or Noetherian ACC) $\;\Longrightarrow\;$ $\psi_W(I_W) = \beta_W(J) = I_W$ and $\phi(I_W S) = J$",
        "#fdf6ec", "#8c5319")

    # Arrows top row
    ax.annotate("", xy=(3.92, 3.25), xytext=(2.15, 3.25),
                arrowprops=dict(arrowstyle="->", lw=1.4, color="#24527a"))
    ax.text(3.04, 3.45, r"$\iota_W$ (inclusion)", ha="center", va="bottom", fontsize=9, color="#24527a")

    ax.annotate("", xy=(2.15, 2.90), xytext=(3.92, 2.90),
                arrowprops=dict(arrowstyle="->", lw=1.4, color="#8c5319", ls="--"))
    ax.text(3.04, 2.74, r"$\pi_W$ ($\pi_W(I)=I_W$)", ha="center", va="top", fontsize=8.8, color="#8c5319")

    ax.annotate("", xy=(7.82, 3.25), xytext=(6.05, 3.25),
                arrowprops=dict(arrowstyle="->", lw=1.4, color="#216143"))
    ax.text(6.94, 3.45, r"$\phi$ (matrix $V$)", ha="center", va="bottom", fontsize=9, color="#216143")

    ax.annotate("", xy=(6.05, 2.90), xytext=(7.82, 2.90),
                arrowprops=dict(arrowstyle="->", lw=1.4, color="#216143", ls="--"))
    ax.text(6.94, 2.74, r"$\tilde{\theta}$ (matrix $U$, $VU=I_m$)", ha="center", va="top", fontsize=8.8, color="#216143")

    # Curved iso arrows S_W <-> R
    ax.annotate("", xy=(8.6, 2.50), xytext=(1.35, 2.50),
                arrowprops=dict(arrowstyle="->", lw=1.5, color="#1a4e8a",
                                connectionstyle="arc3,rad=0.17"))
    ax.text(5.0, 1.98,
            r"$\alpha_W = \phi \circ \iota_W \in \mathrm{Iso}(S_W, R)$ ($\det V_{*,W} \in K^\times$)  &  $\beta_W = \pi_W \circ \tilde{\theta} \in \mathrm{Iso}(R, S_W)$ ($\det U_{W,*} \in K^\times$)",
            ha="center", va="center", fontsize=8.4, color="#1a4e8a",
            bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#c7d8ea", lw=0.8))

    plt.tight_layout(pad=0.3)
    out = PAPER_DIR / "fig_sandwich.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig_hierarchy():
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    a5 = [x for x in cert["suite_A"] if x["name"] == "A5_n4m2_Q_dense"][0]
    b2 = [x for x in cert["suite_B"] if x["name"] == "B2_mixed_deg_char0"][0]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8), gridspec_kw={"width_ratios": [1.05, 1.15]})

    # Left panel: Strict hierarchy P(P) < B_m(theta) < I_m(phi)
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 7.2)
    ax1.axis("off")
    ax1.set_title(r"(a) Strict Subset Hierarchy in $\binom{[n]}{m}$", fontsize=10.5, fontweight="bold", pad=6)

    e3 = Ellipse((5.0, 3.5), 9.2, 6.0, facecolor="#f4f6f9", edgecolor="#5b6d82", lw=1.4)
    e2 = Ellipse((4.4, 3.3), 6.8, 4.4, facecolor="#e7f3ec", edgecolor="#2a6f4e", lw=1.4)
    e1 = Ellipse((3.7, 3.1), 4.0, 2.7, facecolor="#dfeaf7", edgecolor="#1e4d7b", lw=1.6)
    ax1.add_patch(e3)
    ax1.add_patch(e2)
    ax1.add_patch(e1)

    ax1.text(3.7, 3.55, r"$\mathcal{P}(P) \neq \emptyset$", ha="center", va="center",
             fontsize=10.5, fontweight="bold", color="#103457")
    ax1.text(3.7, 2.65, r"$\det(P_{W,W}) \in K^\times$" + "\n" + r"(always a base)",
             ha="center", va="center", fontsize=8.3, color="#1e4d7b")

    ax1.text(6.3, 4.15, r"$\mathcal{B}_m(\theta)$", ha="center", va="center",
             fontsize=10.2, fontweight="bold", color="#184d33")
    ax1.text(6.35, 2.55, "Base outside\n" + r"$\mathcal{P}(P)$:" + "\n" + r"Ex. 5.6 ($\{z\}$)" + "\n" + r"$(x_1^2,x_2^2)$ ($\{2\}$)",
             ha="center", va="center", fontsize=7.6, color="#1f5a3d")

    ax1.text(8.15, 5.25, r"$\mathcal{I}_m(\phi)$", ha="center", va="center",
             fontsize=10.2, fontweight="bold", color="#3d4d5e")
    ax1.text(8.25, 3.1, "Col-indep.\nnon-base:\n" + r"$(x_1^2,x_2^3)$" + "\n" + r"$W=\{2\}$",
             ha="center", va="center", fontsize=7.6, color="#445566")

    # Right panel: Exact Cauchy-Binet principal-minor decomposition summing to 1
    subsets = ["[0, 1]", "[0, 2]", "[0, 3]", "[1, 2]", "[1, 3]", "[2, 3]"]
    labels = [r"$\{1,2\}$", r"$\{1,3\}$", r"$\{1,4\}$", r"$\{2,3\}$", r"$\{2,4\}$", r"$\{3,4\}$"]
    vals_a5 = [Fraction(a5["minors"][s]) for s in subsets]
    vals_b2 = [Fraction(b2["principal_minors"][s]) for s in subsets]
    assert sum(vals_a5) == 1 and sum(vals_b2) == 1

    x = list(range(len(subsets)))
    w = 0.36
    bars1 = ax2.bar([i - w / 2 for i in x], [float(v) for v in vals_a5], width=w,
                    color="#2a629a", edgecolor="#153554", lw=0.9, label=r"A5 ($\mathbb{Q}$ dense, $\sum = 1$)")
    bars2 = ax2.bar([i + w / 2 for i in x], [float(v) for v in vals_b2], width=w,
                    color="#d17b28", edgecolor="#7d440e", lw=0.9, label=r"B2 ($\mathbb{Q}$ mixed, $\sum = 1$)")

    for bar, fv in zip(bars1, vals_a5):
        lbl = f"{fv.numerator}/{fv.denominator}" if fv.denominator != 1 else f"{fv.numerator}"
        ax2.text(bar.get_x() + bar.get_width() / 2, bar.get_height() + 0.015, lbl,
                 ha="center", va="bottom", fontsize=7.6, color="#153554")
    for bar, fv in zip(bars2, vals_b2):
        lbl = f"{fv.numerator}/{fv.denominator}" if fv.denominator != 1 else f"{fv.numerator}"
        ax2.text(bar.get_x() + bar.get_width() / 2, bar.get_height() + 0.015, lbl,
                 ha="center", va="bottom", fontsize=7.6, color="#7d440e")

    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=9)
    ax2.set_ylabel(r"Exact principal minor $\det(P_{W,W})$", fontsize=9)
    ax2.set_ylim(0, 0.56)
    ax2.set_title(r"(b) Exact Cauchy-Binet Partitions of Unity ($n=4, m=2$)", fontsize=10.5, fontweight="bold", pad=6)
    ax2.grid(axis="y", linestyle=":", alpha=0.55)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(frameon=True, fontsize=8.2, loc="upper left")

    plt.tight_layout(pad=0.6)
    out = PAPER_DIR / "fig_hierarchy.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


def main():
    make_fig_sandwich()
    make_fig_hierarchy()
    print("FIGURES_ALL_GENERATED")


if __name__ == "__main__":
    main()
