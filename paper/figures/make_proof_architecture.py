"""Generate proof_architecture.png (two-direction proof architecture & Lean trust boundary)."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch


NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
AMBER = '#B45309'
SLATE = '#475569'
CARD_BG = '#F8FAFC'


def draw_card(ax, x, y, w, h, title, body_lines, edge_color, header_bg):
    card = FancyBboxPatch(
        (x, y), w, h,
        boxstyle='round,pad=0.012,rounding_size=0.025',
        facecolor=CARD_BG, edgecolor=edge_color, linewidth=1.2, zorder=2,
    )
    ax.add_patch(card)
    hdr_h = 0.165
    hdr = FancyBboxPatch(
        (x, y + h - hdr_h), w, hdr_h,
        boxstyle='round,pad=0.012,rounding_size=0.025',
        facecolor=header_bg, edgecolor=edge_color, linewidth=1.0, zorder=3,
    )
    ax.add_patch(hdr)
    ax.text(x + w / 2, y + h - hdr_h / 2, title,
            ha='center', va='center', fontsize=7.5, fontweight='bold',
            color='white', zorder=4)
    line_y = y + h - hdr_h - 0.085
    step = (h - hdr_h - 0.08) / max(len(body_lines), 1)
    for line in body_lines:
        ax.text(x + 0.013, line_y, line, ha='left', va='center',
                fontsize=6.6, color='#1E293B', zorder=4)
        line_y -= step


def main() -> None:
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    })

    fig, ax = plt.subplots(figsize=(7.40, 3.30), dpi=300)
    fig.patch.set_facecolor('white')
    ax.set_facecolor('white')
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')

    ax.text(0.50, 0.955,
            'Proof Architecture and Lean 4 Verification Boundary (Rosnes–Helmling Conjecture 1)',
            ha='center', va='center', fontsize=9.0, fontweight='bold', color=NAVY)

    y0, h, w = 0.335, 0.555, 0.212
    xs = [0.016, 0.268, 0.520, 0.772]

    draw_card(
        ax, xs[0], y0, w, h,
        '1. Dual Criterion',
        [
            'Challenge.lean (9 defs)',
            '• normals_criterion',
            '• finrank W = d(p-1)-1',
            '  ⇔ NormalUnique',
            '• p ≥ 3 odd prime',
            '• length d ≥ 3',
        ],
        NAVY, NAVY,
    )

    draw_card(
        ax, xs[1], y0, w, h,
        '2. Forward (⇒)',
        [
            'facet_imp_symmetric',
            '• all-length valid',
            '• non-sym ⇒ strict gap',
            '• concat len (2d-1)',
            '  word contradicts valid',
            '• omits z ≠ 0 in last col',
            '• 2nd dual ⇒ codim ≥ 2',
        ],
        CRIMSON, CRIMSON,
    )

    draw_card(
        ax, xs[2], y0, w, h,
        '3. Reverse (⇐)',
        [
            'cyclic_weights + rigidity',
            '• all-length valid',
            '• sum f(a) = p·t₀(σ)',
            '• Case A: ∃a≠0, f(a)=p',
            '• Case B: ∀x≠0, f(x)=2p',
            '• prime cycle +a spans',
            '  ZMod p ⇒ uniq. normal',
        ],
        TEAL, TEAL,
    )

    draw_card(
        ax, xs[3], y0, w, h,
        '4. Kernel Theorems',
        [
            '6 of 6 compared:',
            '• facet ⇔ symmetric',
            '• p = 11 example',
            '• validity criterion',
            '• reduced count',
            '• Table III counts',
            '• Case B ⇔ alternating',
            '• 37 Verify / 29 Sanity',
        ],
        '#0F766E', '#0F766E',
    )

    for i in range(3):
        arr = FancyArrowPatch(
            (xs[i] + w + 0.008, y0 + h / 2),
            (xs[i + 1] - 0.008, y0 + h / 2),
            arrowstyle='-|>,head_length=4.5,head_width=2.8',
            color=SLATE, linewidth=1.2, zorder=5,
        )
        ax.add_patch(arr)

    ax.plot([0.02, 0.98], [0.290, 0.290], color='#CBD5E1', lw=0.8)
    ax.text(
        0.50, 0.205,
        'Lean 4.35.0 + Mathlib kernel scope (0 sorry, 0 native_decide, '
        'standard axioms only):\nfacet ↔ symmetric (p ≥ 3, d ≥ 3), '
        'p = 11 counterexample, Table III valid and raw counts.',
        ha='center', va='center', fontsize=7.8, fontweight='bold',
        color=NAVY, linespacing=1.25,
    )
    ax.text(
        0.50, 0.060,
        'Outside Lean (cited bridges and Python checks): Def 12/Thm 2, '
        'Prop 1/Lem 16 polyhedral equivalence,\nProp 4 relabeling '
        '(offset −1), p = 2 binary case, exact rank audits.',
        ha='center', va='center', fontsize=7.6, color=SLATE,
        linespacing=1.25,
    )

    out = Path(__file__).resolve().parent / 'proof_architecture.png'
    fig.savefig(out, dpi=300, bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)


if __name__ == '__main__':
    main()
