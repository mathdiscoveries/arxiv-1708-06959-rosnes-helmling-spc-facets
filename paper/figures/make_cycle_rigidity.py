"""Generate cycle_rigidity.png (prime-field tight cycle & p=11 length-3 vs length-4 caveat)."""

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
AMBER = '#D97706'
SLATE = '#475569'
GRID_COL = '#E2E8F0'


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    data = json.loads((root / 'spc_facets_data.json').read_text())
    m11 = data['m11']

    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.8,
        'xtick.color': '#1E293B',
        'ytick.color': '#1E293B',
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.40, 2.95), dpi=300,
        gridspec_kw={'width_ratios': [1.02, 1.18], 'wspace': 0.28},
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Tight cycle on ZMod 7 for symmetric class m=(0,1,0,1,0,0,0), sigma=3, step a=2 ---
    p = 7
    m = (0, 1, 0, 1, 0, 0, 0)
    t0 = [j + m[j] * p for j in range(p)]  # [0, 8, 2, 10, 4, 5, 6], sigma=3, tmax=10
    # Verify f(2) = t0[2] + t0[5] = 2 + 5 = 7 = p (Case A step a = 2!)
    a = 2
    cycle = [(k * a) % p for k in range(p)]  # [0, 2, 4, 6, 1, 3, 5]
    angles = [np.pi / 2 - 2 * np.pi * k / p for k in range(p)]
    R = 1.0
    coords = {cycle[k]: (R * np.cos(angles[k]), R * np.sin(angles[k])) for k in range(p)}

    ax1.set_xlim(-1.72, 1.72)
    ax1.set_ylim(-1.55, 1.55)
    ax1.set_aspect('equal')
    ax1.axis('off')

    for k in range(p):
        u = cycle[k]
        v = cycle[(k + 1) % p]
        x1, y1 = coords[u]
        x2, y2 = coords[v]
        fwd = (t0[u] + t0[a] == t0[v])
        col = TEAL if fwd else AMBER
        rad = 0.14
        if fwd:
            ax1.annotate('', xy=(x2, y2), xytext=(x1, y1),
                         arrowprops=dict(arrowstyle='-|>', color=col, lw=1.6,
                                         shrinkA=14, shrinkB=14,
                                         connectionstyle=f'arc3,rad={rad}'))
        else:
            ax1.annotate('', xy=(x1, y1), xytext=(x2, y2),
                         arrowprops=dict(arrowstyle='-|>', color=col, lw=1.6,
                                         shrinkA=14, shrinkB=14,
                                         connectionstyle=f'arc3,rad={-rad}'))

    for x_res in range(p):
        cx, cy = coords[x_res]
        fc = NAVY if x_res == 3 else 'white'
        tc = 'white' if x_res == 3 else NAVY
        ax1.scatter([cx], [cy], s=420, facecolor=fc, edgecolor=NAVY, linewidths=1.3, zorder=4)
        ax1.text(cx, cy + 0.03, f'{x_res}', ha='center', va='center',
                 fontsize=7.3, fontweight='bold', color=tc, zorder=5)
        # External weight label t0(x) with radial alignment so side labels clear circles cleanly
        ang = np.arctan2(cy, cx)
        rad_lbl = 1.42 if cy < -0.5 else (1.28 if abs(cx) > 0.35 else 1.38)
        lx, ly = rad_lbl * np.cos(ang), rad_lbl * np.sin(ang)
        ha_lbl = 'left' if cx > 0.35 else ('right' if cx < -0.35 else 'center')
        ax1.text(lx, ly, f'$t_0={t0[x_res]}$', ha=ha_lbl, va='center',
                 fontsize=6.0, color=SLATE, fontweight='bold')

    ax1.text(0.0, 0.09, 'Step $a = 2$\n$f(2)=7=p$', ha='center', va='center',
             fontsize=6.5, fontweight='bold', color=NAVY)
    ax1.text(0.0, -0.22, 'Teal: $+a$ tight\nAmber: $-a$ tight', ha='center', va='center',
             fontsize=5.8, color=SLATE)
    ax1.set_title(r'A. Single tight cycle on $\mathbb{Z}/7\mathbb{Z}$ ($m=0101000$)',
                  fontsize=7.6, fontweight='bold', color=NAVY, pad=4)

    # --- Panel B: p = 11 caveat mask m11: non-symmetric weights & missing reflection ---
    p11 = 11
    t0_11 = m11['t0']
    js = np.arange(p11)
    bar_cols = []
    for j in range(p11):
        partner = (4 - j) % p11
        if t0_11[j] + t0_11[partner] == 15:
            bar_cols.append(TEAL)
        else:
            bar_cols.append(CRIMSON)

    ax2.bar(js, t0_11, width=0.62, color=bar_cols, zorder=3)
    ax2.axhline(15, color=NAVY, ls='--', lw=0.9, zorder=2)
    for j, val in enumerate(t0_11):
        if j == 3:
            ax2.text(j, val - 0.9, str(val), ha='center', va='top', fontsize=6.2,
                     fontweight='bold', color='white', zorder=5)
        else:
            ax2.text(j, val + 0.35, str(val), ha='center', va='bottom', fontsize=6.1,
                     fontweight='bold', color=bar_cols[j])

    ax2.annotate(r'Peak $t_0(4)=15$', xy=(4.36, 15.05), xytext=(6.2, 16.3),
                 fontsize=6.2, fontweight='bold', color=NAVY,
                 arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.75, shrinkB=2))
    ax2.annotate('Unmatched $j=2$:\n$15-t_0(2)=13$\n$\\notin \\mathrm{im}(t_0)$',
                 xy=(1.88, 3.35), xytext=(-0.55, 11.6),
                 fontsize=5.8, fontweight='bold', color=CRIMSON,
                 bbox=dict(boxstyle='round,pad=0.18', facecolor='white',
                           edgecolor='none'),
                 arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=0.75, shrinkB=2),
                 zorder=6)
    ax2.text(7.55, 13.0,
             'At $d=3$: valid & rank 29/29\nAt $d=4$: $(10,10,10,3)$ has $\\Delta=+11$',
             ha='center', va='center', fontsize=5.6, color=CRIMSON, fontweight='bold',
             bbox=dict(boxstyle='round,pad=0.24', facecolor='#FEF2F2', edgecolor=CRIMSON, lw=0.7))

    ax2.set_xticks(js)
    ax2.set_xlim(-0.75, 10.65)
    ax2.set_ylim(0, 18.9)
    ax2.set_yticks([0, 5, 10, 15])
    ax2.tick_params(labelsize=6.7)
    ax2.set_xlabel(r'Residue $j \in \mathbb{Z}/11\mathbb{Z}$', fontsize=7.3, labelpad=2)
    ax2.set_ylabel(r'Base weight $t^m_{0,j}$', fontsize=7.3, labelpad=2)
    ax2.set_title(r'B. Non-symmetric $m_{11}$ ($p=11$): why all $d^\prime \geq 3$ matters',
                  fontsize=7.6, fontweight='bold', color=NAVY, pad=6)
    ax2.grid(axis='y', color=GRID_COL, lw=0.6, zorder=0)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.subplots_adjust(left=0.04, right=0.985, top=0.86, bottom=0.16)
    out = Path(__file__).resolve().parent / 'cycle_rigidity.png'
    fig.savefig(out, dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    main()
