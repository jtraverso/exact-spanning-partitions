"""Illustrate sheet exchange in the bipartite double covers of C3 and C4."""
import argparse
from math import cos, radians, sin
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

OUTPUT = Path(__file__).resolve().parent
plt.rcParams.update({
    "font.family": "DejaVu Serif",
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "savefig.facecolor": "white",
})


def radial_polygon(center, radius, angles):
    cx, cy = center
    return [
        (cx + radius * cos(radians(angle)), cy + radius * sin(radians(angle)))
        for angle in angles
    ]


def draw_polygon(ax, vertices, center, radius, angles, base=False):
    points = radial_polygon(center, radius, angles)
    xs, ys = zip(*(points + points[:1]))
    ax.plot(xs, ys, color="0.16", linewidth=1.25, solid_capstyle="round", zorder=1)
    for vertex, (x, y), angle in zip(vertices, points, angles):
        fill = "white" if base or vertex[1] == 0 else "0.12"
        ax.plot(x, y, "o", markersize=4.8, markerfacecolor=fill,
                markeredgecolor="0.12", markeredgewidth=1.0, zorder=3)
        label = str(vertex) if base else rf"{vertex[0]}_{{{vertex[1]}}}"
        dx, dy = cos(radians(angle)), sin(radians(angle))
        ax.annotate(f"${label}$", (x, y), xytext=(6.3 * dx, 6.3 * dy),
                    textcoords="offset points",
                    ha="center" if abs(dx) < 0.3 else ("left" if dx > 0 else "right"),
                    va="center" if abs(dy) < 0.3 else ("bottom" if dy > 0 else "top"),
                    fontsize=10, zorder=4)


def swap_arrow(ax, start, end, label_y):
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle="<->",
                                 mutation_scale=8, shrinkA=0, shrinkB=0,
                                 linewidth=0.9, linestyle=(0, (3, 2)),
                                 edgecolor="0.32", facecolor="white", zorder=2))
    ax.text((start[0] + end[0]) / 2, label_y, r"$\iota$",
            ha="center", va="bottom", fontsize=12)


def check_cover(n, cycles):
    base_edges = {frozenset((i, (i + 1) % n)) for i in range(n)}
    expected = {
        frozenset(((u, sheet), (v, 1 - sheet)))
        for edge in base_edges for u, v in (tuple(edge),) for sheet in (0, 1)
    }
    drawn = {
        frozenset((vertices[i], vertices[(i + 1) % len(vertices)]))
        for vertices in cycles for i in range(len(vertices))
    }
    assert expected == drawn
    assert {v for vertices in cycles for v in vertices} == {
        (i, sheet) for i in range(n) for sheet in (0, 1)
    }
    component_sets = [set(vertices) for vertices in cycles]
    for i, component in enumerate(component_sets):
        image = {(v, 1 - sheet) for v, sheet in component}
        expected_index = i if len(cycles) == 1 else 1 - i
        assert image == component_sets[expected_index]


def main(language):
    triangle_cover = [(0, 0), (1, 1), (2, 0), (0, 1), (1, 0), (2, 1)]
    square_cover = [[(i, (i + first) % 2) for i in range(4)] for first in (0, 1)]
    check_cover(3, [triangle_cover])
    check_cover(4, square_cover)

    fig = plt.figure(figsize=(6.25, 2.67))
    ax = fig.add_axes([0.01, 0.005, 0.985, 0.99], aspect="equal")
    ax.set_xlim(-0.03, 6.14)
    ax.set_ylim(-0.025, 2.65)
    ax.axis("off")

    x_base = 1.10
    upper_y, lower_y = 1.99, 0.66
    square_angles = [135, 45, -45, -135]
    for n, y, angles in [(3, upper_y, [90, -30, 210]),
                         (4, lower_y, square_angles)]:
        ax.text(0.04, y, rf"$C_{{{n}}}$", ha="left", va="center", fontsize=13)
        draw_polygon(ax, list(range(n)), (x_base, y), 0.32, angles, base=True)
        ax.annotate("", xy=(2.22, y), xytext=(1.76, y),
                    arrowprops={"arrowstyle": "->", "color": "0.28",
                                "lw": 1.0, "mutation_scale": 10})
    label = {"en": "double cover", "es": "recubrimiento doble"}[language]
    ax.text(2.0, upper_y + 0.12, label, ha="center", fontsize=8)

    cx = 4.19
    draw_polygon(ax, triangle_cover, (cx, upper_y), 0.49,
                 [180, 120, 60, 0, -60, -120])
    swap_arrow(ax, (cx - 0.41, upper_y), (cx + 0.41, upper_y), upper_y + 0.035)

    left, right = 3.14, 5.24
    for x, cycle in zip((left, right), square_cover):
        draw_polygon(ax, cycle, (x, lower_y), 0.49, square_angles)
    swap_arrow(ax, (left + 0.62, lower_y), (right - 0.62, lower_y), lower_y + 0.035)

    suffix = "-es" if language == "es" else ""
    for extension, options in [("pdf", {"metadata": {"CreationDate": None}}), ("png", {"dpi": 300})]:
        fig.savefig(OUTPUT / f"fig-cores{suffix}.{extension}", **options)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lang", choices=("en", "es"), default="en")
    main(parser.parse_args().lang)
