"""Draw the two-vertex blowup of C5 and the quotient used in Proposition 2.3."""
import argparse
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch

mpl.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "pdf.fonttype": 42})
fig, ax = plt.subplots(figsize=(6.1, 2.15))
ax.set_aspect("equal")
ax.axis("off")
ink, edge, accent = "#26323c", "#586876", "#155880"
centers = np.array([(np.cos(t), np.sin(t)) for t in np.pi/2 - 2*np.pi*np.arange(5)/5])
left = centers + [-1.78, 0]
right = centers * .83 + [1.75, 0]
# Radial pairs separate all four edges between adjacent fibers.
twins = np.array([[v + .13*c, v - .13*c] for v,c in zip(left, centers)])
for i in range(5):
    j = (i + 1) % 5
    for u in twins[i]:
        for v in twins[j]:
            ax.plot([u[0],v[0]], [u[1],v[1]], lw=.82, color=edge, zorder=1)
    ax.plot([right[i,0],right[j,0]], [right[i,1],right[j,1]], color=edge, lw=1.2)
for i, (pair, v) in enumerate(zip(twins, right)):
    for u in pair:
        ax.add_patch(Circle(u, .042, facecolor=accent if i==0 else "white",
                            edgecolor=accent if i==0 else ink, lw=1.0, zorder=3))
    ax.add_patch(Circle(v, .055, facecolor=accent if i==0 else "white", edgecolor=ink, lw=1.1, zorder=3))
    if i==0:
        for u, label in zip(pair, ["$x$", "$y$"]):
            ax.text(u[0]+.11,u[1]+.005,label,fontsize=11,va="center")
        ax.text(v[0]+.14,v[1]+.01,"$0$",fontsize=11,va="center")
    else:
        t = v + .16*centers[i]
        ax.text(*t, str(i), fontsize=9, ha="center",va="center")
ax.add_patch(FancyArrowPatch((-.41,.05),(.46,.05),arrowstyle="-|>",mutation_scale=9,color=ink,lw=.9))
ax.text(.025,.16,r"$\pi$",ha="center",va="bottom",fontsize=12)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lang", choices=("en", "es"), default="en")
language = parser.parse_args().lang
labels = {"en": ("Two vertices per fiber", r"Base cycle $C_5$"),
          "es": ("Dos vértices por fibra", r"Ciclo de base $C_5$")}
fiber_label, cycle_label = labels[language]
ax.text(-1.78,-1.15,fiber_label,ha="center",va="top",fontsize=9.5)
ax.text(1.75,-1.15,cycle_label,ha="center",va="top",fontsize=9.5)
ax.set(xlim=(-3.05,2.94),ylim=(-1.46,1.35))
fig.subplots_adjust(left=.01,right=.99,top=.99,bottom=.01)
dest = Path(__file__).resolve().parent
suffix = "-es" if language == "es" else ""
fig.savefig(dest/f"fig-odd-cycle{suffix}.pdf",bbox_inches="tight",pad_inches=.015,metadata={"CreationDate":None,"ModDate":None})
fig.savefig(dest/f"fig-odd-cycle{suffix}.png",bbox_inches="tight",pad_inches=.015,dpi=240)
