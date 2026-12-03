"""Typeset bilingual preprints in the author's established Latin Modern series layout.

Requirements: Pandoc 3, XeLaTeX (with standard packages in series_en/es.tex),
Latin Modern, and Python 3. A PNG figure can have a print-quality PDF sibling.
The title, byline, contact details and publication metadata come from the Markdown.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
LAYOUT = ROOT / "layout" if (ROOT / "layout").is_dir() else ROOT


def read_pandoc(source):
    proc = subprocess.run(
        [os.environ.get("PANDOC", "pandoc"), "-f", "markdown+raw_html+tex_math_dollars-smart",
         "-t", "json"], input=source, encoding="utf-8",
        check=True, capture_output=True,
    )
    return json.loads(proc.stdout)


def tex(document, folder):
    proc = subprocess.run(
        [os.environ.get("PANDOC", "pandoc"), "-f", "json", "-t", "latex",
         "--wrap=none", "--no-highlight"], input=json.dumps(document), encoding="utf-8",
        check=True, capture_output=True, cwd=folder,
    )
    return proc.stdout.strip()


def figure_paths(node, source_parent, files):
    if isinstance(node, list):
        for item in node:
            figure_paths(item, source_parent, files)
    elif isinstance(node, dict):
        if node.get("t") == "Image":
            attr, caption, link = node["c"]
            relative = Path(link[0])
            if relative.is_absolute() or ".." in relative.parts:
                raise ValueError(f"Figures must be relative to the manuscript directory: {relative}")
            vector = relative.with_suffix(".pdf")
            if (source_parent / vector).is_file():
                relative = vector
            if not (source_parent / relative).is_file():
                raise FileNotFoundError(source_parent / relative)
            files.add(relative)
            link[0] = relative.as_posix()
            if not any(k == "width" for k, v in attr[2]):
                attr[2].append(["width", "84%"])
        for val in node.values():
            figure_paths(val, source_parent, files)


def restore_table_widths(latex):
    def replace(match):
        spec = match[1]
        count = len(spec)
        if count < 2:
            return match[0]
        sizes = {2: [.57,.43], 3: [.24,.36,.40], 4: [.23,.24,.24,.29]}
        widths = sizes.get(count, [1/count]*count)
        cols = "".join(r">{\raggedright\arraybackslash}p{" + str(round(w,6))
                       + r"\dimexpr(\linewidth-" + str(2*count-2) + r"\tabcolsep)\relax}" for w in widths)
        return r"\begin{longtable}[]{@{}" + cols + r"@{}}"
    return re.sub(r"\\begin\{longtable\}\[\]\{@\{\}([lcr]+)@\{\}\}", replace, latex)


def make_tex(source):
    folder = source.parent
    raw = source.read_text(encoding="utf-8").strip()
    first, body = re.split(r"(?m)(?=^## (?:Abstract|Resumen)\s*$)", raw, maxsplit=1)
    lang = "es" if body.startswith("## Resumen") else "en"
    groups = re.split(r"\n\s*\n",first.strip())
    lines = [line.strip() for line in first.splitlines() if line.strip()]
    if not lines[0].startswith("# "):
        raise ValueError("Expected a Markdown title starting with '# '.")
    title = lines.pop(0)[2:]
    name = lines.pop(0).strip("* ")
    if len(groups) >= 3:
        author = [line.strip() for line in groups[1].splitlines()[1:] if line.strip()]
        meta = [line.strip() for block in groups[2:] for line in block.splitlines() if line.strip()]
    else:
        author, meta = [], []
        for line in lines:
            if re.search(r"(?i)^\**(?:preprint|prepublicación|versión|version|edición|edition|manuscript|borrador|author review draft|draft)",line) or meta:
                meta.append(line)
            else:
                author.append(line)
    if not meta:
        raise ValueError("Expected an edition line beginning with Preprint, Version or Edition.")
    convert = lambda line: tex(read_pandoc(line), folder)
    document = read_pandoc(body)
    figs = set()
    figure_paths(document, folder, figs)
    content = tex(document, folder)
    content = restore_table_widths(content)
    content = content.replace(r"\texttt{review\_neighborhood\_cycle\_obstruction} &",
                              r"\path{review_neighborhood_cycle_obstruction} &")
    content = content.replace(r"\begin{figure}",r"\begin{figure}[H]")
    content = content.replace(r",height=\textheight]", "]")
    content = re.sub(r"\\caption\{(?:Figure|Figura)\s+\d+[\.:]\s+",r"\\caption{",content)
    preamble = (LAYOUT/f"series_{lang}.tex").read_text(encoding="utf-8")
    if lang == "es":
        preamble = preamble.replace(r"\usepackage[spanish,es-noshorthands,es-tabla]{babel}",
                                     r"\IfFileExists{spanish.ldf}{\usepackage[spanish,es-noshorthands,es-tabla]{babel}}{\usepackage{babel}\babelprovide[main,import]{spanish}}")
    preamble += r"""
\usepackage{unicode-math}
\setmathfont{latinmodern-math.otf}
\setmonofont{DejaVuSansMono.ttf}
\setlength{\headheight}{14pt}
\newcommand{\real}{\mathbb R}
\providecommand{\passthrough}[1]{#1}
\providecommand{\pandocbounded}[1]{#1}
\providecommand{\dospacing}{}
"""
    byline = r"\\\small ".join([convert(name)] + [convert(x) for x in author])
    metadata = [r"\textbf{"+convert(meta[0])+"}"] + [convert(x) for x in meta[1:]]
    front = "\n".join([r"\hypersetup{pdfauthor={" + convert(name) + "},pdftitle={" + convert(title)
                       + "},pdflang={" + ("en-US" if lang=="en" else "es-CL")
                       + "},colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue}",
                       r"\title{" + convert(title) + "}\n" + r"\author{" + byline + "}",
                       r"\date{}\begin{document}\raggedbottom\maketitle",
                       r"\begin{center}" + (r"\\"+"\n").join(metadata) + r"\end{center}"])
    return preamble + front + "\n" + content + "\n" + r"\end{document}" + "\n", figs


def build(source):
    source = source.resolve()
    code, figures = make_tex(source)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for fig in figures:
            (work/fig).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source.parent/fig, work/fig)
        texname = source.with_suffix(".tex").name
        (work/texname).write_text(code,encoding="utf-8")
        env = dict(os.environ)
        env.setdefault("SOURCE_DATE_EPOCH", "1796299200")
        env.update(FORCE_SOURCE_DATE="1", TZ="UTC")
        for _ in range(2):
            run = subprocess.run([env.get("XELATEX","xelatex"), "-interaction=nonstopmode",
                                  "-halt-on-error", "-file-line-error", texname],cwd=work,env=env,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
            if run.returncode:
                raise RuntimeError(run.stdout[-4000:])
        log=(work/source.with_suffix(".log").name).read_text(encoding="utf-8",errors="replace")
        issues = [s for s in log.splitlines() if "Missing character:" in s or "undefined references" in s or "undefined citations" in s]
        if issues:
            raise RuntimeError("\n".join(issues[:30]))
        source.with_suffix(".tex").write_text(code,encoding="utf-8")
        shutil.copyfile(work/source.with_suffix(".pdf").name,source.with_suffix(".pdf"))
        for line in log.splitlines():
            if "Overfull" in line:
                print(source.name, line)
        print(source.with_suffix(".pdf"))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("markdown",nargs="+",type=Path)
    for source in parser.parse_args().markdown:
        build(source)
