#!/usr/bin/env python3
"""Derive self-contained notes from the collected TeX file and typeset them."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
BOOK = ROOT / "sphere-series.tex"
PAPERS = ROOT / "papers"
CASES = {
    "c1920": ("Chow II", "1920", "2", "Chow"),
    "c360": ("Chow III", "360", "16", "Chow"),
    "c16807": ("Chow IV", "16807", "8", "Chow"),
    "c3993": ("Chow V", r"3993\sqrt{33}", "8", "Chow"),
    "g2401": ("Guillera at 1/2401", r"56\sqrt7", "4", "YangZhang"),
    "ag": ("Almkvist and Guillera", r"375/4", "4", "AG"),
    "g80": ("Guillera at -1/80 cubed", r"128\sqrt5", "1", "Guillera"),
}


def sections():
    parts = re.split(r"^%% PART (\w+)\n", BOOK.read_text(encoding="utf-8"), flags=re.M)
    return {k: v.strip().removesuffix(r"\clearpage").rstrip()
            for k, v in zip(parts[1::2], parts[2::2])}


def note(p, key):
    title, const, degree, ref = CASES[key]
    head = re.sub(r"pdftitle=\{[^}]+\}", lambda _: "pdftitle={" + title + " by sphere degree}",
                  p["preamble"])
    head = head.replace("Seven degree calculations", f"Research note / {key}")
    # The standalone papers have their own introduction and reference.
    line = (r"\noindent We evaluate the sum in \cite{" + ref + r"} using a map of degree $"
            + degree + r"$ from $\T^5$ to $S^5$.")
    if key.startswith("c"):
        line = (r"\noindent For formula " + title.split()[1] + r" of Chow~\cite{Chow}, a map of degree $"
                + degree + r"$ gives the sum $" + const + r"/\pi^2$.")
    if key == "g80":
        line = (r"\noindent A map of degree one gives Guillera's formula~\cite{Guillera} "
                r"by a scalar constant term.")
    banner = {"g2401": r"Guillera's eighths series by sphere degree",
              "ag": r"The positive sextic series by sphere degree",
              "g80": r"The negative sextic series by sphere degree"}.get(
                  key, r"A sphere-degree proof of Chow's formula " + title.split()[-1])
    content = [head, r"\displaytitle{" + banner + "}", line]
    if key != "g80":
        content.append(p["common"])
        if key == "ag":
            content.extend([p["suspend"], r"\paragraph{Averaging conventions.} "
                            r"For the application below, the four-angle average $I$ and the "
                            r"normalized five-angle integral $\mathcal A$ of the sphere form satisfy "
                            r"$\mathcal A=3I/32$. Thus the multiplier $1125/16$ on $I$ is "
                            r"equivalently the multiplier $750$ on $\mathcal A$. "
                            r"We write $(a)_n=\prod_{j=0}^{n-1}(a+j)$, with $(a)_0=1$."])
        content.append(r"\clearpage")
    content.append(p[key])
    item = next(i.strip() for i in re.split(r"(?=\\bibitem\{|\\end\{thebibliography\})", p["bib"])
                if i.startswith(r"\bibitem{" + ref + "}"))
    content.extend([r"\paragraph{Exact checks.} The accompanying script \texttt{checks/" + key
                    + r".py} checks the finite algebra in this proof. "
                    r"This is an AI-assisted research draft.",
                    r"\begin{thebibliography}{9}" + "\n" + item + "\n" +
                    r"\end{thebibliography}", p["end"]])
    if key == "ag":
        # The suspension and the source note share the second page.
        content.insert(content.index(r"\clearpage"), content.pop(-2))
    return "\n\n".join(content) + "\n"


def compile_pdf(path):
    with tempfile.TemporaryDirectory() as tmp:
        local = Path(tmp) / path.name
        shutil.copyfile(path, local)
        for _ in range(2):
            run = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                  "-interaction=nonstopmode", "-file-line-error", path.name],
                                 cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = run.stdout.decode("utf-8", errors="replace")
            if run.returncode:
                raise RuntimeError(f"{path.name}\n{log[-2500:]}")
        if re.search(r"undefined references|undefined citations|LaTeX Warning: (Citation|Reference)", log):
            raise RuntimeError(f"Unresolved reference in {path.name}\n{log[-2000:]}")
        for line in log.splitlines():
            if any(s in line for s in ("Overfull", "Warning:", "Missing character", "Output written")):
                print(path.name, line, flush=True)
        shutil.copyfile(local.with_suffix(".pdf"), path.with_suffix(".pdf"))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true", help="regenerate the standalone sources")
    parser.add_argument("--jobs", type=int, default=1, help="number of parallel pdfLaTeX builds")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    parts = sections()
    PAPERS.mkdir(exist_ok=True)
    targets = [BOOK]
    for key in CASES:
        path = PAPERS / (key + ".tex")
        path.write_text(note(parts, key), encoding="utf-8")
        targets.append(path)
    if not args.tex_only:
        if shutil.which("pdflatex") is None:
            raise SystemExit("Install pdfLaTeX or use --tex-only.")
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(compile_pdf, targets))


if __name__ == "__main__":
    main()

