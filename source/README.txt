From Local Decisions to Saturation in Random Sequential Adsorption
Yiming He
Department of Physics, City University of Hong Kong

The article, LaTeX source and original figures are distributed under
Creative Commons Attribution 4.0 International.
https://creativecommons.org/licenses/by/4.0/

Use pdfLaTeX and BibTeX in a fresh directory with the eight supplied files.
The reference layout uses the Springer Nature journal template and its
numerical bibliography style for mathematics and physics. These publisher
files are distributed separately under their own terms.
https://www.springernature.com/gp/authors/campaigns/latex-author-support

Place sn-jnl.cls and sn-mathphys-num.bst (from the bst directory) beside
saturation.tex or install them in the TeX search tree. Use a TeX installation
with NewTX, AMS math, TikZ, booktabs, microtype, etoolbox, needspace,
bookmark and hyperref.

    pdflatex -no-shell-escape -halt-on-error saturation.tex
    bibtex saturation
    pdflatex -no-shell-escape -halt-on-error saturation.tex
    pdflatex -no-shell-escape -halt-on-error saturation.tex

The output is saturation.pdf. Repeat the last command if labels change.
When the publisher class is unavailable, the same source produces a
single-column reading copy with the article class and unsrtnat style.
Pagination and the appearance of the bibliography may differ.

The figures are vector drawings made from the included TeX sources.
The main file embeds the figures and bibliography for single-file use.
When editing, keep the embedded copies in sync with the separate files.
