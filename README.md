# Theorems and exact values for Ramsey numbers of books and of K_{2,n}

Juan Luis Linares O. · ORCID 0009-0007-6510-8409 · work done with S1N · version 1.1, 30 December 2026

Version 1.1 corrects one sentence of the main document: for R(B_75, B_76) we only know that it lies between 301 and 303.
Version 1 said "302 or 303". No theorem, value, coloring or Lean file changes.

This package collects the theorems we obtained on two families of Ramsey numbers and the exact values solved with each one.
We mark every theorem with (*): we do not know whether it is original or had already been proved by others. We did not find
the collection published, but we cannot guarantee that it has not been. The article says which part belongs to whom.
A separate article on a matrix equation for book Ramsey numbers is in preparation and is not included.

| Box in the article | Values | Meaning |
|---|---|---|
| green | 83 | we found no earlier determination (37 pairs of books, 46 sizes of K_{2,n}) |
| blue | 38 | already solved by others, with a note naming the author |
| gray | 3 | we could not compare with one 2002 article |

Of the 83 green values, 70 are proved here in Lean 4. The other 13 also depend on matrices already published by others.

| File | Content |
|---|---|
| theorems.pdf, theorems_es.pdf | the main document: theorems, credits and the colored list of values |
| proofs.pdf, proofs_es.pdf | [D], proofs of the results about K_{2,n} |
| lean/ | the Lean 4 files (lean/TruthMines is by Truth Mines, MIT license, adapted) |
| witnesses/ | the colorings: 66 pairs of books and 6 sizes of K_{2,n} |
| verify_books.py, verify_k2n.py | recount every coloring without Lean: 66 pairs of books; 33 sizes of K_{2,n} |
| check_lean.py | compiles the Lean files and repeats every proof with leanchecker |

## Check

    shasum -a 256 -c SHA256SUMS.txt
    python3 verify_books.py
    python3 verify_k2n.py
    python3 check_lean.py /path/to/project lean out

The last one needs Lean 4.29.1 and a project with Mathlib at revision 5e932f97dd25 already built. It takes about ten minutes
and up to 6 GB of memory per process.

## Limits

No outside person has reviewed these results. We could not read in full R. Lortz and I. Mengersen, Utilitas Math. 61 (2002),
87-95, nor the thesis of R. Lortz (1999). If you know an earlier source, please open an issue: we will cite it.
The search code of S1N, an artificial intelligence system for optimization created by the author, is not included.
AI assistance came from Claude and OpenAI Codex (GPT). License: CC BY 4.0, except lean/TruthMines (MIT).
