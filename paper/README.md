# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for Rosnes-Helmling Conjecture 1. | Sections 4, 6 | 5 s |
| `paper/figures/make_cycle_rigidity.py` | Generate cycle_rigidity.png (prime-field tight cycle & p=11 length-3 vs length-4 caveat). | not named in the text | 1 s |
| `paper/figures/make_hero_spc_facets.py` | Generate hero_spc_facets.png (two-panel compact hero for Rosnes-Helmling Conjecture 1). | not named in the text | 1 s |
| `paper/figures/make_proof_architecture.py` | Generate proof_architecture.png (two-direction proof architecture & Lean trust boundary). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program


The paper lists these external checks.

- `paper/compute.py` checks the hypothesis None: no Lean theorem depends on this script. In exact integer and rational arithmetic outside Lean it recounts the valid and the raw valid symmetric classes for the odd primes 3 <= p <= 19 by a shortest-path validity search on every mask m with m(0) = false, derives the unique counts of Table III with the cited relabeling of Proposition 4 (the almost doubly-symmetric row is not recounted), audits tight-difference ranks for 14 pairs (p, d) with d <= 6, and recomputes the p = 11 example.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-30-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6afd5a0b19b26108992bca50d807105e8071904eb6f72423748b1842cd852542`; of this copy: `5712a1b755630507d0ea1ffc784fa8730a5efe8a57d8eadcb6637a81289d1201`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
