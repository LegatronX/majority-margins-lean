# Majority margins with a fixed number of voters

Author: **Christian Rolando** (Independent researcher, ORCID: [`0009-0008-6423-5366`](https://orcid.org/0009-0008-6423-5366))

Lean 4 proofs (`leanprover/lean4:v4.37.1`, no Mathlib, no `sorry` in the proofs) accompanying the paper of the same title. The Palomar entry cites version 2 of the paper, [10.5281/zenodo.25525906](https://doi.org/10.5281/zenodo.25525906), as the source for the formalized results. The concept DOI [10.5281/zenodo.25509047](https://doi.org/10.5281/zenodo.25509047) resolves to the latest version.

Palomar registry entry: [PALOMAR-2026-12-23-000103](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000103&version=1), registered at commit [`631870a`](https://github.com/LegatronX/majority-margins-lean/tree/631870a3757245836db21363bd5798d45cb133ae). Its review of the statements is automated and is not peer review.

- `Challenge.lean` contains only the definitions and the statements (its proofs are deliberately left as `sorry`). It is the file to read to know what is claimed.
- `Solution.lean` contains the complete proofs, including the version of Ramsey's theorem that is used. An outline of the proof is given at the top of the file.
- `comparator.json` lets [Comparator](https://github.com/leanprover/comparator) check that these proofs establish exactly the statements of `Challenge.lean`.

| Statement | Lean theorem (namespace `SmallCommittees`) |
| --- | --- |
| For odd `d` and every `K`, some finite tournament induced by `d` voters forces a margin of at least `d` in every `K`-voter profile inducing it | `exists_forced` |
| For odd `m ≤ M`: (`m` voters, margins ≤ `t`) is contained in (`M` voters, margins ≤ `s`) if and only if `t ≤ s` | `inclusion_iff` |
| Conjecture 8.1 of [arXiv:2607.26690](https://arxiv.org/abs/2607.26690) holds | `conjecture81_true` |
| Conjecture 3 of [arXiv:2609.13924](https://arxiv.org/abs/2609.13924) fails for every odd `k ≥ 3` | `conjecture3_false`, `no_fixed_number_suffices` |
| Open problem 2 of [arXiv:2609.13924](https://arxiv.org/abs/2609.13924): yes | `open_problem2` |

The proof adapts Lemma 8 of Brandt and Frank, [arXiv:2611.27965](https://arxiv.org/abs/2611.27965). That lemma already implies the answer to Open problem 2 and the case `t = m - 2` of Conjecture 8.1.

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`; the build prints them.

The proof and the Lean code were produced by Claude (Opus 5.6, Anthropic) in a project directed by the author.

## Build and check

The Lean version is pinned in `lean-toolchain`.

```sh
lake build                      # compiles statements and proofs, prints the axioms used
lake env leanchecker Solution   # replays the compiled files in the Lean kernel
```
