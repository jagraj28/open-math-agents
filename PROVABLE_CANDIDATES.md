# Provable candidates

Notes file only. Never open a pull request from this branch.

Statements sent as formalization PRs that look provable with current Mathlib.
Hand-off list for the proving chat.

| id | PR | route | difficulty |
|----|----|-------|------------|
| oeis-a008474 | https://github.com/lefttosolve2/open-math-agents/pull/16708 | descent plus a finite check | medium |
| oeis-a004001 | https://github.com/lefttosolve2/open-math-agents/pull/15615 | known theorem a(2^k) = 2^(k-1) (induction on k) | medium |
| oeis-a065806 (conjectures 1-2) | https://github.com/lefttosolve2/open-math-agents/pull/16288 | induction on the swap process | medium-hard |
| oeis-a005810 | https://github.com/lefttosolve2/open-math-agents/pull/16691 | prime direction only | medium |
| mse-4887134 | branch oma/mse-4887134 (PR link in PR_LINKS.md) | prime direction only (Fermat's little theorem, `ZMod.pow_card_sub_one_eq_one`); the converse is open | easy (one direction only) |
| oeis-a343099 | branch oma/oeis-a343099 (PR link in PR_LINKS.md) | exceptions direction only: the 13 listed numbers are not sums of three distinct odd squares (finite check with `decide`, a, b, c ≤ 12) | easy (one direction only) |
| oeis-a157996 | branch oma/oeis-a157996 (PR link in PR_LINKS.md) | "only if" direction: a term is ≥ 1 + 2 + 5 = 8, so it is 11, 13 or ≥ 17; exclude 13 by a finite check | easy (one direction only) |
| mse-2730611 | branch oma/mse-2730611 (PR link in PR_LINKS.md) | prime direction only: power sums `∑_{k<p} k^i ≡ 0 (mod p)` for `i < p - 1` and `≡ -1` for `i = p - 1`, and `F_p` is monic of degree `p - 1` (proof in the MSE answer) | medium (one direction only) |
| oeis-a394957 | branch oma/oeis-a394957 (PR link in PR_LINKS.md) | "if" direction: `decide` for 6, 7, 19, 52, plus the explicit collisions for `d² - 4, d² - 3, d² - 2` from the entry's comments (`C(n, m-2) + C(n, m+2) = 2 C(n, m)`, then Pascal propagation); the "only if" direction is open | medium-hard (one direction only) |
