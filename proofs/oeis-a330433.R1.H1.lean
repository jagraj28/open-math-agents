import OMAReductions.R_oeis_a330433_R1
import Mathlib

/-! Bounded check. L lists the primes below 1000; a trial-division Boolean test isP,
proved sound against Nat.prime_def_lt', certifies them all by kernel decide.
The Boolean checker good n searches L for p with n < 4 * p, 2 * p <= n and n - p in L.
Kernel decide verifies good n for every even n in [6, 1000]; soundness of the checker then
yields primes p <= q = n - p with p + q = n and n < 4 * p. -/

namespace A330433H1

def isP (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun m => decide (m < 2) || p % m != 0)

theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm hmp hd => ?_⟩
  rcases h.2 m hmp with h' | h'
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd hd)

def L : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
    181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
    281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
    397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
    503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
    619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
    743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
    863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991,
    997]

theorem L_all : L.all isP = true := by
  decide +kernel

theorem L_prime (p : ℕ) (hp : p ∈ L) : p.Prime :=
  isP_sound p (List.all_eq_true.mp L_all p hp)

def good (n : ℕ) : Bool :=
  L.any (fun p => decide (n < 4 * p) && decide (2 * p ≤ n) && L.contains (n - p))

theorem all_good :
    (List.range 1001).all (fun n => n % 2 == 1 || n < 6 || good n) = true := by
  decide +kernel

theorem good_sound (n : ℕ) (h : good n = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ p ≤ q ∧ n < 4 * p := by
  simp only [good, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨p, hpL, ⟨h4, h2⟩, hq⟩ := h
  exact ⟨p, n - p, L_prime p hpL, L_prime _ hq, by omega, by omega, h4⟩

end A330433H1

theorem OMA.solution : OMA.R_oeis_a330433_R1.H1 := by
  intro n h6 h1000 hev
  apply A330433H1.good_sound
  have h := A330433H1.all_good
  rw [List.all_eq_true] at h
  have hn := h n (List.mem_range.mpr (by omega))
  have h2 : n % 2 = 0 := Nat.even_iff.mp hev
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
  rcases hn with (hn | hn) | hn
  · omega
  · omega
  · exact hn
