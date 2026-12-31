/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import Solution.PNT

/-!
# Solution: Erdős Problem 169 (Gerver's Lower Bound)

We prove Gerver's (1977) asymptotic lower bound for the extremal reciprocal sum of
$k$-AP-free sets of positive integers:
$$\forall \varepsilon > 0,\quad f(k) \ge (1 - \varepsilon) k \log k \quad \text{for all sufficiently large } k.$$

## Proof Overview

1. **Prime in short interval** (`exists_prime_in_interval`): From the Prime Number Theorem
   in Chebyshev $\vartheta$ form (`Erdos169.PNT.tendsto_theta_div_self`), for any
   $0 < \delta < 1$ and all sufficiently large $k$, there exists a prime $p$ with
   $(1 - \delta) k < p \le k$.
2. **Base-$p$ Kempner set** (`kempnerSet p`): For prime $p \ge 3$, let $A_p$ be the set
   of positive integers whose base-$p$ expansion avoids the digit $p - 1$.
   - $0 \notin A_p$ and $A_p$ is $k$-AP-free for every $k \ge p$ (`kempnerSet_isAPOfLengthFree`):
     for any nontrivial AP $\{a + n d : n < k\}$, factoring $d = p^j d'$ with $p \nmid d'$
     makes the $j$-th base-$p$ digit of $a + n d$ traverse all residues modulo $p$ as $n$
     ranges over $\{0, \dots, p - 1\}$, hitting $p - 1$.
   - **Reciprocal sum lower bound** (`reciprocalSum_kempnerSet_ge`): Grouping elements of $A_p$
     by digit length $m$ and leading digit $c \in \{1, \dots, p - 2\}$ gives $(p - 1)^m$
     elements in $[c p^m, (c + 1) p^m)$ for each $(m, c)$. Summing the geometric series
     over $m \ge 0$ and the harmonic sum over $c \in \{1, \dots, p - 2\}$ yields
     $$\sum_{n \in A_p} \frac{1}{n} \ge p \sum_{j=2}^{p-1} \frac{1}{j} \ge p (\log p - 1).$$
3. **Asymptotic conclusion** (`erdos_169.lower_bound`): Taking $\delta = \min(\varepsilon / 2, 1 / 2)$
   and a prime $p \in ((1 - \delta) k, k]$ yields
   $f(k) \ge p (\log p - 1) \ge (1 - \varepsilon) k \log k$ for all sufficiently large $k$.
-/

@[expose] public section

section

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}$.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- We say that a set `s` is free of arithmetic progressions of length `l` if `s` contains no
non-trivial arithmetic progressions of length `l`. Written as `Set.IsAPOfLengthFree s l`. --/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

end

open Filter Topology
open scoped ENNReal

namespace Erdos169

/-- The reciprocal sum of a set of positive integers, allowing an infinite value. -/
noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

/--
The supremum of the reciprocal sums over all sets of positive integers containing
no nontrivial arithmetic progression of length `k`.
-/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : A.IsAPOfLengthFree k), reciprocalSum A

section GerverProof

/-! ### Part 1: Prime in a Short Interval `((1 - δ) k, k]` via PNT -/

private lemma exists_prime_in_interval {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - δ) * (k : ℝ) < (p : ℝ) ∧ p ≤ k := by
  have hθ := Erdos169.PNT.tendsto_theta_div_self
  rw [Metric.tendsto_nhds] at hθ
  have hη_pos : 0 < δ / 4 := by linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hθ (δ / 4) hη_pos)
  have h1δ_pos : 0 < 1 - δ := by linarith
  let K₀ : ℕ := Nat.ceil (max X₀ 1 / (1 - δ)) + 1
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hk_ge : max X₀ 1 / (1 - δ) < (k : ℝ) := by
    have h1 : (Nat.ceil (max X₀ 1 / (1 - δ)) : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have h1δk_gt : max X₀ 1 < (1 - δ) * (k : ℝ) := by
    rwa [div_lt_iff₀ h1δ_pos, mul_comm] at hk_ge
  have h1δk_ge_X₀ : X₀ ≤ (1 - δ) * (k : ℝ) := le_trans (le_max_left _ _) h1δk_gt.le
  have h1δk_pos : 0 < (1 - δ) * (k : ℝ) := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 1)
    (lt_of_le_of_lt (le_max_right _ _) h1δk_gt)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_ge_X₀ : X₀ ≤ (k : ℝ) := le_trans h1δk_ge_X₀ (by nlinarith)
  have hd_hi : |Chebyshev.theta (k : ℝ) / (k : ℝ) - 1| < δ / 4 := by
    simpa [Real.dist_eq] using hX₀ (k : ℝ) hk_ge_X₀
  have hd_lo : |Chebyshev.theta ((1 - δ) * (k : ℝ)) / ((1 - δ) * (k : ℝ)) - 1| < δ / 4 := by
    simpa [Real.dist_eq] using hX₀ ((1 - δ) * (k : ℝ)) h1δk_ge_X₀
  rw [abs_lt] at hd_hi hd_lo
  have hθ_hi : (1 - δ / 4) * (k : ℝ) < Chebyshev.theta (k : ℝ) := by
    have h := (lt_div_iff₀ hk_pos).mp (by linarith [hd_hi.1] : 1 - δ / 4 < Chebyshev.theta (k : ℝ) / (k : ℝ))
    linarith
  have hθ_lo : Chebyshev.theta ((1 - δ) * (k : ℝ)) < (1 + δ / 4) * ((1 - δ) * (k : ℝ)) := by
    have h := (div_lt_iff₀ h1δk_pos).mp (by linarith [hd_lo.2] : Chebyshev.theta ((1 - δ) * (k : ℝ)) / ((1 - δ) * (k : ℝ)) < 1 + δ / 4)
    linarith
  have hθ_lt : Chebyshev.theta ((1 - δ) * (k : ℝ)) < Chebyshev.theta (k : ℝ) := by
    have hcoef : (1 + δ / 4) * (1 - δ) < 1 - δ / 4 := by nlinarith
    have hmul : (1 + δ / 4) * ((1 - δ) * (k : ℝ)) < (1 - δ / 4) * (k : ℝ) := by
      have := mul_lt_mul_of_pos_right hcoef hk_pos
      linarith
    linarith
  by_contra hno
  push Not at hno
  have hset_eq : (Finset.Ioc 0 ⌊(1 - δ) * (k : ℝ)⌋₊).filter Nat.Prime =
      (Finset.Ioc 0 ⌊(k : ℝ)⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
    constructor
    · rintro ⟨⟨hp0, hple⟩, hprime⟩
      refine ⟨⟨hp0, ?_⟩, hprime⟩
      have h1 : (p : ℝ) ≤ (1 - δ) * (k : ℝ) :=
        le_trans (Nat.cast_le.mpr hple) (Nat.floor_le h1δk_pos.le)
      have h2 : (p : ℝ) ≤ (k : ℝ) := by nlinarith
      exact_mod_cast h2
    · rintro ⟨⟨hp0, hpk⟩, hprime⟩
      refine ⟨⟨hp0, ?_⟩, hprime⟩
      have hple : (p : ℝ) ≤ (1 - δ) * (k : ℝ) := by
        by_contra hgt
        push Not at hgt
        exact absurd (hno p hprime hgt) (not_lt.mpr hpk)
      exact Nat.le_floor hple
  have hθ_eq : Chebyshev.theta ((1 - δ) * (k : ℝ)) = Chebyshev.theta (k : ℝ) := by
    simp only [Chebyshev.theta, hset_eq]
  linarith

/-! ### Part 2: Base-$p$ Kempner Set and $k$-AP-Freeness -/

/-- The base-$p$ Kempner set: positive integers whose base-$p$ digits are all $< p - 1$. -/
private def kempnerSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ j : ℕ, (n / p ^ j) % p < p - 1}

private lemma zero_not_mem_kempnerSet (p : ℕ) : 0 ∉ kempnerSet p := by
  intro h
  exact Nat.lt_irrefl 0 h.1

private lemma kempnerSet_isAPOfLengthFree {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    (kempnerSet p).IsAPOfLengthFree k := by
  intro t ht_sub ht_ap
  exfalso
  obtain ⟨a, d, hcard, heq⟩ := ht_ap
  have hk2 : 2 ≤ k := le_trans hp.two_le hpk
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hsub_sing : t ⊆ ({a} : Set ℕ) := by
      intro x hx
      rw [heq] at hx
      obtain ⟨n, _, rfl⟩ := hx
      simp [hd0]
    have hle1 : ENat.card t ≤ 1 := by
      calc ENat.card t ≤ ENat.card ({a} : Set ℕ) :=
            ENat.card_le_card_of_injective (Set.inclusion_injective hsub_sing)
        _ = 1 := by simp
    rw [hcard] at hle1
    have h2le1 : (2 : ℕ∞) ≤ 1 := le_trans (by exact_mod_cast hk2) hle1
    norm_num at h2le1
  let j : ℕ := d.factorization p
  have hpj_dvd : p ^ j ∣ d := Nat.ordProj_dvd d p
  let d' : ℕ := d / p ^ j
  have hd_eq : d = p ^ j * d' := (Nat.mul_div_cancel' hpj_dvd).symm
  have hp_not_dvd : ¬ p ∣ d' := by
    intro hdvd
    have hsucc : p ^ (j + 1) ∣ d := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      calc d = p ^ j * d' := hd_eq
        _ = p ^ j * (p * q) := by rw [hq]
        _ = p ^ (j + 1) * q := by ring
    have hle : j + 1 ≤ d.factorization p :=
      (hp.pow_dvd_iff_le_factorization hd_ne).mp hsucc
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hd'_ne : (d' : ZMod p) ≠ 0 := by
    intro h0
    exact hp_not_dvd ((ZMod.natCast_eq_zero_iff d' p).mp h0)
  let x : ZMod p := (((p - 1 : ℕ) : ZMod p) - ((a / p ^ j : ℕ) : ZMod p)) * (d' : ZMod p)⁻¹
  let n : ℕ := x.val
  have hn_lt_p : n < p := x.val_lt
  have hn_lt_k : (n : ℕ∞) < (k : ℕ∞) := by
    exact_mod_cast lt_of_lt_of_le hn_lt_p hpk
  have hmem_t : a + n • d ∈ t := by
    rw [heq]
    exact ⟨n, hn_lt_k, rfl⟩
  have hmem_A : a + n * d ∈ kempnerSet p := by
    simpa [smul_eq_mul] using ht_sub hmem_t
  have hdigit_lt : ((a + n * d) / p ^ j) % p < p - 1 := hmem_A.2 j
  have hdiv_eq : (a + n * d) / p ^ j = a / p ^ j + n * d' := by
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hmul : a + n * d = a + p ^ j * (n * d') := by rw [hd_eq]; ring
    rw [hmul, Nat.add_mul_div_left _ _ hpj_pos]
  have hmod_eq : (a / p ^ j + n * d') % p = p - 1 := by
    have hcast : ((a / p ^ j + n * d' : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      push_cast
      have hxn : (n : ZMod p) = x := ZMod.natCast_zmod_val x
      rw [hxn]
      simp only [x]
      rw [mul_assoc, inv_mul_cancel₀ hd'_ne, mul_one, add_sub_cancel]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    have hp1_lt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
    rwa [Nat.mod_eq_of_lt hp1_lt] at hval
  rw [hdiv_eq, hmod_eq] at hdigit_lt
  exact Nat.lt_irrefl _ hdigit_lt

/-! ### Part 3: Reciprocal Sum Lower Bound for `kempnerSet p` -/

/-- The finite set of $m$-digit base-$p$ remainders whose digits at positions $0, \dots, m - 1$
are all $< p - 1$. -/
private def remFinset (p m : ℕ) : Finset ℕ :=
  (Finset.range (p ^ m)).filter (fun r => ∀ j < m, (r / p ^ j) % p < p - 1)

private lemma card_remFinset {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (remFinset p m).card = (p - 1) ^ m := by
  induction m with
  | zero =>
    have h : remFinset p 0 = {0} := by
      ext r
      simp [remFinset]
    simp [h]
  | succ m ih =>
    have hp_pos : 0 < p := by omega
    have hpm_pos : 0 < p ^ m := pow_pos hp_pos m
    have hcard_prod : ((remFinset p m) ×ˢ Finset.range (p - 1)).card = (p - 1) ^ (m + 1) := by
      rw [Finset.card_product, ih, Finset.card_range, pow_succ]
    rw [← hcard_prod]
    symm
    refine Finset.card_bij (fun (rd : ℕ × ℕ) _ => rd.1 + rd.2 * p ^ m) ?_ ?_ ?_
    · intro ⟨r, d⟩ hrd
      simp only [Finset.mem_product, remFinset, Finset.mem_filter, Finset.mem_range] at hrd ⊢
      obtain ⟨⟨hr_lt, hr_dig⟩, hd_lt⟩ := hrd
      refine ⟨?_, ?_⟩
      · calc r + d * p ^ m < p ^ m + d * p ^ m := by omega
          _ = (d + 1) * p ^ m := by ring
          _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = p ^ (m + 1) := by rw [pow_succ']
      · intro j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjeq
        · obtain ⟨t, ht⟩ : ∃ t, m = j + (t + 1) := ⟨m - j - 1, by omega⟩
          have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
          have hpow : p ^ m = p ^ j * (p * p ^ t) := by
            rw [ht, pow_add, pow_succ']
          have hdiv : (r + d * p ^ m) / p ^ j = r / p ^ j + p * (d * p ^ t) := by
            have h1 : r + d * p ^ m = r + p ^ j * (p * (d * p ^ t)) := by rw [hpow]; ring
            rw [h1, Nat.add_mul_div_left _ _ hpj_pos]
          rw [hdiv, Nat.add_mul_mod_self_left]
          exact hr_dig j hjm
        · rw [hjeq]
          have hdiv : (r + d * p ^ m) / p ^ m = d := by
            rw [Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hr_lt, zero_add]
          rw [hdiv, Nat.mod_eq_of_lt (by omega : d < p)]
          exact hd_lt
    · intro ⟨r₁, d₁⟩ h₁ ⟨r₂, d₂⟩ h₂ heq
      simp only [Finset.mem_product, remFinset, Finset.mem_filter, Finset.mem_range] at h₁ h₂
      have hr : r₁ = r₂ := by
        have hmod := congrArg (· % p ^ m) heq
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1.1,
          Nat.mod_eq_of_lt h₂.1.1] at hmod
        exact hmod
      have hd : d₁ = d₂ := by
        have hdiv := congrArg (· / p ^ m) heq
        simp only [Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt h₁.1.1,
          Nat.div_eq_of_lt h₂.1.1, zero_add] at hdiv
        exact hdiv
      exact Prod.ext hr hd
    · intro x hx
      simp only [remFinset, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hx_lt, hx_dig⟩ := hx
      refine ⟨(x % p ^ m, x / p ^ m), ?_, ?_⟩
      · simp only [Finset.mem_product, remFinset, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨Nat.mod_lt x hpm_pos, ?_⟩, ?_⟩
        · intro j hjm
          have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
          obtain ⟨t, ht⟩ : ∃ t, m = j + (t + 1) := ⟨m - j - 1, by omega⟩
          have hpow : p ^ m = p ^ j * (p * p ^ t) := by rw [ht, pow_add, pow_succ']
          have hx_decomp : x = x % p ^ m + (x / p ^ m) * p ^ m := by
            have := (Nat.div_add_mod x (p ^ m)).symm
            linarith
          have hdiv : x / p ^ j = (x % p ^ m) / p ^ j + p * ((x / p ^ m) * p ^ t) := by
            have h1 : x = x % p ^ m + p ^ j * (p * ((x / p ^ m) * p ^ t)) := by
              calc x = x % p ^ m + (x / p ^ m) * p ^ m := hx_decomp
                _ = x % p ^ m + (x / p ^ m) * (p ^ j * (p * p ^ t)) := by rw [hpow]
                _ = x % p ^ m + p ^ j * (p * ((x / p ^ m) * p ^ t)) := by ring
            conv_lhs => rw [h1]
            exact Nat.add_mul_div_left _ _ hpj_pos
          have hmod : (x / p ^ j) % p = ((x % p ^ m) / p ^ j) % p := by
            rw [hdiv, Nat.add_mul_mod_self_left]
          rw [← hmod]
          exact hx_dig j (Nat.lt_succ_of_lt hjm)
        · have hdiv_lt : x / p ^ m < p := by
            rw [Nat.div_lt_iff_lt_mul hpm_pos, ← pow_succ']
            exact hx_lt
          have h := hx_dig m (Nat.lt_succ_self m)
          rwa [Nat.mod_eq_of_lt hdiv_lt] at h
      · have := Nat.mod_add_div x (p ^ m)
        linarith

/-- Block of elements in `kempnerSet p` with $m + 1$ base-$p$ digits and leading digit `c`. -/
private def blockFinset (p m c : ℕ) : Finset ℕ :=
  (remFinset p m).image (fun r => c * p ^ m + r)

private lemma blockFinset_card {p : ℕ} (hp : 2 ≤ p) (m c : ℕ) :
    (blockFinset p m c).card = (p - 1) ^ m := by
  unfold blockFinset
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  exact card_remFinset hp m

private lemma blockFinset_bounds {p m c n : ℕ} (hn : n ∈ blockFinset p m c) :
    c * p ^ m ≤ n ∧ n < (c + 1) * p ^ m := by
  unfold blockFinset at hn
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
  have hr_lt : r < p ^ m := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
  constructor
  · omega
  · calc c * p ^ m + r < c * p ^ m + p ^ m := by omega
      _ = (c + 1) * p ^ m := by ring

private lemma blockFinset_subset_kempnerSet {p m c : ℕ} (hp : 3 ≤ p)
    (hc1 : 1 ≤ c) (hc2 : c ≤ p - 2) :
    (blockFinset p m c : Set ℕ) ⊆ kempnerSet p := by
  intro n hn
  have hp_pos : 0 < p := by omega
  have hpm_pos : 0 < p ^ m := pow_pos hp_pos m
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn)
  simp only [remFinset, Finset.mem_filter, Finset.mem_range] at hr
  obtain ⟨hr_lt, hr_dig⟩ := hr
  refine ⟨?_, ?_⟩
  · have : 1 ≤ c * p ^ m := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) hpm_pos.ne')
    omega
  · intro j
    rcases lt_trichotomy j m with hjm | hjeq | hmj
    · obtain ⟨t, ht⟩ : ∃ t, m = j + (t + 1) := ⟨m - j - 1, by omega⟩
      have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
      have hpow : p ^ m = p ^ j * (p * p ^ t) := by rw [ht, pow_add, pow_succ']
      have hdiv : (c * p ^ m + r) / p ^ j = r / p ^ j + p * (c * p ^ t) := by
        have h1 : c * p ^ m + r = r + p ^ j * (p * (c * p ^ t)) := by rw [hpow]; ring
        rw [h1, Nat.add_mul_div_left _ _ hpj_pos]
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact hr_dig j hjm
    · rw [hjeq]
      have hdiv : (c * p ^ m + r) / p ^ m = c := by
        rw [add_comm, Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hr_lt, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (by omega : c < p)]
      omega
    · have hlt : c * p ^ m + r < p ^ j := by
        calc c * p ^ m + r < (c + 1) * p ^ m := by
              have : c * p ^ m + r < c * p ^ m + p ^ m := by omega
              linarith
          _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = p ^ (m + 1) := by rw [pow_succ']
          _ ≤ p ^ j := Nat.pow_le_pow_right hp_pos hmj
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      omega

private lemma blockFinset_disjoint {p : ℕ} (hp : 3 ≤ p)
    {m₁ c₁ m₂ c₂ : ℕ} (hc₁ : c₁ ∈ Finset.Icc 1 (p - 2)) (hc₂ : c₂ ∈ Finset.Icc 1 (p - 2))
    (hne : (m₁, c₁) ≠ (m₂, c₂)) :
    Disjoint (blockFinset p m₁ c₁) (blockFinset p m₂ c₂) := by
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  have h1 := blockFinset_bounds hn₁
  have h2 := blockFinset_bounds hn₂
  simp only [Finset.mem_Icc] at hc₁ hc₂
  have hp_pos : 0 < p := by omega
  have hpm1_le : p ^ m₁ ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h1.1
  have hpm2_le : p ^ m₂ ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h2.1
  have hn_lt1 : n < p ^ (m₁ + 1) := by
    calc n < (c₁ + 1) * p ^ m₁ := h1.2
      _ ≤ p * p ^ m₁ := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ (m₁ + 1) := by rw [pow_succ']
  have hn_lt2 : n < p ^ (m₂ + 1) := by
    calc n < (c₂ + 1) * p ^ m₂ := h2.2
      _ ≤ p * p ^ m₂ := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ (m₂ + 1) := by rw [pow_succ']
  have hm_eq : m₁ = m₂ := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have : p ^ (m₁ + 1) ≤ p ^ m₂ := Nat.pow_le_pow_right hp_pos hlt
      omega
    · have : p ^ (m₂ + 1) ≤ p ^ m₁ := Nat.pow_le_pow_right hp_pos hgt
      omega
  subst hm_eq
  have hpm_pos : 0 < p ^ m₁ := pow_pos hp_pos m₁
  have hc_eq : c₁ = c₂ := by
    by_contra hc_ne
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have : (c₁ + 1) * p ^ m₁ ≤ c₂ * p ^ m₁ := Nat.mul_le_mul_right _ hlt
      omega
    · have : (c₂ + 1) * p ^ m₁ ≤ c₁ * p ^ m₁ := Nat.mul_le_mul_right _ hgt
      omega
  exact hne (Prod.ext rfl hc_eq)

private lemma blockFinset_sum_ge {p : ℕ} (hp : 3 ≤ p) (m c : ℕ) :
    ENNReal.ofReal ((((p - 1 : ℝ) / (p : ℝ)) ^ m) * ((1 : ℝ) / ((c : ℝ) + 1))) ≤
      ∑ n ∈ blockFinset p m c, ((n : ℕ) : ℝ≥0∞)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by positivity
  have hterm : ∀ n ∈ blockFinset p m c,
      ENNReal.ofReal (1 / (((c + 1 : ℕ) : ℝ) * (p : ℝ) ^ m)) ≤ ((n : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n hn
    have hlt := (blockFinset_bounds hn).2
    have hle_real : (n : ℝ) ≤ ((c + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
      exact_mod_cast hlt.le
    rw [one_div, ENNReal.ofReal_inv_of_pos hden_pos]
    have hnat_eq : ((n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    rw [hnat_eq]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle_real)
  calc ENNReal.ofReal ((((p - 1 : ℝ) / (p : ℝ)) ^ m) * ((1 : ℝ) / ((c : ℝ) + 1)))
      = ENNReal.ofReal ((((p - 1) ^ m : ℕ) : ℝ) * (1 / (((c + 1 : ℕ) : ℝ) * (p : ℝ) ^ m))) := by
        congr 1
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        push_cast [hp1]
        rw [div_pow]
        field_simp [hp_pos.ne', hc1_pos.ne']
    _ = ((p - 1) ^ m : ℕ) • ENNReal.ofReal (1 / (((c + 1 : ℕ) : ℝ) * (p : ℝ) ^ m)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, nsmul_eq_mul]
    _ = ∑ _n ∈ blockFinset p m c, ENNReal.ofReal (1 / (((c + 1 : ℕ) : ℝ) * (p : ℝ) ^ m)) := by
        rw [Finset.sum_const, blockFinset_card (by omega : 2 ≤ p) m c]
    _ ≤ ∑ n ∈ blockFinset p m c, ((n : ℕ) : ℝ≥0∞)⁻¹ := Finset.sum_le_sum hterm

private lemma harmonic_sum_ge_log_sub_one {p : ℕ} (hp : 3 ≤ p) :
    Real.log (p : ℝ) - 1 ≤ ∑ c ∈ Finset.Icc 1 (p - 2), (1 : ℝ) / ((c : ℝ) + 1) := by
  have hlog2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have htele : Real.log (p : ℝ) - Real.log 2 =
      ∑ c ∈ Finset.Icc 1 (p - 2), (Real.log ((c : ℝ) + 2) - Real.log ((c : ℝ) + 1)) := by
    have haux : ∀ n : ℕ, 1 ≤ n →
        Real.log ((n : ℝ) + 1) - Real.log 2 =
          ∑ c ∈ Finset.Icc 1 (n - 1), (Real.log ((c : ℝ) + 2) - Real.log ((c : ℝ) + 1)) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · norm_num
        · have hk1 : 1 ≤ k := hk_pos
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
            simp only [Finset.mem_Icc]
            omega
          simp only [Nat.add_sub_cancel]
          rw [hIcc, Finset.sum_insert hk_not_mem, ← ih hk1]
          push_cast
          rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
          ring
    have h := haux (p - 1) (by omega)
    have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      linarith
    have hp2 : p - 1 - 1 = p - 2 := by omega
    rw [hp1, hp2] at h
    exact h
  have hstep : ∀ c ∈ Finset.Icc 1 (p - 2),
      Real.log ((c : ℝ) + 2) - Real.log ((c : ℝ) + 1) ≤ (1 : ℝ) / ((c : ℝ) + 1) := by
    intro c _
    have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have hc2 : (0 : ℝ) < (c : ℝ) + 2 := by positivity
    rw [← Real.log_div hc2.ne' hc1.ne']
    have hdiv : ((c : ℝ) + 2) / ((c : ℝ) + 1) = 1 + 1 / ((c : ℝ) + 1) := by
      field_simp [hc1.ne']
      ring
    rw [hdiv]
    have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((c : ℝ) + 1))
    linarith
  have hsum_le := Finset.sum_le_sum hstep
  linarith

private lemma reciprocalSum_kempnerSet_ge {p : ℕ} (hp : 3 ≤ p) :
    ENNReal.ofReal ((p : ℝ) * (Real.log (p : ℝ) - 1)) ≤ reciprocalSum (kempnerSet p) := by
  let H : ℝ := ∑ c ∈ Finset.Icc 1 (p - 2), (1 : ℝ) / ((c : ℝ) + 1)
  have hH_nonneg : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
  have hM_bound : ∀ M : ℕ,
      ENNReal.ofReal ((∑ m ∈ Finset.range M, ((p - 1 : ℝ) / (p : ℝ)) ^ m) * H) ≤
        reciprocalSum (kempnerSet p) := by
    intro M
    let I : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.Icc 1 (p - 2)
    let B : Finset ℕ := I.biUnion (fun mc => blockFinset p mc.1 mc.2)
    have hdisj : Set.PairwiseDisjoint (I : Set (ℕ × ℕ)) (fun mc => blockFinset p mc.1 mc.2) := by
      intro x hx y hy hne
      simp only [Finset.mem_coe, I, Finset.mem_product] at hx hy
      exact blockFinset_disjoint hp hx.2 hy.2 hne
    have hB_sub : (B : Set ℕ) ⊆ kempnerSet p := by
      intro n hn
      simp only [Finset.mem_coe, B, Finset.mem_biUnion, I, Finset.mem_product,
        Finset.mem_Icc] at hn
      obtain ⟨⟨m, c⟩, ⟨_, hc1, hc2⟩, hnb⟩ := hn
      exact blockFinset_subset_kempnerSet hp hc1 hc2 (Finset.mem_coe.mpr hnb)
    have hsum_le_tsum : ∑ n ∈ B, ((n : ℕ) : ℝ≥0∞)⁻¹ ≤ reciprocalSum (kempnerSet p) := by
      unfold reciprocalSum
      let B_sub : Finset (kempnerSet p) := B.attach.map
        ⟨fun x => ⟨x.1, hB_sub (Finset.mem_coe.mpr x.2)⟩,
         fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
      have heq : ∑ n ∈ B, ((n : ℕ) : ℝ≥0∞)⁻¹ = ∑ x ∈ B_sub, ((x : ℕ) : ℝ≥0∞)⁻¹ := by
        simp only [B_sub, Finset.sum_map]
        exact (Finset.sum_attach B (fun n => ((n : ℕ) : ℝ≥0∞)⁻¹)).symm
      rw [heq]
      exact sum_le_tsum B_sub
    have hbiUnion : ∑ n ∈ B, ((n : ℕ) : ℝ≥0∞)⁻¹ =
        ∑ mc ∈ I, ∑ n ∈ blockFinset p mc.1 mc.2, ((n : ℕ) : ℝ≥0∞)⁻¹ :=
      Finset.sum_biUnion hdisj
    have hprod_sum :
        (∑ m ∈ Finset.range M, ((p - 1 : ℝ) / (p : ℝ)) ^ m) * H =
          ∑ mc ∈ I, (((p - 1 : ℝ) / (p : ℝ)) ^ mc.1) * ((1 : ℝ) / ((mc.2 : ℝ) + 1)) := by
      rw [Finset.sum_mul]
      simp only [H, I, Finset.sum_product, Finset.mul_sum]
    have hterm_nonneg : ∀ mc ∈ I,
        0 ≤ (((p - 1 : ℝ) / (p : ℝ)) ^ mc.1) * ((1 : ℝ) / ((mc.2 : ℝ) + 1)) := by
      intro mc _
      have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      positivity
    calc ENNReal.ofReal ((∑ m ∈ Finset.range M, ((p - 1 : ℝ) / (p : ℝ)) ^ m) * H)
        = ENNReal.ofReal (∑ mc ∈ I, (((p - 1 : ℝ) / (p : ℝ)) ^ mc.1) * ((1 : ℝ) / ((mc.2 : ℝ) + 1))) := by
          rw [hprod_sum]
      _ = ∑ mc ∈ I, ENNReal.ofReal ((((p - 1 : ℝ) / (p : ℝ)) ^ mc.1) * ((1 : ℝ) / ((mc.2 : ℝ) + 1))) := by
          rw [ENNReal.ofReal_sum_of_nonneg hterm_nonneg]
      _ ≤ ∑ mc ∈ I, ∑ n ∈ blockFinset p mc.1 mc.2, ((n : ℕ) : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum (fun mc _ => blockFinset_sum_ge hp mc.1 mc.2)
      _ = ∑ n ∈ B, ((n : ℕ) : ℝ≥0∞)⁻¹ := hbiUnion.symm
      _ ≤ reciprocalSum (kempnerSet p) := hsum_le_tsum
  have hr_nonneg : (0 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have hr_lt_one : ((p : ℝ) - 1) / (p : ℝ) < 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    rw [div_lt_one hp_pos]
    linarith
  have hgeom : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (((p : ℝ) - 1) / (p : ℝ)) ^ m)
      atTop (𝓝 (p : ℝ)) := by
    have h1 := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).tendsto_sum_nat
    have hinv : (1 - ((p : ℝ) - 1) / (p : ℝ))⁻¹ = (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      field_simp [hp_pos.ne']
      ring
    rwa [hinv] at h1
  have hlim : Tendsto
      (fun M : ℕ => ENNReal.ofReal ((∑ m ∈ Finset.range M, (((p : ℝ) - 1) / (p : ℝ)) ^ m) * H))
      atTop (𝓝 (ENNReal.ofReal ((p : ℝ) * H))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hgeom.mul_const H)
  have hle_H : ENNReal.ofReal ((p : ℝ) * H) ≤ reciprocalSum (kempnerSet p) :=
    le_of_tendsto hlim (Eventually.of_forall hM_bound)
  have hlog_le : (p : ℝ) * (Real.log (p : ℝ) - 1) ≤ (p : ℝ) * H :=
    mul_le_mul_of_nonneg_left (harmonic_sum_ge_log_sub_one hp) (by positivity)
  exact le_trans (ENNReal.ofReal_le_ofReal hlog_le) hle_H

end GerverProof

/--
Gerver [Ge77] proved that $f(k)\geq (1-o(1))k\log k$ as $k\to\infty$.
-/
theorem erdos_169.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((1 - ε) * (k : ℝ) * Real.log k) ≤ f k := by
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hprime := exists_prime_in_interval hδ0 hδ1
  have hlog_tendsto : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_large : ∀ᶠ k : ℕ in atTop,
      2 * (1 - Real.log (1 - δ)) / ε ≤ Real.log (k : ℝ) :=
    hlog_tendsto.eventually (eventually_ge_atTop _)
  have hk_large : ∀ᶠ k : ℕ in atTop, (3 : ℝ) ≤ (1 - δ) * (k : ℝ) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (3 / (1 - δ)))] with k hk
    have h1 : 3 / (1 - δ) ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
    rwa [div_le_iff₀ h1δ_pos, mul_comm] at h1
  filter_upwards [hprime, hlog_large, hk_large] with k ⟨p, hp, hp_lo, hp_hi⟩ hlog_k hk3
  have hp3 : 3 ≤ p := by
    have : (3 : ℝ) < (p : ℝ) := lt_of_le_of_lt hk3 hp_lo
    exact_mod_cast this.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hlog_mono : Real.log ((1 - δ) * (k : ℝ)) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by positivity) hp_lo.le
  have hlog_split : Real.log ((1 - δ) * (k : ℝ)) = Real.log (1 - δ) + Real.log (k : ℝ) :=
    Real.log_mul h1δ_pos.ne' hk_pos.ne'
  have hlog_p_ge : 1 ≤ Real.log (p : ℝ) := by
    have h3 : (Real.exp 1 : ℝ) ≤ (p : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hreal_bound : (1 - ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (p : ℝ) * (Real.log (p : ℝ) - 1) := by
    have hstep1 : (1 - δ) * (k : ℝ) * (Real.log (k : ℝ) + Real.log (1 - δ) - 1) ≤
        (p : ℝ) * (Real.log (p : ℝ) - 1) := by
      have h1 : Real.log (k : ℝ) + Real.log (1 - δ) - 1 ≤ Real.log (p : ℝ) - 1 := by linarith
      have h2 : (1 - δ) * (k : ℝ) * (Real.log (p : ℝ) - 1) ≤ (p : ℝ) * (Real.log (p : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hp_lo.le (by linarith)
      have h3 : (1 - δ) * (k : ℝ) * (Real.log (k : ℝ) + Real.log (1 - δ) - 1) ≤
          (1 - δ) * (k : ℝ) * (Real.log (p : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hstep2 : (1 - ε) * Real.log (k : ℝ) ≤
        (1 - δ) * (Real.log (k : ℝ) + Real.log (1 - δ) - 1) := by
      have hε_log : 1 - Real.log (1 - δ) ≤ (ε / 2) * Real.log (k : ℝ) := by
        have h := (div_le_iff₀ hε).mp hlog_k
        linarith
      have h1δ_le1 : 1 - δ ≤ 1 := by linarith
      have hnonneg : 0 ≤ 1 - Real.log (1 - δ) := by
        have : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1δ_pos.le h1δ_le1
        linarith
      have hprod : (1 - δ) * (1 - Real.log (1 - δ)) ≤ 1 * ((ε / 2) * Real.log (k : ℝ)) :=
        mul_le_mul h1δ_le1 hε_log hnonneg (by norm_num)
      have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
        exact Real.log_nonneg hk1
      nlinarith
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 hk_pos.le
    linarith
  have hrec : ENNReal.ofReal ((p : ℝ) * (Real.log (p : ℝ) - 1)) ≤ reciprocalSum (kempnerSet p) :=
    reciprocalSum_kempnerSet_ge hp3
  have hle_f : reciprocalSum (kempnerSet p) ≤ f k := by
    unfold f
    exact le_iSup_of_le (kempnerSet p)
      (le_iSup_of_le (zero_not_mem_kempnerSet p)
        (le_iSup_of_le (kempnerSet_isAPOfLengthFree hp hp_hi) le_rfl))
  exact le_trans (ENNReal.ofReal_le_ofReal hreal_bound) (le_trans hrec hle_f)

end Erdos169
