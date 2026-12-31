/-
Copyright 2026 The Formal Conjectures Authors.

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

/-!
# Challenge: Erdős Problem 169 (Gerver's Lower Bound)

Statement extracted verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/169.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`), using pure Mathlib.

*Reference:*
- J. L. Gerver, *The sum of the reciprocals of a set of integers with no arithmetic
  progression of k terms*, Proc. Amer. Math. Soc. 62 (1977), 211–214.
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

/--
Gerver [Ge77] proved that $f(k)\geq (1-o(1))k\log k$ as $k\to\infty$.
-/
theorem erdos_169.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((1 - ε) * (k : ℝ) * Real.log k) ≤ f k := by
  sorry

end Erdos169
