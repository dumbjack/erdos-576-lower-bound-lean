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
# Challenge: Erdős Problem 576 (Lower Bound for $\mathrm{ex}(n; Q_3)$)

Statement extracted verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/576.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean`), using pure Mathlib.

*References:*
- [erdosproblems.com/576](https://www.erdosproblems.com/576)
- [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*.
  Combinatorial theory and its applications, I-III (1970), 377-390.
- [ERS66] Erdős, P., Rényi, A., and Sós, V. T., *On a problem of graph theory*.
  Studia Sci. Math. Hungar. 1 (1966), 215-235.
- [Br66] Brown, W. G., *On graphs that do not contain a Thomsen graph*.
  Canad. Math. Bull. 9 (1966), 281-285.
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm := ⟨fun _ _ h => (congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)).trans h⟩
  loopless := ⟨fun _ h => Nat.zero_ne_one
    ((congrArg Finset.card (Finset.filter_eq_empty_iff.mpr fun _ _ => not_not.mpr rfl)).symm.trans h)⟩

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

@[simp]
theorem hypercube_adj {n : ℕ} {u v : Fin n → Bool} :
    (hypercube n).Adj u v ↔ #{i | u i ≠ v i} = 1 := Iff.rfl

end SimpleGraph

namespace Erdos576

open Asymptotics Filter SimpleGraph

/--
Erdős and Simonovits [ErSi70] proved that
$(1/2+o(1))n^{3/2}\leq\mathrm{ex}(n;Q_3)$.
-/
theorem erdos_576.variants.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (extremalNumber n (hypercube 3) : ℝ) := by
  sorry

end Erdos576
