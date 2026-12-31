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
# Solution: Erdős Problem 576 (Lower Bound for $\mathrm{ex}(n; Q_3)$)

We prove `Erdos576.erdos_576.variants.lower_bound`:
$$\forall \varepsilon > 0,\ \forall^\infty n : \mathbb{N},\
  \left(\frac{1}{2} - \varepsilon\right) n^{3/2} \le \mathrm{ex}(n; Q_3).$$

## Proof Overview

1. **Erdős–Rényi–Sós / Brown Polarity Graph (`PG2Point`, `polarityGraph`)**:
   For any prime $p$, we represent the $p^2 + p + 1$ points of the projective plane
   $\mathrm{PG}(2, p)$ explicitly by normalized homogeneous coordinates
   $[1 : a : b]$, $[0 : 1 : b]$, $[0 : 0 : 1]$ over $\mathbb{F}_p$. Two distinct points
   are joined by an edge iff their dot product vanishes.
   - Using the vector triple-product identity $(x \times y) \times z = (x \cdot z) y - (y \cdot z) x$,
     any two distinct points have at most one common neighbor.
   - Since the 3-cube $Q_3$ contains a $C_4$ (hence two distinct vertices with two distinct
     common neighbors), the polarity graph (and its embedding into `Fin n` with isolated
     vertices) is $Q_3$-free.
   - Every point has $p + 1$ orthogonal points in $\mathrm{PG}(2, p)$, hence degree at least $p$,
     so by the handshaking lemma $2 |E| \ge (p^2 + p + 1) p \ge p^3$.

2. **Primes in Short Intervals (`exists_prime_in_interval`)**:
   From the self-contained Prime Number Theorem (`Erdos576.PNT.tendsto_theta_div_self`),
   for every $\delta \in (0, 1)$ and all sufficiently large $x$, there is a prime
   $p \in ((1 - \delta) x, x]$.

3. **Asymptotic Assembly (`erdos_576.variants.lower_bound`)**:
   Choosing $x = \sqrt{n} - 1$ gives a prime $p$ with $p^2 + p + 1 \le n$ and
   $p \ge (1 - \delta)^2 \sqrt{n}$, yielding
   $\mathrm{ex}(n; Q_3) \ge \frac{1}{2} p^3 \ge (1/2 - \varepsilon) n^{3/2}$.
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
open scoped Finset

section PolarityGraph

/-- Explicit canonical representatives for the $p^2 + p + 1$ points of $\mathrm{PG}(2, p)$:
affine points $[1 : a : b]$, points on the line at infinity $[0 : 1 : b]$, and $[0 : 0 : 1]$. -/
private inductive PG2Point (p : ℕ) : Type
  | aff (a b : ZMod p)
  | inf (b : ZMod p)
  | apex
  deriving DecidableEq

private def pg2Equiv (p : ℕ) : PG2Point p ≃ (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit where
  toFun
    | .aff a b => Sum.inl (a, b)
    | .inf b => Sum.inr (Sum.inl b)
    | .apex => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (a, b) => .aff a b
    | Sum.inr (Sum.inl b) => .inf b
    | Sum.inr (Sum.inr ()) => .apex
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩ | b | ⟨⟩ <;> rfl

private instance (p : ℕ) [NeZero p] : Fintype (PG2Point p) :=
  Fintype.ofEquiv _ (pg2Equiv p).symm

private lemma card_pg2Point (p : ℕ) [NeZero p] :
    Fintype.card (PG2Point p) = p * p + p + 1 := by
  rw [Fintype.card_congr (pg2Equiv p)]
  simp [Fintype.card_sum, Fintype.card_prod, ZMod.card]
  omega

/-- Canonical nonzero representative vector in $\mathbb{F}_p^3$. -/
private def pg2Vec {p : ℕ} : PG2Point p → Fin 3 → ZMod p
  | .aff a b => ![1, a, b]
  | .inf b => ![0, 1, b]
  | .apex => ![0, 0, 1]

/-- Standard dot product in $\mathbb{F}_p^3$. -/
private def dot3 {p : ℕ} (x y : Fin 3 → ZMod p) : ZMod p :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

private lemma dot3_comm {p : ℕ} (x y : Fin 3 → ZMod p) : dot3 x y = dot3 y x := by
  simp only [dot3]; ring

/-- Standard cross product in $\mathbb{F}_p^3$. -/
private def cross3 {p : ℕ} (x y : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Distinct points of $\mathrm{PG}(2, p)$ have linearly independent representatives,
hence a nonzero cross product. -/
private lemma cross3_ne_zero_of_ne {p : ℕ} [Fact p.Prime] {u v : PG2Point p} (huv : u ≠ v) :
    cross3 (pg2Vec u) (pg2Vec v) ≠ 0 := by
  intro h
  have h0 : cross3 (pg2Vec u) (pg2Vec v) 0 = 0 := by rw [h]; rfl
  have h1 : cross3 (pg2Vec u) (pg2Vec v) 1 = 0 := by rw [h]; rfl
  have h2 : cross3 (pg2Vec u) (pg2Vec v) 2 = 0 := by rw [h]; rfl
  cases u <;> cases v <;> simp [cross3, pg2Vec] at h0 h1 h2
  · exact huv (by rw [sub_eq_zero.mp h2, sub_eq_zero.mp h1])
  · exact huv (by rw [sub_eq_zero.mp h0])
  · exact huv rfl

/-- Vector triple-product identity: if $z \perp x$ and $z \perp y$, then $(x \times y) \times z = 0$. -/
private lemma cross3_cross3_eq_zero {p : ℕ} (x y z : Fin 3 → ZMod p)
    (hx : dot3 x z = 0) (hy : dot3 y z = 0) :
    cross3 (cross3 x y) z = 0 := by
  funext i
  fin_cases i
  · change (x 2 * y 0 - x 0 * y 2) * z 2 - (x 0 * y 1 - x 1 * y 0) * z 1 = 0
    simp only [dot3] at hx hy
    linear_combination y 0 * hx - x 0 * hy
  · change (x 0 * y 1 - x 1 * y 0) * z 0 - (x 1 * y 2 - x 2 * y 1) * z 2 = 0
    simp only [dot3] at hx hy
    linear_combination y 1 * hx - x 1 * hy
  · change (x 1 * y 2 - x 2 * y 1) * z 1 - (x 2 * y 0 - x 0 * y 2) * z 0 = 0
    simp only [dot3] at hx hy
    linear_combination y 2 * hx - x 2 * hy

/-- If $c \times x = 0$, then $c_i x_j = c_j x_i$ for all $i, j \in \mathrm{Fin}\, 3$. -/
private lemma mul_eq_of_cross3_eq_zero {p : ℕ} {c x : Fin 3 → ZMod p} (hx : cross3 c x = 0)
    (i j : Fin 3) : c i * x j = c j * x i := by
  have h0 : c 1 * x 2 - c 2 * x 1 = 0 := by
    have := congrFun hx 0; simpa [cross3] using this
  have h1 : c 2 * x 0 - c 0 * x 2 = 0 := by
    have := congrFun hx 1; simpa [cross3] using this
  have h2 : c 0 * x 1 - c 1 * x 0 = 0 := by
    have := congrFun hx 2; simpa [cross3] using this
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination h2
  · linear_combination -h1
  · linear_combination -h2
  · linear_combination h0
  · linear_combination h1
  · linear_combination -h0

/-- If $c \ne 0$ in $\mathbb{F}_p^3$ and $c \times x = c \times y = 0$, then $x \times y = 0$. -/
private lemma cross3_eq_zero_of_cross3_eq_zero {p : ℕ} [Fact p.Prime]
    {c x y : Fin 3 → ZMod p} (hc : c ≠ 0) (hx : cross3 c x = 0) (hy : cross3 c y = 0) :
    cross3 x y = 0 := by
  have hx' := mul_eq_of_cross3_eq_zero hx
  have hy' := mul_eq_of_cross3_eq_zero hy
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, c k ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hmul : ∀ a b : Fin 3, x a * y b - x b * y a = 0 := by
    intro a b
    apply mul_left_cancel₀ hk
    rw [mul_zero]
    have h1 := hx' k a
    have h2 := hx' k b
    have h3 := hy' k a
    have h4 := hy' k b
    calc c k * (x a * y b - x b * y a)
        = (c k * x a) * y b - (c k * x b) * y a := by ring
      _ = (c a * x k) * y b - (c b * x k) * y a := by rw [h1, h2]
      _ = x k * (c a * y b - c b * y a) := by ring
      _ = 0 := by
        have hck : c k * (c a * y b - c b * y a) = c k * 0 := by
          calc c k * (c a * y b - c b * y a)
              = c a * (c k * y b) - c b * (c k * y a) := by ring
            _ = c a * (c b * y k) - c b * (c a * y k) := by rw [h4, h3]
            _ = c k * 0 := by ring
        rw [mul_left_cancel₀ hk hck, mul_zero]
  funext i
  fin_cases i
  · exact hmul 1 2
  · exact hmul 2 0
  · exact hmul 0 1

/-- The Erdős–Rényi–Sós / Brown polarity graph on $\mathrm{PG}(2, p)$. -/
private def polarityGraph (p : ℕ) : SimpleGraph (PG2Point p) where
  Adj u v := u ≠ v ∧ dot3 (pg2Vec u) (pg2Vec v) = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, (dot3_comm _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (p : ℕ) : DecidableRel (polarityGraph p).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ dot3 (pg2Vec u) (pg2Vec v) = 0))

/-- Any two distinct vertices in `polarityGraph p` have at most one common neighbor. -/
private lemma polarityGraph_common_neighbor_unique {p : ℕ} [Fact p.Prime]
    {u v w₁ w₂ : PG2Point p} (huv : u ≠ v)
    (hu₁ : (polarityGraph p).Adj u w₁) (hv₁ : (polarityGraph p).Adj v w₁)
    (hu₂ : (polarityGraph p).Adj u w₂) (hv₂ : (polarityGraph p).Adj v w₂) :
    w₁ = w₂ := by
  by_contra hw
  have hc : cross3 (pg2Vec u) (pg2Vec v) ≠ 0 := cross3_ne_zero_of_ne huv
  have h₁ : cross3 (cross3 (pg2Vec u) (pg2Vec v)) (pg2Vec w₁) = 0 :=
    cross3_cross3_eq_zero _ _ _ hu₁.2 hv₁.2
  have h₂ : cross3 (cross3 (pg2Vec u) (pg2Vec v)) (pg2Vec w₂) = 0 :=
    cross3_cross3_eq_zero _ _ _ hu₂.2 hv₂.2
  exact cross3_ne_zero_of_ne hw (cross3_eq_zero_of_cross3_eq_zero hc h₁ h₂)

/-- Every point of $\mathrm{PG}(2, p)$ is orthogonal to at least $p + 1$ points of $\mathrm{PG}(2, p)$. -/
private lemma card_ortho_ge (p : ℕ) [Fact p.Prime] (u : PG2Point p) :
    p + 1 ≤ #{v : PG2Point p | dot3 (pg2Vec u) (pg2Vec v) = 0} := by
  have hcard : Fintype.card (Option (ZMod p)) = p + 1 := by
    simp [Fintype.card_option, ZMod.card]
  suffices ∃ f : Option (ZMod p) → PG2Point p,
      Function.Injective f ∧ ∀ x, dot3 (pg2Vec u) (pg2Vec (f x)) = 0 by
    obtain ⟨f, hf_inj, hf_ortho⟩ := this
    rw [← hcard, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn f (fun x _ => ?_) (fun x _ y _ h => hf_inj h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ortho x⟩
  cases u with
  | apex =>
    refine ⟨fun x => match x with | none => .inf 0 | some a => .aff a 0, ?_, ?_⟩
    · intro x y h
      cases x <;> cases y <;> simp at h ⊢
      exact h
    · intro x
      cases x <;> simp [dot3, pg2Vec]
  | inf b =>
    by_cases hb : b = 0
    · subst hb
      refine ⟨fun x => match x with | none => .apex | some c => .aff 0 c, ?_, ?_⟩
      · intro x y h
        cases x <;> cases y <;> simp at h ⊢
        exact h
      · intro x
        cases x <;> simp [dot3, pg2Vec]
    · refine ⟨fun x => match x with | none => .inf (-b⁻¹) | some c => .aff (-b * c) c, ?_, ?_⟩
      · intro x y h
        cases x <;> cases y <;> simp at h ⊢
        exact h.2
      · intro x
        cases x with
        | none =>
          simp only [dot3, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, mul_neg,
            mul_inv_cancel₀ hb, add_neg_cancel]
        | some c =>
          simp only [dot3, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring
  | aff a b =>
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        refine ⟨fun x => match x with | none => .apex | some d => .inf d, ?_, ?_⟩
        · intro x y h
          cases x <;> cases y <;> simp at h ⊢
          exact h
        · intro x
          cases x <;> simp [dot3, pg2Vec]
      · refine ⟨fun x => match x with | none => .inf 0 | some c => .aff c (-b⁻¹), ?_, ?_⟩
        · intro x y h
          cases x <;> cases y <;> simp at h ⊢
          exact h
        · intro x
          cases x with
          | none => simp [dot3, pg2Vec]
          | some c =>
            simp only [dot3, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, zero_mul, add_zero,
              mul_neg, mul_inv_cancel₀ hb, add_neg_cancel]
    · by_cases hb : b = 0
      · subst hb
        refine ⟨fun x => match x with | none => .apex | some d => .aff (-a⁻¹) d, ?_, ?_⟩
        · intro x y h
          cases x <;> cases y <;> simp at h ⊢
          exact h
        · intro x
          cases x with
          | none => simp [dot3, pg2Vec]
          | some d =>
            simp only [dot3, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, zero_mul, add_zero,
              mul_neg, mul_inv_cancel₀ ha, add_neg_cancel]
      · refine ⟨fun x => match x with
            | none => .inf (-a * b⁻¹)
            | some d => .aff (-a⁻¹ * (1 + b * d)) d, ?_, ?_⟩
        · intro x y h
          cases x <;> cases y <;> simp at h ⊢
          exact h.2
        · intro x
          cases x with
          | none =>
            simp only [dot3, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add]
            calc a + b * (-a * b⁻¹) = a - a * (b * b⁻¹) := by ring
              _ = a - a * 1 := by rw [mul_inv_cancel₀ hb]
              _ = 0 := by ring
          | some d =>
            simp only [dot3, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
            calc 1 + a * (-a⁻¹ * (1 + b * d)) + b * d
                = 1 - (a * a⁻¹) * (1 + b * d) + b * d := by ring
              _ = 1 - 1 * (1 + b * d) + b * d := by rw [mul_inv_cancel₀ ha]
              _ = 0 := by ring

/-- Every vertex of `polarityGraph p` has degree at least $p$. -/
private lemma polarityGraph_degree_ge (p : ℕ) [Fact p.Prime] (u : PG2Point p) :
    p ≤ (polarityGraph p).degree u := by
  let S : Finset (PG2Point p) := Finset.univ.filter fun v => dot3 (pg2Vec u) (pg2Vec v) = 0
  have hsub : S.erase u ⊆ (polarityGraph p).neighborFinset u := by
    intro v hv
    rw [Finset.mem_erase, Finset.mem_filter] at hv
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨hv.1.symm, hv.2.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 : #S - 1 ≤ #(S.erase u) := Finset.pred_card_le_card_erase
  have h3 : p + 1 ≤ #S := card_ortho_ge p u
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  omega

/-- The polarity graph on $\mathrm{PG}(2, p)$ has at least $p^3 / 2$ edges. -/
private lemma polarityGraph_twice_edges_ge (p : ℕ) [Fact p.Prime] :
    p ^ 3 ≤ 2 * #(polarityGraph p).edgeFinset := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hsum : ∑ _u : PG2Point p, p ≤ ∑ u : PG2Point p, (polarityGraph p).degree u :=
    Finset.sum_le_sum fun u _ => polarityGraph_degree_ge p u
  rw [Finset.sum_const, Finset.card_univ, card_pg2Point, smul_eq_mul] at hsum
  nlinarith

/-- Any graph where two distinct vertices have at most one common neighbor is $Q_3$-free. -/
private lemma hypercube3_free_of_common_neighbor_unique {V : Type*} {G : SimpleGraph V}
    (hG : ∀ {u v w₁ w₂ : V}, u ≠ v → G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂) :
    (hypercube 3).Free G := by
  rintro ⟨f⟩
  let a : Fin 3 → Bool := ![false, false, false]
  let b : Fin 3 → Bool := ![true, true, false]
  let c₁ : Fin 3 → Bool := ![true, false, false]
  let c₂ : Fin 3 → Bool := ![false, true, false]
  have hab : a ≠ b := by decide
  have hc12 : c₁ ≠ c₂ := by decide
  have hac1 : (hypercube 3).Adj a c₁ := by decide
  have hbc1 : (hypercube 3).Adj b c₁ := by decide
  have hac2 : (hypercube 3).Adj a c₂ := by decide
  have hbc2 : (hypercube 3).Adj b c₂ := by decide
  have heq : f c₁ = f c₂ :=
    hG (f.injective.ne hab) (f.toHom.map_rel hac1) (f.toHom.map_rel hbc1)
      (f.toHom.map_rel hac2) (f.toHom.map_rel hbc2)
  exact hc12 (f.injective heq)

/-- If $p$ is prime and $p^2 + p + 1 \le n$, then $p^3 \le 2 \cdot \mathrm{ex}(n; Q_3)$. -/
private lemma prime_cube_le_two_mul_extremalNumber {p n : ℕ} (hp : p.Prime)
    (hle : p * p + p + 1 ≤ n) :
    p ^ 3 ≤ 2 * extremalNumber n (hypercube 3) := by
  have : Fact p.Prime := ⟨hp⟩
  let ι : PG2Point p ↪ Fin n :=
    (Fintype.equivFin (PG2Point p)).toEmbedding.trans
      (Fin.castLEEmb (by rw [card_pg2Point]; exact hle))
  let G : SimpleGraph (Fin n) := (polarityGraph p).map ι
  classical
  have hfree : (hypercube 3).Free G := by
    apply hypercube3_free_of_common_neighbor_unique
    intro u v w₁ w₂ huv hu₁ hv₁ hu₂ hv₂
    rcases hu₁ with ⟨_, a₁, b₁, ha₁b₁, rfl, rfl⟩
    rcases hv₁ with ⟨_, a₂, b₂, ha₂b₂, rfl, hb₂⟩
    rcases hu₂ with ⟨_, a₃, b₃, ha₃b₃, ha₃, rfl⟩
    rcases hv₂ with ⟨_, a₄, b₄, ha₄b₄, ha₄, hb₄⟩
    have h_b2 : b₂ = b₁ := ι.injective hb₂
    have h_a3 : a₃ = a₁ := ι.injective ha₃
    have h_a4 : a₄ = a₂ := ι.injective ha₄
    have h_b4 : b₄ = b₃ := ι.injective hb₄
    subst h_b2; rw [h_a3] at ha₃b₃; rw [h_a4, h_b4] at ha₄b₄
    have ha12 : a₁ ≠ a₂ := fun h => huv (congrArg ι h)
    exact congrArg ι (polarityGraph_common_neighbor_unique ha12 ha₁b₁ ha₂b₂ ha₃b₃ ha₄b₄)
  have hedge : #(polarityGraph p).edgeFinset ≤ #G.edgeFinset := by
    refine Finset.card_le_card_of_injOn (Sym2.map ι) (fun e he => ?_)
      (fun x _ y _ h => Sym2.map.injective ι.injective h)
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ x y =>
      exact ⟨ι.injective.ne he.1, x, y, he, rfl, rfl⟩
  have hmax : #G.edgeFinset ≤ extremalNumber n (hypercube 3) := by
    simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  have hpol := polarityGraph_twice_edges_ge p
  omega

end PolarityGraph

section PrimeInInterval

/-- From PNT ($\vartheta(x) / x \to 1$), for every $\delta \in (0, 1)$ and all sufficiently large
$x$, there exists a prime $p \in ((1 - \delta) x, x]$. -/
private lemma exists_prime_in_interval {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - δ) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hθ := Erdos576.PNT.tendsto_theta_div_self
  have h1 : ∀ᶠ x : ℝ in atTop, 1 - δ / 2 < Chebyshev.theta x / x :=
    (hθ.eventually (Ioi_mem_nhds (by linarith : (1 - δ / 2 : ℝ) < 1)))
  have h2 : ∀ᶠ x : ℝ in atTop,
      Chebyshev.theta ((1 - δ) * x) / ((1 - δ) * x) < 1 + δ / 2 := by
    have hmul : Tendsto (fun x : ℝ => (1 - δ) * x) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_id
    exact (hθ.comp hmul).eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ / 2))
  filter_upwards [h1, h2, eventually_gt_atTop (0 : ℝ)] with x hx1 hx2 hxpos
  have hx1_pos : 0 < (1 - δ) * x := mul_pos (by linarith) hxpos
  have hlt1 : Chebyshev.theta ((1 - δ) * x) < (1 + δ / 2) * ((1 - δ) * x) :=
    (div_lt_iff₀ hx1_pos).mp hx2
  have hlt2 : (1 - δ / 2) * x < Chebyshev.theta x :=
    (lt_div_iff₀ hxpos).mp hx1
  have hgap : (1 + δ / 2) * ((1 - δ) * x) < (1 - δ / 2) * x := by
    have : (1 - δ / 2) * x - (1 + δ / 2) * ((1 - δ) * x) = δ ^ 2 / 2 * x := by ring
    have hsq : 0 < δ ^ 2 / 2 * x := by positivity
    linarith
  have hθ_lt : Chebyshev.theta ((1 - δ) * x) < Chebyshev.theta x := lt_trans (lt_trans hlt1 hgap) hlt2
  by_contra hno
  push Not at hno
  have hsub : (Finset.filter Nat.Prime (Finset.Iic ⌊x⌋₊)) ⊆
      (Finset.filter Nat.Prime (Finset.Iic ⌊(1 - δ) * x⌋₊)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    refine ⟨?_, hp.2⟩
    have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff hxpos.le).mp hp.1
    have hple : (p : ℝ) ≤ (1 - δ) * x := by
      by_contra hgt
      push Not at hgt
      exact absurd hpx (not_le.mpr (hno p hp.2 hgt))
    exact (Nat.le_floor_iff hx1_pos.le).mpr hple
  have hle : Chebyshev.theta x ≤ Chebyshev.theta ((1 - δ) * x) := by
    simp only [Chebyshev.theta]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    rw [Finset.mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  linarith

end PrimeInInterval

/--
Erdős and Simonovits [ErSi70] proved that
$(1/2+o(1))n^{3/2}\leq\mathrm{ex}(n;Q_3)$.
-/
theorem erdos_576.variants.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (extremalNumber n (hypercube 3) : ℝ) := by
  intro ε hε
  by_cases hε_half : 1 / 2 ≤ ε
  · filter_upwards with n
    have h1 : (1 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact h1.trans (Nat.cast_nonneg _)
  · push Not at hε_half
    set δ : ℝ := ε / 4 with hδ_def
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 / 8 := by linarith
    have hprime := exists_prime_in_interval hδ0 (by linarith : δ < 1)
    have hsqrt_sub : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) - 1) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hprime_n : ∀ᶠ n : ℕ in atTop,
        ∃ p : ℕ, p.Prime ∧ (1 - δ) * (Real.sqrt (n : ℝ) - 1) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.sqrt (n : ℝ) - 1 :=
      hsqrt_sub.eventually hprime
    have hlarge_n : ∀ᶠ n : ℕ in atTop, 1 / δ ≤ Real.sqrt (n : ℝ) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (1 / δ))
    filter_upwards [hprime_n, hlarge_n, eventually_ge_atTop 1] with n ⟨p, hp, hp_lo, hp_hi⟩ hsqrt_ge hn1
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsqrt_pos : 1 ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      linarith
    -- Show p^2 + p + 1 ≤ n
    have hle_real : ((p * p + p + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos
      have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    have hle : p * p + p + 1 ≤ n := by exact_mod_cast hle_real
    have hex : (p : ℝ) ^ 3 ≤ 2 * (extremalNumber n (hypercube 3) : ℝ) := by
      exact_mod_cast prime_cube_le_two_mul_extremalNumber hp hle
    -- Show (1 - δ)^2 * √n ≤ p
    have h1_le : 1 ≤ δ * Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ hδ0] at hsqrt_ge
      linarith
    have hsub_ge : (1 - δ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) - 1 := by linarith
    have hp_ge : (1 - δ) ^ 2 * Real.sqrt (n : ℝ) ≤ (p : ℝ) := by
      have : (1 - δ) * ((1 - δ) * Real.sqrt (n : ℝ)) ≤ (1 - δ) * (Real.sqrt (n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hsub_ge (by linarith)
      linarith
    -- Show (1 - δ)^6 ≥ 1 - 6δ ≥ 1 - 2ε
    have hpow6 : 1 - 2 * ε ≤ (1 - δ) ^ 6 := by
      have h2 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith
      have h3 : 1 - 6 * δ ≤ (1 - 2 * δ) ^ 3 := by
        have : (1 - 2 * δ) ^ 3 - (1 - 6 * δ) = 4 * δ ^ 2 * (3 - 2 * δ) := by ring
        nlinarith
      have h6 : (1 - 2 * δ) ^ 3 ≤ ((1 - δ) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h2 3
      have h6' : ((1 - δ) ^ 2) ^ 3 = (1 - δ) ^ 6 := by ring
      linarith
    -- Show (√n)^3 = n^(3/2)
    have hsqrt_cube : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos]
      norm_num
    have hcube_ge : (1 - 2 * ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) ^ 3 := by
      have h1 : ((1 - δ) ^ 2 * Real.sqrt (n : ℝ)) ^ 3 ≤ (p : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hp_ge 3
      have h2 : ((1 - δ) ^ 2 * Real.sqrt (n : ℝ)) ^ 3 = (1 - δ) ^ 6 * (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [mul_pow, ← pow_mul, hsqrt_cube]
      have h3 : (1 - 2 * ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (1 - δ) ^ 6 * (n : ℝ) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow6 (Real.rpow_nonneg hn_pos _)
      linarith
    linarith

end Erdos576
