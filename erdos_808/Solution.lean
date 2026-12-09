/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 znhjsnb.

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
# Erdős Problem 808 (Positive Integers Disproof) (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/808.lean`
-/

@[expose] public section

namespace Erdos808

/-- The values of the symmetric operation `op` along the edges of the graph `G`: the set of all
`op u v` with `{u, v}` an edge of `G`. -/
def edgeValues {V R : Type*} [Fintype V] [DecidableEq R]
    (op : V → V → R) (hop : ∀ u v, op u v = op v u)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset R :=
  G.edgeFinset.image (Sym2.lift ⟨op, hop⟩)

/-- `edgeSums a G` is $A +_G A = \{ a_u + a_v : \{u, v\} \in E(G) \}$, where vertex `u` of `G`
carries the label `a u`. -/
def edgeSums {V R : Type*} [Fintype V] [DecidableEq R] [AddCommMagma R]
    (a : V → R) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset R :=
  edgeValues (fun u v ↦ a u + a v) (fun u v ↦ add_comm (a u) (a v)) G

/-- `edgeProducts a G` is $A \cdot_G A = \{ a_u a_v : \{u, v\} \in E(G) \}$. -/
def edgeProducts {V R : Type*} [Fintype V] [DecidableEq R] [CommMagma R]
    (a : V → R) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset R :=
  edgeValues (fun u v ↦ a u * a v) (fun u v ↦ mul_comm (a u) (a v)) G

private theorem mem_edgeValues_iff {V R : Type*} [Fintype V] [DecidableEq R]
    (op : V → V → R) (hop : ∀ u v, op u v = op v u)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : R) :
    r ∈ edgeValues op hop G ↔ ∃ u v, G.Adj u v ∧ r = op u v := by
  constructor
  · intro hr
    obtain ⟨e, he, her⟩ := Finset.mem_image.mp hr
    induction e using Sym2.inductionOn with
    | _ u v =>
        refine ⟨u, v, ?_, ?_⟩
        · simpa using he
        · simpa [Sym2.lift_mk] using her.symm
  · rintro ⟨u, v, huv, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨s(u, v), ?_, by simp [Sym2.lift_mk]⟩
    simpa

theorem erdos_808.variants.positive :
    ¬ ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (a : V ↪ ℕ), (∀ v, 0 < a v) →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V →
          (Fintype.card V : ℝ) ^ (1 + c) ≤ (G.edgeFinset.card : ℝ) →
          (Fintype.card V : ℝ) ^ (1 + c - ε) ≤
            max ((edgeSums a G).card : ℝ) ((edgeProducts a G).card : ℝ) := by
  classical
  intro H
  specialize H (2 / 3) (by norm_num) (1 / 12) (by norm_num)
  obtain ⟨n, hn⟩ := H
  revert hn
  let t := n + 1
  let x := 2 * t
  let k := 4 * t ^ 3
  let l := (2 * k) ^ 3
  let V := (Fin k × Bool) × Fin l
  have hV : Fintype.card V = x ^ 12 := by simp [V, x, l, k] <;> ring
  have hx : 1 < x := by dsimp [x, t]; omega
  have hlarge : n ≤ Fintype.card V := by
    rw [hV, pow_succ x 11]
    calc
      n ≤ 1 * x := by dsimp [x, t]; omega
      _ ≤ x ^ 11 * x := Nat.mul_le_mul_right x (pow_pos (by omega : 0 < x) 11)
  have hthreshold : x ^ 20 ≤ k * l ^ 2 := by
    calc
      x ^ 20 = (4 * t ^ 2) * l ^ 2 := by dsimp [x, l, k]; ring
      _ ≤ _ := Nat.mul_le_mul_right (l ^ 2) (by dsimp [k, t]; ring_nf <;> omega)
  have hgap : l ^ 2 < x ^ 19 := by
    rw [show l ^ 2 = x ^ 18 by dsimp [l, k, x]; ring, pow_succ x 18]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx (pow_pos (by omega : 0 < x) 18)
  have hpow (r : ℝ) (m : ℕ) (hm : (12 : ℝ) * r = m) :
      (Fintype.card V : ℝ) ^ r = (x : ℝ) ^ m := by
    have hm' : ((12 : ℕ) : ℝ) * r = (m : ℝ) := by
      simpa only [Nat.cast_ofNat] using hm
    rw [hV, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x),
      hm', Real.rpow_natCast]
  have hlowerR {s : ℕ} (hs : x ^ 20 ≤ s) :
      (Fintype.card V : ℝ) ^ (1 + (2 : ℝ) / 3) ≤ (s : ℝ) := by
    rw [hpow (1 + 2 / 3) 20 (by norm_num)]
    exact_mod_cast hs
  have hupperR {s : ℕ} (hs : s ≤ l ^ 2) :
      (s : ℝ) ≤ (l : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast hs
  have hstrictR : (l : ℝ) ^ (2 : ℕ) <
      (Fintype.card V : ℝ) ^ (1 + (2 : ℝ) / 3 - 1 / 12) := by
    rw [hpow (1 + 2 / 3 - 1 / 12) 19 (by norm_num)]
    exact_mod_cast hgap
  let p (i : Fin k) := i.val + 2
  let d := Nat.factorial (k + 1)
  let q (i : Fin k) := d / p i
  have hd : 0 < d := Nat.factorial_pos _
  have hp (i : Fin k) : 2 ≤ p i ∧ p i ≤ k + 1 := by
    have := i.isLt
    constructor <;> dsimp [p] <;> omega
  have hq (i : Fin k) : q i * p i = d :=
    Nat.div_mul_cancel (Nat.dvd_factorial (by have := (hp i).1; omega) (hp i).2)
  have hq0 (i : Fin k) : q i ≠ 0 := fun h =>
    hd.ne' (by simpa only [h, zero_mul] using (hq i).symm)
  have hsmall (i : Fin k) : q i ≤ d := Nat.div_le_self _ _
  have hbig (i : Fin k) : d < d * p i := by
    have := Nat.mul_le_mul_left d (hp i).1
    omega
  let w (j : Fin k × Bool) := if j.2 then q j.1 else d * p j.1
  have winj : Function.Injective w := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hij (e : p i = p j) : i = j := Fin.ext (by dsimp [p] at e; omega)
    cases b <;> cases c
    · exact Prod.ext (hij (mul_left_cancel₀ hd.ne' h)) rfl
    · exact False.elim (not_le_of_gt (hbig i) (h.le.trans (hsmall j)))
    · exact False.elim (not_le_of_gt (hbig j) (h.symm.le.trans (hsmall i)))
    · have e : q i = q j := h
      have he : q i * p i = q i * p j := by rw [hq i, e, hq j]
      exact Prod.ext (hij (mul_left_cancel₀ (hq0 i) he)) rfl
  have wpos (j : Fin k × Bool) : 0 < w j := by
    rcases j with ⟨i, b⟩
    cases b
    · exact hd.trans (hbig i)
    · exact Nat.pos_of_ne_zero (hq0 i)
  let B := Finset.univ.sup w + 1
  let z (u : Fin l) := B * u.val + 1
  have hmod (j) (u : Fin l) : (w j * z u) % B = w j := by
    have hj : w j < B := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))
    rw [show w j * z u = w j + B * (w j * u.val) by dsimp [z]; ring]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hj]
  have zinj : Function.Injective z := by
    intro u v h
    exact Fin.ext (mul_left_cancel₀ (Nat.succ_ne_zero _ : B ≠ 0) (Nat.succ.inj h))
  let a : V ↪ ℕ := ⟨fun v => w v.1 * z v.2, by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    change w i * z u = w j * z v at h
    have e : w i = w j := by simpa only [hmod] using congrArg (fun s : ℕ => s % B) h
    rw [e] at h
    exact Prod.ext (winj e) (zinj (mul_left_cancel₀ (wpos j).ne' h))⟩
  have ha (v : V) : 0 < a v := Nat.mul_pos (wpos v.1) (Nat.succ_pos _)
  let L (i : Fin k) (u : Fin l) : V := ((i, false), u)
  let R (i : Fin k) (v : Fin l) : V := ((i, true), v)
  have hLR (i j : Fin k) (u v : Fin l) : L i u ≠ R j v := by
    intro h
    have hb : false = true := congrArg (fun y : V => y.1.2) h
    cases hb
  let G := SimpleGraph.fromRel fun (s t : V) => ∃ i u v, s = L i u ∧ t = R i v
  have adj (i u v) : G.Adj (L i u) (R i v) :=
    ⟨hLR i i u v, Or.inl ⟨i, u, v, rfl, rfl⟩⟩
  let E (s : Fin k × Fin l × Fin l) : ↥G.edgeFinset :=
    ⟨s(L s.1 s.2.1, R s.1 s.2.2), by simpa using adj s.1 s.2.1 s.2.2⟩
  have hE : Function.Injective E := by
    rintro ⟨i, u, v⟩ ⟨j, u', v'⟩ h
    have e : s(L i u, R i v) = s(L j u', R j v') := congrArg Subtype.val h
    have hends (y : V) :
        (y = L i u ∨ y = R i v) ↔ (y = L j u' ∨ y = R j v') := by
      have hm : y ∈ s(L i u, R i v) ↔ y ∈ s(L j u', R j v') := by rw [e]
      first
      | simpa only [Sym2.mem_iff] using hm
      | simpa [Sym2.mem_iff, eq_comm, or_comm] using hm
      | simpa [eq_comm, or_comm] using hm
    have hl := ((hends (L i u)).mp (Or.inl rfl)).resolve_right (hLR i j u v')
    have hr := ((hends (R i v)).mp (Or.inr rfl)).resolve_left (Ne.symm (hLR j i u' v))
    exact Prod.ext (congrArg (fun y : V => y.1.1) hl)
      (Prod.ext (congrArg (fun y : V => y.2) hl) (congrArg (fun y : V => y.2) hr))
  have hedge : k * l ^ 2 ≤ G.edgeFinset.card := by
    have hcount {α : Type} (S : Finset α) (f : (Fin k × Fin l × Fin l) → ↥S)
        (hf : Function.Injective f) : k * l ^ 2 ≤ S.card := by
      calc
        k * l ^ 2 = Fintype.card (Fin k × Fin l × Fin l) := by simp [pow_two]
        _ ≤ Fintype.card ↥S := Fintype.card_le_of_injective f hf
        _ = S.card := Fintype.card_coe S
    exact hcount G.edgeFinset E hE
  let M := ((k + 1) ^ 2 + 1) * l
  have hM : k * M ≤ l ^ 2 := by
    have bound (s : ℕ) : s * ((s + 1) ^ 2 + 1) ≤ (2 * s) ^ 3 := by
      cases s with
      | zero => norm_num
      | succ s =>
        change (s + 1) * ((s + 1 + 1) ^ 2 + 1) ≤ (2 * (s + 1)) ^ 3
        ring_nf <;> omega
    have h : k * ((k + 1) ^ 2 + 1) ≤ l := bound k
    simpa only [M, pow_two, Nat.mul_assoc] using Nat.mul_le_mul_right l h
  have cover {T : Type} [Fintype T] (op : ℕ → ℕ → ℕ) (hc : ∀ s t, op s t = op t s)
      (f : T → ℕ) (hf : ∀ i u v, ∃ t, f t = op (a (L i u)) (a (R i v))) :
      (edgeValues (fun s t => op (a s) (a t)) (fun s t => hc (a s) (a t)) G).card ≤
        Fintype.card T := by
    calc
      _ ≤ (Finset.univ.image f).card := by
        apply Finset.card_le_card
        intro r hr
        rw [mem_edgeValues_iff] at hr
        obtain ⟨s, t, h, rfl⟩ := hr
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rcases h.2 with ⟨i, u, v, rfl, rfl⟩ | ⟨i, u, v, rfl, rfl⟩
        · exact hf i u v
        · rw [hc (a (R i v)) (a (L i u))]
          exact hf i u v
      _ ≤ _ := Finset.card_image_le
  have hs : (edgeSums a G).card ≤ k * M := by
    let f (t : Fin k × Fin M) := q t.1 * (B * t.2.val + p t.1 ^ 2 + 1)
    have h := cover (· + ·) Nat.add_comm f (by
      intro i u v
      have hsq : p i ^ 2 ≤ (k + 1) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul (hp i).2 (hp i).2
      have hb : p i ^ 2 * u.val + v.val < M := by
        simpa only [M, add_mul, one_mul] using
          add_lt_add_of_le_of_lt (Nat.mul_le_mul hsq u.isLt.le) v.isLt
      refine ⟨(i, ⟨_, hb⟩), ?_⟩
      change q i * (B * (p i ^ 2 * u.val + v.val) + p i ^ 2 + 1) =
        d * p i * (B * u.val + 1) + q i * (B * v.val + 1)
      rw [← hq i]
      ring)
    calc
      (edgeSums a G).card ≤ Fintype.card (Fin k × Fin M) := h
      _ = k * M := by simp
  have hprod : (edgeProducts a G).card ≤ l ^ 2 := by
    let f (t : Fin l × Fin l) := d ^ 2 * (z t.1 * z t.2)
    have h := cover (· * ·) Nat.mul_comm f (by
      intro i u v
      refine ⟨(u, v), ?_⟩
      change d ^ 2 * (z u * z v) = (d * p i * z u) * (q i * z v)
      rw [← hq i]
      ring)
    calc
      (edgeProducts a G).card ≤ Fintype.card (Fin l × Fin l) := h
      _ = l ^ 2 := by simp [pow_two]
  intro hn
  have h := hn V a ha G hlarge (hlowerR (hthreshold.trans hedge))
  exact (not_le_of_gt hstrictR) (h.trans (max_le (hupperR (hs.trans hM)) (hupperR hprod)))

end Erdos808
