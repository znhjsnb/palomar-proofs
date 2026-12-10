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
# Conjecture 20.49

by A. Lucchini

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 20.49.

- [DL13] E. Detomi and A. Lucchini, *Probabilistic generation of finite groups with a unique
  minimal normal subgroup*, J. London Math. Soc. (2), 87, no. 3 (2013), 689–706.
-/

@[expose] public section

namespace Kourovka.Problem20_49

/--
Is it true that any finite group contains a $2$-generated subgroup with the same exponent?
-/

/--
Any finite soluble group contains a $2$-generated subgroup with the same exponent.
The notebook records this case as known. It gives no reference for it.
-/
theorem kourovka_20_49.variants.solvable :
    ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G := by
  classical
  have cardLt {D : Type} [Group D] [Finite D] {H K : Subgroup D}
      (h : H < K) : Nat.card H < Nat.card K :=
    Set.ncard_lt_ncard (show (H : Set D) ⊂ (K : Set D) from h) (Set.toFinite _)
  have expSub {D : Type} [Group D] (H : Subgroup D) :
      Monoid.exponent H ∣ Monoid.exponent D := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    exact Subtype.ext (Monoid.pow_exponent_eq_one (x : D))
  have chief (D : Type) [Group D] [Finite D] [Nontrivial D] [Group.IsSolvable D] :
      ∃ N : Subgroup D, N.Normal ∧ N ≠ ⊥ ∧
        (∀ U : Subgroup D, U.Normal → U ≤ N → U ≠ ⊥ → N ≤ U) ∧
        (∀ a b : N, a * b = b * a) ∧ ∃ p : ℕ, p.Prime ∧ ∀ a : N, a ^ p = 1 := by
    obtain ⟨⟨k, hk⟩⟩ := ‹Group.IsSolvable D›
    obtain ⟨j, hj, hz⟩ : ∃ j, derivedSeries D j ≠ ⊥ ∧ derivedSeries D (j + 1) = ⊥ := by
      induction k with
      | zero => exact (top_ne_bot (show (⊤ : Subgroup D) = ⊥ from hk)).elim
      | succ k ih =>
        by_cases h : derivedSeries D k = ⊥
        · exact ih h
        · exact ⟨k, h, hk⟩
    let P (n : ℕ) := ∃ H : Subgroup D, H.Normal ∧ H ≠ ⊥ ∧ H ≤ derivedSeries D j ∧
      Nat.card H = n
    have ex : ∃ n, P n := ⟨_, derivedSeries D j, inferInstance, hj, le_rfl, rfl⟩
    obtain ⟨N, hN, hn, hle, he⟩ := Nat.find_spec ex
    have hmin (U : Subgroup D) (hu : U.Normal) (h : U ≤ N) (hne : U ≠ ⊥) : N ≤ U := by
      by_contra hh
      have hm := Nat.find_min' ex (show P (Nat.card U) from ⟨U, hu, hne, h.trans hle, rfl⟩)
      have hl := cardLt (lt_of_le_not_ge h hh)
      omega
    have comm {a b : D} (ha : a ∈ N) (hb : b ∈ N) : a * b = b * a := by
      have h := Subgroup.commutator_mem_commutator (hle ha) (hle hb)
      change _ ∈ derivedSeries D (j + 1) at h
      rw [hz] at h
      change a * b * a⁻¹ * b⁻¹ = 1 at h
      calc
        a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = b * a := by rw [h, one_mul]
    have hc : 1 < Nat.card N := by simpa using cardLt (bot_lt_iff_ne_bot.mpr hn)
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hc.ne'
    letI : Fact p.Prime := ⟨hp⟩
    letI := Fintype.ofFinite N
    obtain ⟨v, hv⟩ : ∃ v : N, orderOf v = p := by
      apply exists_prime_orderOf_dvd_card
      simpa [Nat.card_eq_fintype_card] using hd
    let U : Subgroup D :=
      { carrier := {a | a ∈ N ∧ a ^ p = 1}
        one_mem' := by simp
        mul_mem' := by
          rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
          exact ⟨N.mul_mem ha hb, by
            rw [(show Commute a b from comm ha hb).mul_pow, ea, eb, one_mul]⟩
        inv_mem' := by
          rintro a ⟨ha, ea⟩
          exact ⟨N.inv_mem ha, by simp [inv_pow, ea]⟩ }
    have hU : U.Normal := ⟨by
      intro a ha g
      refine ⟨hN.conj_mem _ ha.1 _, ?_⟩
      change (MulAut.conj g a) ^ p = 1
      rw [← map_pow, ha.2, map_one]⟩
    have hvU : (v : D) ∈ U :=
      ⟨v.2, congrArg Subtype.val (show v ^ p = 1 by simpa [hv] using pow_orderOf_eq_one v)⟩
    have hNU := hmin U hU (fun _ h => h.1) (by
      intro e
      rw [e] at hvU
      have ev : v = 1 := Subtype.ext hvU
      exact hp.ne_one (by simpa [ev] using hv.symm))
    exact ⟨N, hN, hn, hmin, fun a b => Subtype.ext (comm a.2 b.2),
      p, hp, fun a => Subtype.ext (hNU a.2).2⟩
  have align {D T : Type} [Group D] [Group T] [Finite T] {N : Subgroup D} [N.Normal]
      (comm : ∀ a b : N, a * b = b * a) {p : ℕ} (hp : ∀ a : N, a ^ p = 1)
      [Finite N] (hc : p.Coprime (Nat.card T)) (f g : T →* D)
      (hd : ∀ t, f t * (g t)⁻¹ ∈ N) :
      ∃ u : N, ∀ t, f t = (u : D) * g t * (u : D)⁻¹ := by
    letI := Fintype.ofFinite T
    letI : CommGroup N := { (inferInstance : Group N) with mul_comm := comm }
    let d (t : T) : N := ⟨_, hd t⟩
    let c (t : T) : N →* N := ((MulAut.conj (g t)).toMonoidHom.comp N.subtype).codRestrict
      N (fun a => (inferInstance : N.Normal).conj_mem _ a.2 _)
    have coc (a b : T) : d (a * b) = d a * c a (d b) := by
      apply Subtype.ext
      change f (a * b) * (g (a * b))⁻¹ =
        (f a * (g a)⁻¹) * (g a * (f b * (g b)⁻¹) * (g a)⁻¹)
      rw [map_mul, map_mul]
      group
    let z := ∏ t : T, d t
    have hz (a : T) : z = d a ^ Fintype.card T * c a z := by
      have reindex : (∏ t : T, d (a * t)) = (∏ t : T, d t) :=
        Equiv.prod_comp (Equiv.mulLeft a) d
      calc
        z = (∏ t : T, d (a * t)) := reindex.symm
        _ = _ := by
          simp only [coc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, z,
            map_prod]
    have inj : Function.Injective (fun a : N => a ^ Fintype.card T) := by
      intro a b e
      change a ^ Fintype.card T = b ^ Fintype.card T at e
      have h : (a / b) ^ Fintype.card T = 1 := by simp [div_pow, e]
      have hdvd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (hp (a / b)))
        (orderOf_dvd_iff_pow_eq_one.mpr h)
      have hg : p.gcd (Fintype.card T) = 1 := by simpa [Nat.card_eq_fintype_card] using hc
      rw [hg] at hdvd
      exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective inj z
    change u ^ Fintype.card T = z at hu
    refine ⟨u, fun a => ?_⟩
    have he : d a = u / c a u := by
      apply inj
      change d a ^ Fintype.card T = (u / c a u) ^ Fintype.card T
      rw [div_pow, ← map_pow, hu]
      calc
        d a ^ Fintype.card T = (d a ^ Fintype.card T * c a z) / c a z := by
          simp [div_eq_mul_inv, mul_assoc]
        _ = z / c a z := by rw [← hz a]
    have he' := congrArg (fun w : N => (w : D)) he
    change f a * (g a)⁻¹ = (u : D) / (g a * (u : D) * (g a)⁻¹) at he'
    calc
      f a = (f a * (g a)⁻¹) * g a := by group
      _ = ((u : D) / (g a * (u : D) * (g a)⁻¹)) * g a := by rw [he']
      _ = (u : D) * g a * (u : D)⁻¹ := by simp [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have idx {X Y : Type} [Group X] [Group Y] (f : X →* Y) (hf : Function.Surjective f) :
      f.ker.index = Nat.card Y :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
  have split {X Y : Type} [Group X] [Group Y] [Finite X] (f : X →* Y)
      (hf : Function.Surjective f) (hc : (Nat.card f.ker).Coprime (Nat.card Y)) :
      ∃ s : Y →* X, Function.LeftInverse f s := by
    obtain ⟨C, hC⟩ : ∃ C : Subgroup X, Subgroup.IsComplement' f.ker C := by
      apply Subgroup.exists_right_complement'_of_coprime
      rwa [idx f hf]
    let j := f.comp C.subtype
    have ji : Function.Injective j := by
      intro a b e
      have hn : (a : X) * (b : X)⁻¹ ∈ f.ker := by
        change f ((a : X) * (b : X)⁻¹) = 1
        change f (a : X) = f (b : X) at e
        simp [e]
      have h : ((1 : f.ker), a) = (⟨_, hn⟩, b) := hC.1 (by
        change 1 * (a : X) = ((a : X) * (b : X)⁻¹) * b
        group)
      exact congrArg Prod.snd h
    have js : Function.Surjective j := by
      intro y
      obtain ⟨x, rfl⟩ := hf y
      obtain ⟨⟨a, b⟩, he⟩ := hC.2 x
      change (a : X) * (b : X) = x at he
      refine ⟨b, ?_⟩
      change f (b : X) = f x
      rw [← he, map_mul, show f (a : X) = 1 from a.2, one_mul]
    let e := MulEquiv.ofBijective j ⟨ji, js⟩
    exact ⟨C.subtype.comp e.symm.toMonoidHom, e.apply_symm_apply⟩
  let Hall (D : Type) [Group D] (p : ℕ) : Prop := ∃ U : Subgroup D,
    p.Coprime (Nat.card U) ∧ ∀ {T : Type} [Group T] [Finite T] (b : T →* D),
      p.Coprime (Nat.card T) → ∃ c : D, ∀ t, c * b t * c⁻¹ ∈ U
  let Local (D : Type) [Group D] : Prop := ∀ p : ℕ, p.Prime →
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (i : T →* D) (x : D),
      p.Coprime (Nat.card T) ∧ ∀ L : Subgroup D, (∀ t, i t ∈ L) → x ∈ L → L = ⊤
  let Two (D : Type) [Group D] : Prop := ∃ a b : D,
    ∀ L : Subgroup D, a ∈ L → b ∈ L → L = ⊤
  have aux (n : ℕ) : ∀ (D : Type) [Group D] [Finite D] [Group.IsSolvable D],
      Nat.card D = n → (∀ p : ℕ, p.Prime → Hall D p) ∧ (Local D → Two D) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D _ _ _ hcard
      rcases subsingleton_or_nontrivial D with htr | htr
      · letI := htr
        constructor
        · intro p _
          refine ⟨⊥, by simp, ?_⟩
          intro T _ _ b _
          exact ⟨1, fun t => by simp [Subsingleton.elim (b t) 1]⟩
        · intro _
          exact ⟨1, 1, fun L _ _ => top_unique (fun x _ => by
            rw [Subsingleton.elim x 1]
            exact L.one_mem)⟩
      letI := htr
      obtain ⟨N, hN, hn, hmin, comm, r, hr, hpow⟩ := chief D
      letI := hN
      let Q := D ⧸ N
      let π : D →* Q := QuotientGroup.mk' N
      have sur : Function.Surjective π := QuotientGroup.mk'_surjective N
      have ker (x : D) : π x = 1 ↔ x ∈ N := by
        change x ∈ (QuotientGroup.mk' N).ker ↔ _
        rw [QuotientGroup.ker_mk']
      have diff {x y : D} (e : π x = π y) : x * y⁻¹ ∈ N := (ker _).mp (by simp [e])
      have nc : 1 < Nat.card N := by simpa using cardLt (bot_lt_iff_ne_bot.mpr hn)
      have nq : 0 < Nat.card Q := Nat.card_pos
      have nm : Nat.card Q * Nat.card N = n := N.index_mul_card.trans hcard
      have qlt : Nat.card Q < n := by
        calc
          Nat.card Q = Nat.card Q * 1 := (Nat.mul_one _).symm
          _ < Nat.card Q * Nat.card N := Nat.mul_lt_mul_of_pos_left nc nq
          _ = n := nm
      obtain ⟨hallQ, twoQ⟩ := ih (Nat.card Q) qlt Q rfl
      constructor
      · intro p hp
        obtain ⟨U, hU, hHall⟩ := hallQ p hp
        let P := U.comap π
        let f : P →* U := (π.comp P.subtype).codRestrict U (fun a => a.2)
        have fs : Function.Surjective f := by
          intro u
          obtain ⟨a, ha⟩ := sur (u : Q)
          exact ⟨⟨a, show π a ∈ U by rw [ha]; exact u.2⟩, Subtype.ext ha⟩
        have fk : Nat.card f.ker = Nat.card N := Nat.card_congr
          { toFun := fun a => ⟨(a.1 : D), (ker _).mp
                (congrArg (fun z : U => (z : Q)) (show f a.1 = 1 from a.2))⟩
            invFun := fun a => ⟨⟨a, show π a ∈ U by rw [(ker _).mpr a.2]; exact U.one_mem⟩,
                Subtype.ext ((ker _).mpr a.2)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have move {T : Type} [Group T] [Finite T] (b : T →* D) (hb : p.Coprime (Nat.card T)) :
            ∃ c : D, ∀ t, c * b t * c⁻¹ ∈ P := by
          obtain ⟨q, hq⟩ := hHall (π.comp b) hb
          obtain ⟨c, rfl⟩ := sur q
          refine ⟨c, fun t => ?_⟩
          change π (c * b t * c⁻¹) ∈ U
          simpa using hq t
        letI : Fact r.Prime := ⟨hr⟩
        have hg : IsPGroup r N := fun a => ⟨1, by simpa using hpow a⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hg
        by_cases ep : r = p
        · subst p
          obtain ⟨s, hs⟩ := split f fs (by rw [fk, hk]; exact hU.pow_left _)
          let i : U →* D := P.subtype.comp s
          have ii : Function.Injective i := Subtype.val_injective.comp hs.injective
          have ir : Function.Injective i.rangeRestrict := by
            intro a b h
            have he : i a = i b := congrArg (fun z : i.range => (z : D)) h
            exact ii he
          let e := MulEquiv.ofBijective i.rangeRestrict
            ⟨ir, fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
          refine ⟨i.range, (Nat.card_congr e.toEquiv) ▸ hU, ?_⟩
          intro T _ _ b hb
          obtain ⟨c, hc⟩ := move b hb
          let d := (MulAut.conj c).toMonoidHom.comp b
          let l : T →* U := (π.comp d).codRestrict U hc
          obtain ⟨v, hv⟩ := align comm hpow hb (i.comp l) d (fun t =>
            diff (congrArg (fun z : U => (z : Q)) (hs (l t))))
          refine ⟨(v : D) * c, fun t => ⟨l t, (hv t).trans ?_⟩⟩
          change (v : D) * (c * b t * c⁻¹) * (v : D)⁻¹ = _
          group
        · refine ⟨P, ?_, fun b hb => move b hb⟩
          rw [← f.ker.index_mul_card, idx f fs, fk, hk]
          exact hU.mul_right (((Nat.coprime_primes hp hr).mpr (Ne.symm ep)).pow_right _)
      · intro loc
        obtain ⟨a, b, hab⟩ := twoQ (by
          intro p hp
          obtain ⟨T, iT, fT, i, x, hc, hgen⟩ := loc p hp
          refine ⟨T, iT, fT, π.comp i, π x, hc, fun L ht hx => top_unique ?_⟩
          intro q _
          obtain ⟨y, rfl⟩ := sur q
          change y ∈ L.comap π
          rw [hgen (L.comap π) ht hx]
          exact Subgroup.mem_top _)
        obtain ⟨a', ea⟩ := sur a
        obtain ⟨b', eb⟩ := sur b
        by_contra hbad
        change ¬ ∃ a b : D, ∀ L : Subgroup D, a ∈ L → b ∈ L → L = ⊤ at hbad
        push_neg at hbad
        let A (w : N × N) := (w.1 : D) * a'
        let B (w : N × N) := (w.2 : D) * b'
        have ea' (w : N × N) : π (A w) = a := by
          change π ((w.1 : D) * a') = a
          rw [map_mul, (ker (w.1 : D)).mpr w.1.2, one_mul, ea]
        have eb' (w : N × N) : π (B w) = b := by
          change π ((w.2 : D) * b') = b
          rw [map_mul, (ker (w.2 : D)).mpr w.2.2, one_mul, eb]
        have sections (w : N × N) : ∃ s : Q →* D,
            Function.LeftInverse π s ∧ s a = A w ∧ s b = B w := by
          obtain ⟨L, hA, hB, hL⟩ := hbad (A w) (B w)
          let j := π.comp L.subtype
          have jr := hab j.range ⟨⟨_, hA⟩, ea' w⟩ ⟨⟨_, hB⟩, eb' w⟩
          have js : Function.Surjective j := fun q => show q ∈ j.range by
            rw [jr]
            exact Subgroup.mem_top _
          have normal : (N ⊓ L).Normal := ⟨by
            intro x hx g
            obtain ⟨t, ht⟩ := js (π g)
            have hd := diff ht.symm
            have htN := hN.conj_mem x hx.1 (t : D)
            have eqc := congrArg Subtype.val (comm ⟨_, hd⟩ ⟨_, htN⟩)
            change (g * (t : D)⁻¹) * ((t : D) * x * (t : D)⁻¹) =
              ((t : D) * x * (t : D)⁻¹) * (g * (t : D)⁻¹) at eqc
            have eqg : g * x * g⁻¹ = (t : D) * x * (t : D)⁻¹ := by
              calc
                _ = ((g * (t : D)⁻¹) * ((t : D) * x * (t : D)⁻¹)) *
                    (g * (t : D)⁻¹)⁻¹ := by group
                _ = _ := by rw [eqc]; group
            rw [eqg]
            exact ⟨htN, L.mul_mem (L.mul_mem t.2 hx.2) (L.inv_mem t.2)⟩⟩
          have trivialKer : N ⊓ L = ⊥ := by
            by_contra ne
            have inc := (hmin _ normal inf_le_left ne).trans inf_le_right
            apply hL
            apply top_unique
            intro g _
            obtain ⟨t, ht⟩ := js (π g)
            simpa [mul_assoc] using L.mul_mem (inc (diff ht.symm)) t.2
          have ji : Function.Injective j := by
            intro u v e
            have h : (u : D) * (v : D)⁻¹ ∈ N ⊓ L :=
              ⟨diff e, L.mul_mem u.2 (L.inv_mem v.2)⟩
            rw [trivialKer] at h
            exact Subtype.ext (mul_inv_eq_one.mp h)
          let e := MulEquiv.ofBijective j ⟨ji, js⟩
          let s := L.subtype.comp e.symm.toMonoidHom
          have val (z : L) : s (π z) = (z : D) := congrArg Subtype.val (e.symm_apply_apply z)
          refine ⟨s, e.apply_symm_apply, ?_, ?_⟩
          · rw [← ea' w]
            exact val ⟨_, hA⟩
          · rw [← eb' w]
            exact val ⟨_, hB⟩
        choose s hs sa sb using sections
        obtain ⟨T, iT, fT, i, x, hc, hgen⟩ := loc r hr
        letI := iT
        letI := fT
        have adj (w : N × N) := align comm hpow hc ((s w).comp (π.comp i)) i
          (fun t => diff (hs w (π (i t))))
        choose c hconj using adj
        let code (w : N × N) : N × N := (c w, ⟨_, diff (hs w (π x))⟩)
        have ext (f g : D →* D) (ht : ∀ t, f (i t) = g (i t)) (hx : f x = g x)
            (z : D) : f z = g z := by
          let E : Subgroup D :=
            { carrier := {y | f y = g y}
              one_mem' := by
                change f 1 = g 1
                simp only [map_one]
              mul_mem' := by
                intro u v hu hv
                change f u = g u at hu
                change f v = g v at hv
                change f (u * v) = g (u * v)
                simp only [map_mul, hu, hv]
              inv_mem' := by
                intro u hu
                change f u = g u at hu
                change f u⁻¹ = g u⁻¹
                simp only [map_inv, hu] }
          change z ∈ E
          simp only [hgen E ht hx, Subgroup.mem_top]
        have ci : Function.Injective code := by
          intro u v e
          have ec : c u = c v := congrArg (fun z : N × N => z.1) e
          have ex : s u (π x) * x⁻¹ = s v (π x) * x⁻¹ :=
            congrArg (fun z : N × N => (z.2 : D)) e
          have ht (t : T) : s u (π (i t)) = s v (π (i t)) := by
            calc
              s u (π (i t)) = (c u : D) * i t * (c u : D)⁻¹ := hconj u t
              _ = (c v : D) * i t * (c v : D)⁻¹ :=
                congrArg (fun z : N => (z : D) * i t * (z : D)⁻¹) ec
              _ = s v (π (i t)) := (hconj v t).symm
          have h := ext ((s u).comp π) ((s v).comp π) ht (mul_right_cancel ex)
          apply Prod.ext <;> apply Subtype.ext
          · have he : s u a = s v a := by simpa only [MonoidHom.comp_apply, ea] using h a'
            exact mul_right_cancel ((sa u).symm.trans (he.trans (sa v)))
          · have he : s u b = s v b := by simpa only [MonoidHom.comp_apply, eb] using h b'
            exact mul_right_cancel ((sb u).symm.trans (he.trans (sb v)))
        have onto : Function.Surjective code := Finite.surjective_of_injective ci
        obtain ⟨w, hw⟩ := onto ((1 : N), (1 : N))
        have ec : c w = 1 := congrArg (fun z : N × N => z.1) hw
        have ex : s w (π x) * x⁻¹ = 1 := congrArg (fun z : N × N => (z.2 : D)) hw
        have fix := ext ((s w).comp π) (MonoidHom.id D)
          (fun t => by simpa [ec] using hconj w t) (mul_inv_eq_one.mp ex)
        apply hn
        refine le_antisymm ?_ bot_le
        intro z hz
        have he := fix z
        change s w (π z) = z at he
        rw [(ker z).mpr hz, map_one] at he
        exact he.symm
  intro G iG hF hS
  letI := iG
  letI := hF
  letI := hS
  let P (n : ℕ) := ∃ (D : Type) (_ : Group D) (_ : Finite D) (_ : Group.IsSolvable D)
      (f : D →* G), Function.Injective f ∧ Monoid.exponent D = Monoid.exponent G ∧
        Nat.card D = n
  have hex : ∃ n, P n := by
    refine ⟨Nat.card G, G, iG, hF, hS, MonoidHom.id G, ?_, rfl, rfl⟩
    intro a b e
    exact e
  obtain ⟨D, iD, fD, solD, f, hf, heD, hD⟩ := Nat.find_spec hex
  letI := iD
  letI := fD
  letI := solD
  have full (L : Subgroup D) (h : Monoid.exponent L = Monoid.exponent D) : L = ⊤ := by
    by_contra hL
    have hP : P (Nat.card L) := ⟨↥L, inferInstance, inferInstance, inferInstance,
      f.comp L.subtype, hf.comp Subtype.val_injective, h.trans heD, rfl⟩
    have hl : Nat.card L < Nat.card (⊤ : Subgroup D) :=
      cardLt (lt_top_iff_ne_top.mpr hL)
    have ht : Nat.card (⊤ : Subgroup D) = Nat.card D := Nat.card_congr
      { toFun := fun z => z.1
        invFun := fun z => ⟨z, Subgroup.mem_top _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [ht, hD] at hl
    exact (not_lt_of_ge (Nat.find_min' hex hP)) hl
  obtain ⟨hallD, twoD⟩ := aux (Nat.card D) D rfl
  obtain ⟨a, b, hab⟩ := twoD (by
    intro p hp
    obtain ⟨U, hU, hcover⟩ := hallD p hp
    have splitNat (m : ℕ) (hm : 0 < m) :
        ∃ k d : ℕ, m = p ^ k * d ∧ p.Coprime d := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hdiv : p ∣ m
        · obtain ⟨u, hu⟩ := hdiv
          have hpos : 0 < u := Nat.pos_of_ne_zero (by
            intro e
            exact hm.ne' (by simpa [e] using hu))
          have hlt : u < m := by
            calc
              u = 1 * u := (one_mul u).symm
              _ < p * u := Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
              _ = m := hu.symm
          obtain ⟨j, d, hj, hc⟩ := ih u hlt hpos
          refine ⟨j + 1, d, ?_, hc⟩
          rw [hu, hj, pow_succ] <;> ac_rfl
        · exact ⟨0, m, by simp, hp.coprime_iff_not_dvd.mpr hdiv⟩
    letI := Fintype.ofFinite D
    have splitOrder (y : D) : ∃ k d : ℕ, orderOf y = p ^ k * d ∧ p.Coprime d :=
      splitNat _ (orderOf_pos y)
    choose k d hk hc using splitOrder
    obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset D) k
      ⟨1, Finset.mem_univ _⟩
    refine ⟨↥U, inferInstance, inferInstance, U.subtype, x, hU, ?_⟩
    intro L hu hx
    apply full L
    refine Nat.dvd_antisymm (expSub L) ?_
    have kills (z : D) (hz : z ∈ L) : z ^ Monoid.exponent L = 1 :=
      congrArg (fun w : L => (w : D)) (Monoid.pow_exponent_eq_one (⟨z, hz⟩ : L))
    have hxp : p ^ k x ∣ orderOf x := ⟨d x, hk x⟩
    have hxe : p ^ k x ∣ Monoid.exponent L :=
      hxp.trans (orderOf_dvd_iff_pow_eq_one.mpr (kills x hx))
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro y
    apply orderOf_dvd_iff_pow_eq_one.mp
    let z := y ^ (p ^ k y)
    have hzd : orderOf z ∣ d y := orderOf_dvd_iff_pow_eq_one.mpr (by
      change (y ^ (p ^ k y)) ^ d y = 1
      rw [← pow_mul, ← hk y]
      exact pow_orderOf_eq_one y)
    have hcz : p.Coprime (Nat.card (Subgroup.zpowers z)) := by
      rw [Nat.card_zpowers]
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      exact (hp.coprime_iff_not_dvd.mp (hc y)) (h.trans hzd)
    obtain ⟨g, hg⟩ := hcover (Subgroup.zpowers z).subtype hcz
    have hzU : g * z * g⁻¹ ∈ U := hg ⟨z, Subgroup.mem_zpowers z⟩
    have hzL : g * z * g⁻¹ ∈ L := hu ⟨_, hzU⟩
    have hzE : z ^ Monoid.exponent L = 1 := by
      apply (MulAut.conj g).injective
      rw [map_pow, map_one]
      exact kills _ hzL
    have hm : p ^ k y * d y ∣ p ^ k y * Monoid.exponent L := by
      rw [← hk y]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      rw [pow_mul]
      exact hzE
    have hdE : d y ∣ Monoid.exponent L :=
      Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (k y)) hm
    rw [hk y]
    exact ((hc y).pow_left (k y)).mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow p (hmax y (Finset.mem_univ y))).trans hxe) hdE)
  let V : Subgroup G := Subgroup.closure {f a, f b}
  have ha : f a ∈ V :=
    Subgroup.subset_closure (show f a ∈ ({f a, f b} : Set G) by simp)
  have hb : f b ∈ V :=
    Subgroup.subset_closure (show f b ∈ ({f a, f b} : Set G) by simp)
  have hV : V.comap f = ⊤ := hab (V.comap f) ha hb
  refine ⟨f a, f b, Nat.dvd_antisymm (expSub V) ?_⟩
  change Monoid.exponent G ∣ Monoid.exponent V
  rw [← heD]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro z
  have hz : z ∈ V.comap f := by
    rw [hV]
    exact Subgroup.mem_top _
  apply hf
  rw [map_pow, map_one]
  exact congrArg (fun w : V => (w : G)) (Monoid.pow_exponent_eq_one (⟨f z, hz⟩ : V))

end Kourovka.Problem20_49
