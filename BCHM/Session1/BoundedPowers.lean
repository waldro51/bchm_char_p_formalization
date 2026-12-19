module

public import BCHM.Types.Bounded
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith

/-! Top coefficient maps for powers of a p-basis. -/

@[expose] public section
noncomputable section
open scoped Classical
universe u
namespace BCHM.Bounded.Powers
variable {F : Type u} [Field F] {b p q : ℕ}

def expansion (t : Fin b → F) (p : ℕ) (c : (Fin b → Fin p) → F) : F :=
  ∑ i, c i ^ p * monomial t (fun j => (i j).val)

def Basis (t : Fin b → F) (p : ℕ) :=
  ∀ z : F, ∃! c, z = expansion t p c

def Coordinate (t : Fin b → F) (q : ℕ) (U : F →+ F) :=
  (∀ x y : F, U (x^q * y) = x * U y) ∧
  ∀ a : Fin b → ℕ, (∀ i, a i < q) →
    U (monomial t a) = if (∀ i, a i = q - 1) then 1 else 0

private theorem primeCoordinate [CharP F p] (hp : p.Prime) (t : Fin b → F) (ht : Basis t p) :
    ∃ U : F →+ F, Coordinate t p U := by
  let : Fact p.Prime := ⟨hp⟩
  let j : Fin b → Fin p := fun _ => ⟨p-1, Nat.sub_lt hp.pos one_pos⟩
  choose c hc using fun z => (ht z).exists
  have huniq (z : F) d (hd : z = expansion t p d) : c z = d :=
    (ht z).unique (hc z) hd
  let U : F →+ F := {
    toFun := fun x => c x j
    map_zero' := by
      rw [huniq 0 (fun _ => 0) (by simp [expansion,zero_pow hp.ne_zero])]
    map_add' := by
      intro x y
      rw [huniq (x+y) (fun i => c x i + c y i) ?_]
      calc
        x + y = expansion t p (c x) + expansion t p (c y) := congrArg₂ (· + ·) (hc x) (hc y)
        _ = _ := by simp [expansion, add_pow_char,add_mul,Finset.sum_add_distrib] }
  refine ⟨U,fun x y => ?_,fun a ha => ?_⟩
  · change c _ _ = x * c y j
    rw [huniq (x^p * y) (fun i => x * c y i) ?_]
    calc
      x^p * y = x^p * expansion t p (c y) := congrArg (x^p * ·) (hc y)
      _ = _ := by simp [expansion, mul_pow, Finset.mul_sum,mul_assoc]
  · let i : Fin b → Fin p := fun s => ⟨a s,ha s⟩
    have he : monomial t a = expansion t p (fun l => if l = i then 1 else 0) := by
      unfold expansion
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro l _ h
        simp [h,zero_pow hp.ne_zero]
      · simp
    change c _ j = _
    rw [huniq _ _ he]
    have hij : j = i ↔ ∀ s, a s = p - 1 :=
      ⟨fun h s => congrArg Fin.val (congrFun h.symm s),
       fun h => funext fun s => Fin.ext (h s).symm⟩
    simp only [hij]

theorem monomial_split (t : Fin b → F) (p : ℕ) (a c : Fin b → ℕ) :
    monomial t (fun i => a i * p + c i) = (monomial t a)^p * monomial t c := by
  simp [monomial,pow_add,pow_mul,Finset.prod_mul_distrib,Finset.prod_pow]

theorem coordinate [CharP F p] (hp : p.Prime) (t : Fin b → F) (ht : Basis t p) (e : ℕ) :
    ∃ U : F →+ F, Coordinate t (p^e) U := by
  induction e with
  | zero =>
    refine ⟨AddMonoidHom.id _,by simp,fun a ha => ?_⟩
    have he : ∀ i, a i = 0 := fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by simpa using ha i))
    simp [he,monomial]
  | succ e ih =>
    obtain ⟨U,hU,htU⟩ := primeCoordinate hp t ht
    obtain ⟨V,hV,htV⟩ := ih
    rw [pow_succ]
    refine ⟨V.comp U,fun x y => ?_,fun a ha => ?_⟩
    · rw [AddMonoidHom.comp_apply,pow_mul,hU,hV,AddMonoidHom.comp_apply]
    let m := fun i => a i / p
    let n := fun i => a i % p
    have hm (i) : m i < p^e := (Nat.div_lt_iff_lt_mul hp.pos).mpr (ha i)
    have hn (i) : n i < p := Nat.mod_lt _ hp.pos
    have hmn : a = fun i => m i * p + n i := by
      funext i
      exact (Nat.div_add_mod' _ _).symm
    have he : (∀ i, a i = p^e * p - 1) ↔
        (∀ i, m i = p^e - 1) ∧ (∀ i, n i = p - 1) := by
      have hq := pow_pos hp.pos e
      have hk : p^e * p - 1 = (p^e - 1)*p + (p-1) := by
        rw [Nat.sub_mul,one_mul]
        have := Nat.le_mul_of_pos_left p hq
        have := hp.pos
        omega
      rw [hk]
      constructor
      · intro h
        constructor
        · intro i
          rw [show m i = a i / p from rfl,h i,Nat.mul_comm _ p,Nat.mul_add_div hp.pos,Nat.div_eq_of_lt (Nat.sub_lt hp.pos one_pos), add_zero]
        · intro i
          rw [show n i = a i % p from rfl,h i,Nat.mul_comm _ p,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]
      · rintro ⟨h₁,h₂⟩ i
        exact (congrFun hmn i).trans (by rw [h₁,h₂])
    rw [AddMonoidHom.comp_apply,congrArg (monomial t) hmn,monomial_split,hU,htU n hn]
    simp only [he]
    split
    · rename_i hh
      simp [hh,htV m hm]
    · rename_i hh
      simp [hh]

/-- The products of p-basis elements of exponents less than q span over qth powers. -/
theorem span [CharP F p] (hp : p.Prime) (t : Fin b → F) (ht : Basis t p)
    (e : ℕ) (P : F → Prop) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hm : ∀ (y : F) (a : Fin b → ℕ), (∀ i, a i < p^e) → P (y^(p^e) * monomial t a)) :
    ∀ z : F, P z := by
  let : Fact p.Prime := ⟨hp⟩
  induction e generalizing P with
  | zero =>
    intro z
    simpa [monomial] using hm z (fun _ => 0) (by simp)
  | succ e ih =>
    intro z
    obtain ⟨c,hc⟩ := (ht z).exists
    rw [hc,expansion]
    apply Finset.sum_induction _ P ha h0
    intro i _
    refine ih (fun y => P (y^p * monomial t (fun j => (i j).val))) ?_ ?_ ?_ (c i)
    · simpa [zero_pow hp.ne_zero] using h0
    · intro x y hx hy
      rw [add_pow_char,add_mul]
      exact ha _ _ hx hy
    · intro y a h
      rw [mul_pow,mul_assoc,← pow_mul,← pow_succ,← monomial_split]
      apply hm
      intro j
      rw [pow_succ]
      exact (Nat.add_lt_add_left (i j).isLt _).trans_le
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (h j))

end BCHM.Bounded.Powers
