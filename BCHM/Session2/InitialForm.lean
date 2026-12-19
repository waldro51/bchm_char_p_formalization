module

public import BCHM.Session2.LocalOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Uniqueness of the weighted initial form.  Fix a monomial in the
requested weight. Every other term of at least that weight is a multiple
of one of the next two pure powers. Cancel the two parameter powers by
checking orders at height-one primes. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.InitialForm
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}

abbrev germs (x : X.S) : Subring X.F :=
  (algebraMap (X.S.presheaf.stalk x) X.S.functionField).range

private theorem nonnegative (hx : IsNormal X.S) {x : X.S} {f : X.F} (hf : f ∈ germs x)
    (P : Prime X) (hp : P.val ⤳ x) : 0 ≤ ord P f := by
  obtain ⟨v, hv⟩ := hf
  have := primeDVR hx P
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mp
  refine ⟨X.S.presheaf.stalkSpecializes hp v, ?_⟩
  have hη : genericPoint X.S ⤳ P.val := (genericPoint_spec X.S).specializes trivial
  exact (congrArg (fun g => (g : X.S.presheaf.stalk x ⟶ X.S.functionField) v)
    (X.S.presheaf.stalkSpecializes_comp hη hp)).trans hv

private theorem param {L : Prime X} {P : Divisor X} {v : X.F}
    (G : Cut C) (hl : L.val ⤳ C.x) (ha : C.x ∉ support P)
    (hv : Principal (L.divisor - P) v) :
    G.reduces v 0 ∧ ∀ Q : Prime X, Q.val ⤳ C.x → ord Q v = if L = Q then 1 else 0 := by
  have hx := D.dlt.1.2.1.1
  have ho (Q : Prime X) (hQ : Q.val ⤳ C.x) :
      ord Q v = if L = Q then 1 else 0 := by
    have hP : P Q = 0 := by
      by_contra h
      exact ha (Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr h, specializes_iff_mem_closure.mp hQ⟩⟩)
    have h := hv.2 Q
    by_cases hh : L = Q
    · simpa [Prime.divisor, hP, hh] using h.symm
    · simpa [Prime.divisor, hP, hh] using h.symm
  have hreg : v ∈ germs C.x := regOfLocal hx (.inr fun Q hQ => by rw [ho Q hQ]; split <;> simp)
  obtain ⟨t, ht⟩ := hreg
  refine ⟨⟨t, ht, ?_⟩, ho⟩
  rw [← RingHom.mem_ker, G.ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  have hi : v⁻¹ ∈ germs C.x := by
    refine ⟨b, ?_⟩
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← ht, ← map_mul, hb, map_one]
  have hn := nonnegative hx hi L hl
  rw [ord, Scheme.ord_inv, show Scheme.ord v L.val = 1 by simpa [ord] using ho L hl] at hn
  omega

private theorem removeDenom {x : X.S} (hx : IsNormal X.S) {w t u : X.F}
    (hw : w ∈ germs x) (ht : t ≠ 0) (hu : u ≠ 0)
    (hdis : ∀ Q : Prime X, Q.val ⤳ x → ord Q t = 0 ∨ ord Q u = 0)
    (i j : ℕ) (h : w/t^i*u^j ∈ germs x) : w/t^i ∈ germs x := by
  by_cases hw' : w = 0
  · simp [hw']
  apply regOfLocal hx
  refine .inr fun Q hQ => ?_
  have hpos : 0 ≤ ord Q (w/t^i) := by
    rcases hdis Q hQ with h₁ | h₂
    · unfold ord at h₁ ⊢
      rw [Scheme.ord_div _ hw' (pow_ne_zero _ ht), Scheme.ord_pow, h₁, mul_zero, sub_zero]
      exact nonnegative hx hw Q hQ
    · have hz := nonnegative hx h Q hQ
      unfold ord at h₂ hz ⊢
      rwa [Scheme.ord_mul (div_ne_zero hw' (pow_ne_zero _ ht)) (pow_ne_zero _ hu),
        Scheme.ord_pow, h₂, mul_zero, add_zero] at hz
  simpa using Int.cast_nonneg (R := ℝ) hpos

private theorem cancel (G : Cut C) {w : X.F} {z : G.G.F} (hw : G.reduces w z) (i j : ℕ)
    (h : ∃ a ∈ germs C.x, ∃ b ∈ germs C.x,
      w*C.t^i*C.u^j = a*C.t^(i+1) + b*C.u^(j+1)) : z = 0 := by
  have hx := D.dlt.1.2.1.1
  have hm : C.x ∈ D.S.locus ∩ D.A.locus := C.cut.symm ▸ subset_closure (Set.mem_singleton _)
  obtain ⟨ht, ht'⟩ := param G (specializes_iff_mem_closure.mpr hm.1) C.avoids.1 C.divt
  obtain ⟨hu, hu'⟩ := param G (specializes_iff_mem_closure.mpr hm.2) C.avoids.2 C.divu
  have ht0 := C.divt.1
  have hu0 := C.divu.1
  have hdis (Q : Prime X) (hQ : Q.val ⤳ C.x) : ord Q C.t = 0 ∨ ord Q C.u = 0 := by
    rw [ht' Q hQ, hu' Q hQ]
    by_cases e : D.S = Q
    · subst Q
      simp [Ne.symm D.distinct]
    · simp [e]
  obtain ⟨a, ha, b, hb, he⟩ := h
  obtain ⟨r, hr, rfl⟩ := hw
  obtain ⟨t, hte, htz⟩ := ht
  obtain ⟨u, hue, huz⟩ := hu
  have hw' : w ∈ germs C.x := ⟨r, hr⟩
  have ht'' : C.t ∈ germs C.x := ⟨t, hte⟩
  have hu'' : C.u ∈ germs C.x := ⟨u, hue⟩
  have h1 : b / C.t^i ∈ germs C.x := by
    apply removeDenom hx hb ht0 hu0 hdis i (j+1)
    rw [show b/C.t^i*C.u^(j+1) = w*C.u^j - a*C.t by
      field_simp
      linear_combination -he]
    exact sub_mem (mul_mem hw' (pow_mem hu'' _)) (mul_mem ha ht'')
  have h2 : a / C.u^j ∈ germs C.x := by
    apply removeDenom hx ha hu0 ht0 (fun Q hQ => (hdis Q hQ).symm) j (i+1)
    rw [show a/C.u^j*C.t^(i+1) = w*C.t^i - b*C.u by
      field_simp
      linear_combination -he]
    exact sub_mem (mul_mem hw' (pow_mem ht'' _)) (mul_mem hb hu'')
  obtain ⟨v, hv⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have heq : r = s*t + v*u := by
    apply FaithfulSMul.algebraMap_injective _ X.S.functionField
    rw [hr, map_add, map_mul, map_mul, hv, hs, hte, hue]
    field_simp
    linear_combination he
  rw [heq, map_add, map_mul, map_mul, htz, huz, mul_zero, mul_zero, add_zero]

private def remainder (C : Crossing D) (i j : ℕ) : AddSubgroup X.F where
  carrier := {z | ∃ a ∈ germs C.x, ∃ b ∈ germs C.x,
    z = a*C.t^(i+1) + b*C.u^(j+1)}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨x, hx, y, hy, rfl⟩
    exact ⟨a+x, add_mem ha hx, b+y, add_mem hb hy, by ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, neg_mem ha, -b, neg_mem hb, by ring⟩

private theorem extract {G : Cut C} {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    {f : X.F} {c : ℕ → ℕ → G.G.F} (hc : Initial G a b d f c)
    (i j : ℕ) (h : a*i + b*j = d) :
    ∃ w, G.reduces w (c i j) ∧ f - w*C.t^i*C.u^j ∈ remainder C i j := by
  obtain ⟨M, w, hM, hw, rfl⟩ := hc
  have hm : C.x ∈ D.S.locus ∩ D.A.locus := by
    rw [C.cut]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨⟨t, ht, _⟩, _⟩ := param G (specializes_iff_mem_closure.mpr hm.1) C.avoids.1 C.divt
  obtain ⟨⟨u, hu, _⟩, _⟩ := param G (specializes_iff_mem_closure.mpr hm.2) C.avoids.2 C.divu
  have ht' : C.t ∈ germs C.x := ⟨t, ht⟩
  have hu' : C.u ∈ germs C.x := ⟨u, hu⟩
  have hi : i < M := lt_of_le_of_lt ((Nat.le_mul_of_pos_left i ha).trans
    (Nat.le_add_right _ _)) (h.trans_lt hM)
  have hj : j < M := lt_of_le_of_lt ((Nat.le_mul_of_pos_left j hb).trans
    (Nat.le_add_left _ _)) (h.trans_lt hM)
  refine ⟨w i j, (hw i j).1, ?_⟩
  have heq : w i j * C.t^i * C.u^j =
      ∑ l ∈ Finset.range M, ∑ r ∈ Finset.range M,
        if l = i then (if r = j then w i j * C.t^i * C.u^j else 0) else 0 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · simp [hj]
    · intro l _ hne
      simp [hne]
  rw [heq, ← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro l _
  rw [← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro r _
  by_cases hh : l = i ∧ r = j
  · obtain ⟨rfl, rfl⟩ := hh
    simp
  have hzero : (if l = i then (if r = j then w i j * C.t^i * C.u^j else 0) else 0) = 0 := by
    by_cases he : l = i
    · simp [he, show r ≠ j from fun h' => hh ⟨he, h'⟩]
    · simp [he]
  rw [hzero, sub_zero]
  obtain ⟨v, hv, _⟩ := (hw l r).1
  have hw' : w l r ∈ germs C.x := ⟨v, hv⟩
  by_cases hl : i < l
  · refine ⟨w l r * C.t^(l-(i+1)) * C.u^r,
      mul_mem (mul_mem hw' (pow_mem ht' _)) (pow_mem hu' _), 0, zero_mem _, ?_⟩
    rw [zero_mul, add_zero, mul_right_comm _ (C.u^r), mul_assoc (w l r) (C.t^_) (C.t^_), ← pow_add,
      Nat.sub_add_cancel hl]
  by_cases hr : j < r
  · refine ⟨0, zero_mem _, w l r * C.t^l * C.u^(r-(j+1)),
      mul_mem (mul_mem hw' (pow_mem ht' _)) (pow_mem hu' _), ?_⟩
    rw [zero_mul, zero_add, mul_assoc _ (C.u^_), ← pow_add, Nat.sub_add_cancel hr]
  have hsm : a*l + b*r < d := by
    have hle := Nat.mul_le_mul_left a (le_of_not_gt hl)
    have hle' := Nat.mul_le_mul_left b (le_of_not_gt hr)
    rcases lt_or_eq_of_le (le_of_not_gt hl) with hlt | rfl
    · have := Nat.mul_lt_mul_of_pos_left hlt ha
      omega
    · have := Nat.mul_lt_mul_of_pos_left (show r < j by omega) hb
      omega
  simp [(hw l r).2 hsm]

theorem unique (G : Cut C) (a b d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (f : X.F) (c c' : ℕ → ℕ → G.G.F) (hc : Initial G a b d f c)
    (hc' : Initial G a b d f c') (i j : ℕ) (h : a*i + b*j = d) : c i j = c' i j := by
  obtain ⟨w, ⟨r, hr, he⟩, hw⟩ := extract ha hb hc i j h
  obtain ⟨v, ⟨s, hs, he'⟩, hv⟩ := extract ha hb hc' i j h
  apply sub_eq_zero.mp
  refine cancel G (w := w-v) ?_ i j ?_
  · exact ⟨r-s, by rw [map_sub, hr, hs], by rw [map_sub, he, he']⟩
  · have hsub := sub_mem hv hw
    rw [sub_sub_sub_cancel_left, ← sub_mul, ← sub_mul] at hsub
    exact hsub

section Raising
variable {v : X.F} {e : ℕ} {i j : ℤ} {f g : X.F} {G : Cut C}

theorem wtReg (hf : f ∈ Sections (Weight C i j)) : f ∈ germs C.x := by
  have hz (Q : Prime X) (hQ : Q.val ⤳ C.x) (P : Divisor X) (h : C.x ∉ support P) :
      P Q = 0 := by
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr
      ⟨Finsupp.mem_support_iff.mpr hn, specializes_iff_mem_closure.mp hQ⟩⟩)
  have hr := hf C.x
  apply regOfLocal D.dlt.1.2.1.1
  refine hr.imp_right fun h Q hQ => ?_
  simpa [Weight, hz Q hQ _ C.avoids.1, hz Q hQ _ C.avoids.2] using h Q hQ

theorem locReg (hb : ∃ b : G.G.F, G.reduces v b ∧ b ≠ 0)
    (hf : f ∈ Localized C v e i j) : f ∈ germs C.x := by
  obtain ⟨b, ⟨a, ha, he⟩, hb⟩ := hb
  have hu : IsUnit a := by
    by_contra hn
    apply hb
    rw [← he, ← RingHom.mem_ker, G.ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hn
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hu
  let t := algebraMap _ X.S.functionField r
  have ht : t ∈ germs C.x := ⟨r, rfl⟩
  have hv : t*v = 1 := by unfold t; rw [← ha, ← map_mul, mul_comm, hr, map_one]
  obtain ⟨m, hm⟩ := hf
  have h := mul_mem (pow_mem ht m) (wtReg hm)
  rwa [← mul_assoc, ← mul_pow, hv, one_pow, one_mul] at h

private theorem locZero (C : Crossing D) (v : X.F) (e : ℕ) (i j : ℤ) :
    (0 : X.F) ∈ Localized C v e i j :=
  ⟨0, fun _ => .inl (mul_zero _)⟩

private theorem locAdd (hv : v ∈ Sections (e • C.P)) (hf : f ∈ Localized C v e i j)
    (hg : g ∈ Localized C v e i j) : f+g ∈ Localized C v e i j := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  have hl {s : X.F} {k : ℕ} (hs : v^k*s ∈ Sections (Weight C (i+(k : ℤ)*e) j))
      (l : ℕ) : v^(k+l)*s ∈ Sections (Weight C (i+((k+l : ℕ) : ℤ)*e) j) := by
    intro x
    have h := localMul (hs x) (localPow (hv x) l)
    rw [pow_add, mul_right_comm]
    have he : Weight C (i+((k+l : ℕ) : ℤ)*e) j =
        Weight C (i+(k : ℤ)*e) j + l • (e • C.P) := by
      simp only [Weight, Nat.cast_add, add_mul, ← add_assoc, add_smul,
        mul_smul, natCast_zsmul]
      abel
    rwa [he]
  refine ⟨m+n, fun x => ?_⟩
  have hneg : Local (Weight C (i+((m+n : ℕ) : ℤ)*e) j) x (-(v^(m+n)*g)) := by
    rw [Nat.add_comm m n]
    simpa [Local, ord] using hl hn m x
  rw [mul_add]
  simpa only [sub_neg_eq_add] using localSub D.dlt.1.2.1.1 (hl hm n x) hneg

private theorem locUMul (hf : f ∈ Localized C v e i (j-1)) :
    C.u*f ∈ Localized C v e i j := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, fun x => ?_⟩
  rw [mul_comm C.u, ← mul_assoc]
  have hu : Local C.Q x C.u :=
    localMono (by rw [neg_sub]; exact sub_le_self _ (primeEffective _)) (negativeLocal C.divu x)
  have h := localMul (hm x) hu
  simpa only [Weight, sub_smul, one_smul, add_assoc, sub_add_cancel] using h

private structure Parameters (G : Cut C) (v : X.F) (e : ℕ) : Prop where
  sect : v ∈ Sections (e • C.P)
  nz : ∃ b : G.G.F, G.reduces v b ∧ b ≠ 0
  kernel : ∀ i j f, f ∈ Localized C v e i j → G.reduces f 0 →
    ∃ r ∈ Localized C v e (i-1) j, ∃ s ∈ Localized C v e i (j-1), f = C.t*r + C.u*s
  t : G.reduces C.t 0
  u : G.reduces C.u 0
  disj : ∀ Q : Prime X, Q.val ⤳ C.x → ord Q C.t = 0 ∨ ord Q C.u = 0

namespace Parameters

private theorem tReg (R : Parameters G v e) : C.t ∈ germs C.x := by
  obtain ⟨r, h, _⟩ := Parameters.t R
  exact ⟨r, h⟩

private theorem uReg (R : Parameters G v e) : C.u ∈ germs C.x := by
  obtain ⟨r, h, _⟩ := Parameters.u R
  exact ⟨r, h⟩

private theorem zero (R : Parameters G v e) {a b : X.F} (ha : a ∈ germs C.x) (hb : b ∈ germs C.x) :
    G.reduces (C.t*a + C.u*b) 0 := by
  obtain ⟨t, ht, htz⟩ := R.t
  obtain ⟨u, hu, huz⟩ := R.u
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  exact ⟨t*c+u*d, by rw [map_add, map_mul, map_mul, ht, hu, hc, hd],
    by rw [map_add, map_mul, map_mul, htz, huz, zero_mul, zero_mul, add_zero]⟩

private theorem liftFirst (R : Parameters G v e) (hf : f ∈ Localized C v e i j) (n : ℕ) {a b : X.F}
    (ha : a ∈ germs C.x) (hb : b ∈ germs C.x) (he : f = C.t*a + C.u^n*b) :
    ∃ r ∈ Localized C v e (i-1) j, ∃ y ∈ germs C.x, f = C.t*r + C.u^n*y := by
  induction n generalizing j f a b with
  | zero => exact ⟨0, locZero _ _ _ _ _, f, locReg R.nz hf, by simp⟩
  | succ n ih =>
    have hu := pow_mem (R.uReg) n
    have hzero : G.reduces f 0 := by
      rw [he, pow_succ', mul_assoc]
      exact R.zero ha (mul_mem hu hb)
    obtain ⟨r, hr, s, hs, he'⟩ := R.kernel _ _ _ hf hzero
    have hh : s = C.t*((a-r)/C.u) + C.u^n*b := by
      have := C.divu.1
      field_simp
      linear_combination he - he'
    have hru : (a-r)/C.u ∈ germs C.x := by
      have hdiv : (a-r)/C.u^1*C.t^1 ∈ germs C.x := by
        rw [pow_one, pow_one, mul_comm, ← sub_eq_of_eq_add hh]
        exact sub_mem (locReg R.nz hs) (mul_mem hu hb)
      simpa only [pow_one] using removeDenom D.dlt.1.2.1.1 (sub_mem ha (locReg R.nz hr))
        C.divu.1 C.divt.1 (fun Q hQ => (R.disj Q hQ).symm) 1 1 hdiv
    obtain ⟨z, hz, y, hy, hEq⟩ := ih hs hru hb hh
    refine ⟨r+C.u*z, locAdd R.sect hr (locUMul hz), y, hy, ?_⟩
    rw [he', hEq]
    ring

private theorem first (R : Parameters G v e) (hf : f ∈ Localized C v e i j) (m n : ℕ) {a b : X.F}
    (ha : a ∈ germs C.x) (hb : b ∈ germs C.x) (he : f = C.t^m*a + C.u^n*b) :
    ∃ r ∈ Localized C v e (i-m) j, ∃ y ∈ germs C.x, r = a + C.u^n*y := by
  induction m generalizing i f b with
  | zero => exact ⟨f, by simpa using hf, b, hb, by simpa using he⟩
  | succ m ih =>
    rw [pow_succ', mul_assoc] at he
    obtain ⟨r, hr, y, hy, he'⟩ := R.liftFirst hf n (mul_mem (pow_mem R.tReg m) ha) hb he
    have h : r = C.t^m*a + C.u^n*((b-y)/C.t) := by
      have := C.divt.1
      field_simp
      linear_combination he - he'
    have hreg : (b-y)/C.t ∈ germs C.x := by
      have heq : (b-y)/C.t^1*C.u^n ∈ germs C.x := by
        rw [pow_one, mul_comm, show C.u^n * ((b-y)/C.t) = r-C.t^m*a by linear_combination -h]
        exact sub_mem (locReg R.nz hr) (mul_mem (pow_mem R.tReg m) ha)
      simpa only [pow_one] using removeDenom D.dlt.1.2.1.1 (sub_mem hb hy) C.divt.1
        C.divu.1 R.disj 1 n heq
    rw [show i - ((m+1 : ℕ) : ℤ) = i - 1 - m by omega]
    exact ih hr hreg h

private theorem second (R : Parameters G v e) (hf : f ∈ Localized C v e i j) (n : ℕ) {a b : X.F}
    (ha : a ∈ germs C.x) (hb : b ∈ germs C.x) (he : f = C.t*a + C.u^n*b) :
    ∃ s ∈ Localized C v e i (j-n), ∃ y ∈ germs C.x, s = C.t*y + b := by
  induction n generalizing j f a with
  | zero => exact ⟨f, by simpa using hf, a, ha, by simpa using he⟩
  | succ n ih =>
    have hu := pow_mem R.uReg n
    have hzero : G.reduces f 0 := by
      rw [he, pow_succ', mul_assoc]
      exact R.zero ha (mul_mem hu hb)
    obtain ⟨r, hr, s, hs, he'⟩ := R.kernel _ _ _ hf hzero
    have hh : s = C.t*((a-r)/C.u) + C.u^n*b := by
      have := C.divu.1
      field_simp
      linear_combination he - he'
    have hru : (a-r)/C.u ∈ germs C.x := by
      have hdiv : (a-r)/C.u^1*C.t^1 ∈ germs C.x := by
        rw [pow_one, pow_one, mul_comm, ← sub_eq_of_eq_add hh]
        exact sub_mem (locReg R.nz hs) (mul_mem hu hb)
      simpa only [pow_one] using removeDenom D.dlt.1.2.1.1 (sub_mem ha (locReg R.nz hr))
        C.divu.1 C.divt.1 (fun Q hQ => (R.disj Q hQ).symm) 1 1 hdiv
    rw [show j - ((n+1 : ℕ) : ℤ) = j - 1 - n by omega]
    exact ih hs hru hh

end Parameters

theorem raiseCoefficient (G : Cut C) (v : X.F) (e : ℕ)
    (hs : v ∈ Sections (e • C.P)) (hb : ∃ b : G.G.F, G.reduces v b ∧ b ≠ 0)
    (kernel : ∀ i j f, f ∈ Localized C v e i j → G.reduces f 0 →
      ∃ r ∈ Localized C v e (i-1) j, ∃ s ∈ Localized C v e i (j-1), f = C.t*r + C.u*s)
    (a b d : ℕ) (ha : 0 < a) (hpos : 0 < b) (i j : ℤ) (f : X.F)
    (h : f ∈ Sections (Weight C i j)) (c : ℕ → ℕ → G.G.F) (hc : Initial G a b d f c)
    (α β : ℕ) (hw : a*α+b*β = d) :
    ∃ s ∈ Localized C v e (i-α) (j-β), G.reduces s (c α β) := by
  have hm : C.x ∈ D.S.locus ∩ D.A.locus := by
    rw [C.cut]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨ht, ht'⟩ := param G (specializes_iff_mem_closure.mpr hm.1) C.avoids.1 C.divt
  obtain ⟨hu, hu'⟩ := param G (specializes_iff_mem_closure.mpr hm.2) C.avoids.2 C.divu
  have R : Parameters G v e := by
    refine ⟨hs, hb, kernel, ht, hu, fun Q hQ => ?_⟩
    rw [ht' Q hQ, hu' Q hQ]
    by_cases hq : D.S = Q
    · subst Q
      simp [Ne.symm D.distinct]
    · simp [hq]
  obtain ⟨w, ⟨r, hr, hres⟩, x, hx, y, hy, he⟩ := extract ha hpos hc α β hw
  have hf : f ∈ Localized C v e i j := ⟨0, by simpa using h⟩
  have hw' : w ∈ germs C.x := ⟨r, hr⟩
  obtain ⟨g, hg, z, hz, hgz⟩ := R.first hf α (β+1)
    (add_mem (mul_mem R.tReg hx) (mul_mem (pow_mem R.uReg β) hw')) hy (by linear_combination he)
  obtain ⟨s, hs', p, hp, heq⟩ := R.second hg β hx (add_mem hw' (mul_mem R.uReg hz))
    (by linear_combination hgz)
  obtain ⟨u, hu, hu0⟩ := R.zero hp hz
  refine ⟨s, hs', u+r, ?_, ?_⟩
  · rw [map_add, hu, hr, heq]
    ring
  · rw [map_add, hu0, zero_add, hres]

end Raising

end BCHM.Comparison.InitialForm
end
end

