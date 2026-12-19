module

public import BCHM.Session2.Sections
import BCHM.Divisors
import BCHM.Session1.ChartClearing
import BCHM.Session1.SystemsTwists
import BCHM.Session5.AmpleSums
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose generators for both polarizations before choosing a fan.
The pole clearing argument is adapted from Session 1's SystemsResolution,
retaining a prescribed point throughout. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Session1
variable {k : Type u} [Field k] {X Z : Variety k} {π : X.S ⟶ Z.S}
  {H : Divisor X} {I : X.S.IdealSheafData}
theorem awaySection [IsAffine Z.S] (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (x : X.S) (hxI : x ∉ I.support) :
    ∃ (m : ℕ) (s : X.F), 0 < m ∧ GeneratesAt H m s x ∧ (∀ P, 0 ≤ (ord P s : ℝ) + m * H P) ∧
    ∀ x : X.S, GeneratesAt H m s x → x ∉ I.support := by
  obtain ⟨m,u,W,hm,hu,hxW,hW,hgen⟩ := ha.2 ⟨⊤, isAffineOpen_top _⟩ x trivial
  have hu0 := ((hgen x).mp hxW).2.1
  obtain ⟨q,hq,hxq⟩ := hW.exists_basicOpen_le
    (V := ⟨_, I.support.isClosed.isOpen_compl⟩) ⟨x,hxI⟩ hxW
  have : Nonempty W := ⟨⟨x,hxW⟩⟩
  let g : X.F := X.S.germToFunctionField W q
  have hg : g ≠ 0 := by
    unfold g
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hxW]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen q x hxW).mp hxq).ne_zero
  have h₁ (P : Prime X) (hp : P.val ∈ W) : 0 ≤ (ord P g : ℝ) + (0 : Divisor X) P := by
    rw [Finsupp.zero_apply, add_zero]
    exact Int.cast_nonneg (Scheme.ord_algebraMap_section_nonneg
      (⟨P.val,hp⟩ : W) (show q ≠ 0 from fun h => hg (by simp [g, h])))
  have h₂ (P : Prime X) (hp : P.val ∈ W) : (ord P u : ℝ) + (m • H) P = 0 := by
    obtain ⟨_, V, hV, he⟩ := ((hgen _).mp hp).2
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using he P hV
  have h₃ (P : Prime X) (_ : P.val ∈ (⊤ : X.S.Opens)) (hp : P.val ∉ W) :
      0 < (ord P u : ℝ) + (m • H) P := by
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    exact generator_boundary hu0 hu P trivial (fun h => hp ((hgen _).mpr ⟨trivial,h⟩))
  obtain ⟨l,hl⟩ := clear_poles 0 (m • H) _ u hg hu0 h₁ h₂ h₃
  let s := g * u ^ l
  have hs : s ≠ 0 := mul_ne_zero hg (pow_ne_zero l hu0)
  have he (P : Prime X) : (ord P (s*u) : ℝ) + ((l+1)*m : ℕ)*H P =
      ((ord P s : ℝ) + (0 + l • (m • H)) P) + ((ord P u : ℝ) + (m • H) P) := by
    simp only [ord, Scheme.ord_mul hs hu0, Int.cast_add, Finsupp.smul_apply, nsmul_eq_mul,
      zero_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨(l+1)*m,s*u,Nat.mul_pos (Nat.succ_pos _) hm,⟨mul_ne_zero hs hu0, X.S.basicOpen q, hxq, ?_⟩,
    fun P => ?_,fun x hv => ?_⟩
  · intro P hp
    have hv := X.S.basicOpen_le q hp
    have hz : ord P g = 0 := by
      rw [ord, show g = X.S.germToFunctionField W q from rfl,
        ← X.S.algebraMap_germ_eq_germToFunctionField hv]
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen q _ hv).mp hp)
    rw [he, h₂ P hv, add_zero, zero_add, Finsupp.smul_apply, nsmul_eq_mul]
    unfold s ord
    rw [Scheme.ord_mul hg (pow_ne_zero l hu0), Scheme.ord_pow, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, show Scheme.ord g P.val = 0 from hz, Int.cast_zero, zero_add,
      ← mul_add, show (Scheme.ord u P.val : ℝ) + _ = 0 from h₂ P hv, mul_zero]
  · rw [he]
    refine add_nonneg (hl P trivial) ?_
    by_cases hp : P.val ∈ W
    · exact (h₂ P hp).ge
    exact (h₃ P trivial hp).le
  · obtain ⟨_,V,hV,hv⟩ := hv
    have hzero (P : Prime X) (hp : P.val ∈ V) : (ord P u : ℝ) + (m • H) P = 0 := by
      by_cases h : P.val ∈ W
      · exact h₂ P h
      exact False.elim ((ne_of_gt (add_pos_of_nonneg_of_pos (hl P trivial) (h₃ P trivial h)))
        ((he P).symm.trans (hv P hp)))
    have hxW' : x ∈ W := (hgen x).mpr ⟨trivial, hu0, V, hV, fun P hp => by
      simpa only [Finsupp.smul_apply, nsmul_eq_mul] using hzero P hp⟩
    have hq' (P : Prime X) (hp : P.val ∈ V ⊓ W) : ord P g = 0 := by
      have h := hv P hp.1
      rw [he, hzero P hp.1, add_zero, zero_add, Finsupp.smul_apply, nsmul_eq_mul] at h
      have hu' := hzero P hp.1
      unfold s ord at h
      rw [Scheme.ord_mul hg (pow_ne_zero l hu0), Scheme.ord_pow, Int.cast_add, Int.cast_mul,
        Int.cast_natCast] at h
      unfold ord at hu'
      have hreal : (Scheme.ord g P.val : ℝ) = 0 := by
        linarith [congrArg (fun z : ℝ => l*z) hu']
      exact_mod_cast hreal
    have : Nonempty (V ⊓ W : X.S.Opens) := ⟨⟨x,hV,hxW'⟩⟩
    obtain ⟨t, ht⟩ := (regularInCodimensionOne hx (V ⊓ W) g⁻¹ fun P hp => by
      simp [ord, show Scheme.ord g P.val = 0 from hq' P hp]).exists
    apply hq
    apply (X.S.mem_basicOpen q x hxW').mpr
    rw [isUnit_iff_exists_inv]
    have hxVW : x ∈ V ⊓ W := ⟨hV,hxW'⟩
    refine ⟨X.S.presheaf.germ (V ⊓ W) x hxVW t, ?_⟩
    apply IsFractionRing.injective _ X.S.functionField
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) (X.S.algebraMap_germ_eq_germToFunctionField hxW' q)
      ((X.S.algebraMap_germ_eq_germToFunctionField hxVW t).trans ht)).trans
      (mul_inv_cancel₀ hg)

private theorem radicalSection (hx : IsNormal X.S) (hc : Cartier H) (I : X.S.IdealSheafData)
    {m : ℕ} {s : X.F} (hs : s ≠ 0)
    (hs' : ∀ P, 0 ≤ (ord P s : ℝ) + m * H P)
    (haway : ∀ x : X.S, GeneratesAt H m s x → x ∉ I.support) (x : X.S) :
    ∃ (U : X.S.affineOpens) (_ : x ∈ U.val) (z : X.F),
      EquationOn H U.val z ∧ ∃ (f : Γ(X.S,U.val)) (_ : Nonempty U.val),
        f ∈ (I.ideal U).radical ∧ X.S.germToFunctionField U.val f = z^m * s := by
  obtain ⟨V,z,hxV,hz,he⟩ := hc x
  obtain ⟨U,hU,hxU,hle⟩ := exists_isAffineOpen_mem_and_subset hxV
  let W : X.S.affineOpens := ⟨U,hU⟩
  have : Nonempty U := ⟨⟨x,hxU⟩⟩
  have hsz (P : Prime X) (hp : P.val ∈ U) :
      (ord P (z^m * s) : ℝ) = (ord P s : ℝ) + m * H P := by
    rw [he P (hle hp),ord,Scheme.ord_mul (pow_ne_zero _ hz) hs,Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,add_comm]
    rfl
  obtain ⟨f,hf⟩ := (regularInCodimensionOne hx U (z^m*s) fun P hp => by
    have hnn : 0 ≤ (ord P (z^m*s) : ℝ) := by rw [hsz P hp]; exact hs' P
    exact_mod_cast hnn).exists
  refine ⟨W,hxU,z,⟨hz,fun P hp => he P (hle hp)⟩,f,this,?_,hf⟩
  change f ∈ I.radical.ideal W
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,
    Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  by_contra hne
  have hm : hU.fromSpec q ∈ X.S.basicOpen f :=
    (hU.fromSpec_preimage_basicOpen f).ge (show q ∈ PrimeSpectrum.basicOpen f from hne)
  refine haway _ ⟨hs,X.S.basicOpen f,hm,fun P hp => ?_⟩ hq
  rw [← hsz P (X.S.basicOpen_le f hp), ← hf, ord,
    ← X.S.algebraMap_germ_eq_germToFunctionField (X.S.basicOpen_le f hp),
    Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen f P.val _).mp hp), Int.cast_zero]

private theorem genPower {x : X.S} {m : ℕ} {f : X.F}
    (h : GeneratesAt H m f x) (r : ℕ) : GeneratesAt H (r*m) (f^r) x := by
  obtain ⟨hf, U, hu, he⟩ := h
  refine ⟨pow_ne_zero _ hf, U, hu, fun P hp => ?_⟩
  rw [ord, Scheme.ord_pow, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc,
    ← mul_add]
  exact mul_eq_zero_of_right _ (he P hp)

theorem genScale {x : X.S} {m d : ℕ} {f : X.F}
    (h : GeneratesAt (d • H) m f x) : GeneratesAt H (m*d) f x := by
  simpa only [GeneratesAt, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc] using h

theorem idealAtPoint [IsAffine Z.S] (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (x : X.S) (hxI : x ∉ I.support) (d N : ℕ) (hd : 0 < d) :
    ∃ (e : ℕ) (b : X.F), 0 < e ∧ N ≤ e ∧ d ∣ e ∧ b ∈ IdealSections I (e • H) ∧
      GeneratesAt H e b x := by
  obtain ⟨m, s, hm, hgen, hs, haway⟩ := awaySection hx ha x hxI
  choose U hxU z hz f hne hf he using radicalSection hx ha.1 I hgen.1 hs haway
  have hex (y) : ∃ n : ℕ, f y ^ n ∈ I.ideal (U y) := hf y
  choose n hn using hex
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun y => ((U y).val : Set X.S)) (fun y => (U y).val.isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hxU y⟩)
  let r := (S.sup n + N + 1)*d
  have hr : S.sup n + N + 1 ≤ r := Nat.le_mul_of_pos_right _ hd
  refine ⟨r*m, s^r, Nat.mul_pos (by omega) hm,
    le_trans (show N ≤ r by omega) (Nat.le_mul_of_pos_right _ hm),
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _, fun y => ?_, genPower hgen r⟩
  obtain ⟨w, hw, hy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
  have hn' : n w ≤ r := (Finset.le_sup hw).trans (by omega)
  have hi : f w ^ r ∈ I.ideal (U w) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn'
    rw [hj, pow_add]
    exact Ideal.mul_mem_right _ _ (hn w)
  have hmem : InIdeal I y ((z w^m * s)^r) := by
    have : Nonempty (U w).val := hne w
    refine ⟨U w, hy, f w ^ r, hi, ?_⟩
    rw [X.S.algebraMap_germ_eq_germToFunctionField hy, map_pow, he]
  have hloc : Local H y (z w)⁻¹ := .inr fun P hp => by
    simp [ord, (hz w).2 P (hp.mem_open (U w).val.isOpen hy)]
  refine ⟨1, fun _ => (z w^m*s)^r, fun _ => (z w)⁻¹^(r*m),
    fun _ => ⟨hmem, localPow hloc _⟩, ?_⟩
  simp only [Finset.univ_unique, Finset.sum_singleton, mul_pow, ← pow_mul, inv_pow,
    Nat.mul_comm m r]
  rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (hz w).1), one_mul]

theorem idealMul {D G : Divisor X} {s t : X.F}
    (hs : s ∈ IdealSections I D) (ht : t ∈ Sections G) :
    t*s ∈ IdealSections I (G+D) := by
  intro y
  obtain ⟨r, a, b, h, eq⟩ := hs y
  refine ⟨r, a, fun i => t*b i, fun i => ⟨(h i).1, localMul (ht y) (h i).2⟩, ?_⟩
  rw [eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def CommonSections (H : Divisor X) (m : ℕ) : Prop :=
  Cartier (m • H) ∧ ∃ (r : ℕ) (f : Fin r → X.F), (∀ i, f i ∈ Sections (m • H)) ∧
    ∀ y : X.S, ∃ i, GeneratesAt H m (f i) y

theorem finiteSpans [IsAffine Z.S] (ha : Ample π H) (hq : QCartier H) :
    ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → CommonSections H m := by
  obtain ⟨d, hd, h⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hq) ha
  choose n t V hn ht hv hav hg using fun x => h.2 ⟨⊤, isAffineOpen_top _⟩ x trivial
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (V x : Set X.S)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  let e := (Fintype.equivFin S).symm
  refine ⟨d * ∏ x ∈ S, n x, Nat.mul_pos hd (Finset.prod_pos fun x _ => hn x), fun m hm => ?_⟩
  have hd' := dvd_trans (dvd_mul_right d _) hm
  obtain ⟨k, hk⟩ := hd'
  have hcart : Cartier (m • H) := by
    rw [hk, Nat.mul_comm, mul_smul]
    exact cartierNat h.1 _
  have hdiv (i : Fin (Fintype.card S)) : n (e i) * d ∣ m := by
    rw [Nat.mul_comm]
    exact dvd_trans (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (e i).property)) hm
  choose u hu using hdiv
  refine ⟨hcart, _, fun i => t (e i) ^ u i, ?_, ?_⟩
  · intro i
    have hsec : t (e i) ∈ Sections (n (e i) • (d • H)) :=
      fun y => sectionOn.mp (ht (e i)) y trivial
    rw [hu i, Nat.mul_comm, mul_smul, mul_smul]
    exact fun y => localPow (hsec y) _
  · intro y
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
    let i := e.symm ⟨x, hx⟩
    have hi : y ∈ V (e i) := by simpa [i] using hy
    refine ⟨i, ?_⟩
    rw [hu i, Nat.mul_comm]
    exact genPower (genScale (((hg _ _).mp hi).2)) _

variable {W : Variety k} {D : TwoFloors X W} {C : Crossing D} {L : Prime X}
theorem sourceOfSpans (G : Cut C) (R : Side C L) (hr : R.Valid)
    {m : ℕ} (hc : Cartier (m • G.H)) (hs : CommonSections R.H m) : SourceWeight G R m := by
  obtain ⟨hm, r, f, hf, hg⟩ := hs
  refine ⟨hm, hc, r, f, hf, hg, fun y hy d hd i => ?_⟩
  have := D.affine
  obtain ⟨a, ha, hamp⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hr.1) hr.2.1
  obtain ⟨N, hN⟩ := hr.2.2.2.2.2.2.2
  obtain ⟨e, b, he, hNe, hde, hb, hy'⟩ := idealAtPoint R.normal hamp y hy d N hd
  have hsub (l : ℕ) (hl : N ≤ l) : IdealSections R.I (l • R.H) ⊆ R.image l 0 := by
    simpa only [Side.weight, zero_smul, add_zero, natCast_zsmul] using
      (hN l 0).2 (by simp; exact_mod_cast hl)
  have he' : N ≤ e*a := hNe.trans (Nat.le_mul_of_pos_right _ ha)
  rw [← mul_smul] at hb
  refine ⟨e*a, 1, b, f i*b, Nat.mul_pos he ha, dvd_mul_of_dvd_left hde _,
    hsub _ he' hb, genScale hy', hsub _ (by rw [one_mul]; omega) ?_, ?_⟩
  · rw [one_mul, add_smul]
    exact idealMul hb (hf i)
  · rw [pow_one, mul_div_cancel_right₀ _ hy'.1]

end BCHM.Comparison
end
end
