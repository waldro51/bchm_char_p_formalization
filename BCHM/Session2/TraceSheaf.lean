module

public import BCHM.Session2.LocalOrders
import BCHM.Session1.ChartClearing
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The image of a twisted additive operator as an ideal sheaf. On a
principal open the preimage can be cleared by a power divisible by the
Frobenius exponent. The localization argument uses the affine-open
description in Session5.DesIdeal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X}
  {x : X.S} {b : X.F} {q : ℕ}

def On (D : Divisor X) (U : X.S.Opens) (b : X.F) := ∀ y ∈ U, Local D y b

theorem onNear (h : Local D x b) : ∃ V : X.S.Opens, x ∈ V ∧ On D V b := by
  by_cases hb : b = 0
  · exact ⟨⊤,trivial,fun _ _ => .inl hb⟩
  obtain ⟨F,hF,_⟩ := principalExists b hb
  let s := (F+D).support.filter (fun P => (F+D) P < 0)
  let V : X.S.Opens := ⟨(⋃ P ∈ s, P.locus)ᶜ,
    (isClosed_biUnion_finset fun _ _ => isClosed_closure).isOpen_compl⟩
  have hval (P) : (F+D) P = (ord P b : ℝ) + D P := by rw [Finsupp.add_apply,hF.2]
  refine ⟨V,?_,fun y hy => .inr fun P hp => ?_⟩
  · intro hm
    obtain ⟨P,hP,hpx⟩ := Set.mem_iUnion₂.mp hm
    have ht := (Finset.mem_filter.mp hP).2
    rw [hval] at ht
    exact ht.not_ge (h.resolve_left hb P (specializes_iff_mem_closure.mpr hpx))
  · rw [← hval]
    by_contra! hneg
    exact hy (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hneg.ne,hneg⟩,specializes_iff_mem_closure.mp hp⟩)

theorem onOfOrd {U : X.S.Opens}
    (h : ∀ P : Prime X, P.val ∈ U → 0 ≤ (ord P b : ℝ) + D P) :
    On D U b := fun _ hy => .inr fun P hp => h P (hp.mem_open U.isOpen hy)

theorem onRegular {U : X.S.Opens} [Nonempty U] (hx : IsNormal X.S)
    (h : On 0 U b) : ∃ t, X.S.germToFunctionField U t = b := by
  by_cases hb : b = 0
  · exact ⟨0,by rw [hb,map_zero]⟩
  exact (regularInCodimensionOne hx U b fun P hp => by
    have h0 := (h P.val hp).resolve_left hb P (specializes_refl _)
    rw [Finsupp.zero_apply,add_zero] at h0
    exact_mod_cast h0).exists

theorem onSection {U : X.S.Opens} [Nonempty U] (f : Γ(X.S,U)) :
    On 0 U (X.S.germToFunctionField U f) := by
  by_cases hf : f = 0
  · exact fun _ _ => .inl (by rw [hf,map_zero])
  exact onOfOrd fun P hp => by
    rw [Finsupp.zero_apply,add_zero]
    exact Int.cast_nonneg (Scheme.ord_algebraMap_section_nonneg (⟨P.val,hp⟩ : U) hf)

theorem clearInput (hx : IsNormal X.S) {U : X.S.Opens} [Nonempty U] (hq : 0 < q)
    (z : Γ(X.S,U)) (hz : z ≠ 0) (h : On D (X.S.basicOpen z) b) :
    ∃ N : ℕ, On D U (((X.S.germToFunctionField U z)^N)^q*b) := by
  by_cases hb : b = 0
  · exact ⟨0, fun _ _ => .inl (by rw [hb,mul_zero])⟩
  let g := X.S.germToFunctionField U z
  have hg : g ≠ 0 := (map_ne_zero_iff _ (X.S.germToFunctionField_injective U)).mpr hz
  have hc (P : Prime X) (hp : P.val ∈ X.S.basicOpen z) :
      0 ≤ (ord P b : ℝ) + D P := (h _ hp).resolve_left hb P (specializes_refl _)
  have h₀ (P : Prime X) (hp : P.val ∈ X.S.basicOpen z) :
      (ord P (g^q) : ℝ) + (0 : Divisor X) P = 0 := by
    have ho : ord P g = 0 :=
      Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,X.S.basicOpen_le z hp⟩ hp
    simp [ord, show Scheme.ord g P.val = 0 from ho]
  have h₁ (P : Prime X) (hp : P.val ∈ U) (hn : P.val ∉ X.S.basicOpen z) :
      0 < (ord P (g^q) : ℝ) + (0 : Divisor X) P := by
    have := primeDVR hx P
    have ho : 1 ≤ ord P g :=
      (Scheme.one_le_ord_iff_notMem_basicOpen ⟨P.val,hp⟩ hz).mpr hn
    rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_pow]
    exact Int.cast_pos.mpr (mul_pos (by exact_mod_cast hq) ho)
  obtain ⟨N,hN⟩ := Session1.clear_poles D 0 b (g^q) hb (pow_ne_zero _ hg) hc h₀ h₁
  refine ⟨N,?_⟩
  change On D U ((g^N)^q*b)
  rw [mul_comm,← pow_mul,Nat.mul_comm,pow_mul]
  exact onOfOrd (fun P hp => by simpa using hN P hp)

structure ImageMap (D : Divisor X) (q : ℕ) where
  T : X.F →+ X.F
  positive : 0 < q
  linear : ∀ s t, T (s^q*t) = s*T t
  regular : ∀ x b, Local D x b → Local 0 x (T b)

namespace ImageMap
variable (F : ImageMap D q)

def ideal (hx : IsNormal X.S) (U : X.S.affineOpens) : Ideal Γ(X.S,U.val) where
  carrier := {s | ∀ (_ : Nonempty U.val), ∃ b, On D U.val b ∧
    F.T b = X.S.germToFunctionField U.val s}
  zero_mem' := fun _ => ⟨0,fun _ _ => .inl rfl,by simp⟩
  add_mem' := by
    intro a b ha hb h
    obtain ⟨u,hu,hu'⟩ := ha h
    obtain ⟨v,hv,hv'⟩ := hb h
    refine ⟨u+v,fun x hx' => ?_,by rw [map_add,hu',hv',map_add]⟩
    have hn : Local D x (-v) := by simpa [Local,ord] using hv x hx'
    simpa only [sub_neg_eq_add] using localSub hx (hu x hx') hn
  smul_mem' := by
    intro a b hb h
    have : Nonempty U.val := h
    obtain ⟨v,hv,hv'⟩ := hb h
    refine ⟨(X.S.germToFunctionField U.val a)^q*v,fun x hx' => ?_,?_⟩
    · simpa using localMul (localPow (onSection a x hx') q) (hv x hx')
    rw [smul_eq_mul,F.linear,hv',map_mul]

theorem ideal_map (hx : IsNormal X.S) (U : X.S.affineOpens) (f : Γ(X.S,U.val)) :
    (F.ideal hx U).map (X.S.presheaf.map (homOfLE (X.S.basicOpen_le f)).op).hom =
      F.ideal hx (X.S.affineBasicOpen f) := by
  let V := X.S.basicOpen f
  let r := (X.S.presheaf.map (homOfLE (X.S.basicOpen_le f)).op).hom
  have hres [Nonempty U.val] [Nonempty V] (a : Γ(X.S, U.val)) :
      X.S.germToFunctionField V (r a) = X.S.germToFunctionField U.val a :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hall (hV : Nonempty V) : Nonempty U.val := by
    obtain ⟨x,hx⟩ := Classical.choice hV
    exact ⟨⟨x,X.S.basicOpen_le f hx⟩⟩
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha hV
    have : Nonempty V := hV
    have ht := hall hV
    obtain ⟨b,hb,h⟩ := ha ht
    exact ⟨b,fun x hx => hb x (X.S.basicOpen_le f hx),h.trans (hres a).symm⟩
  intro z hz
  by_cases hv : V = ⊥
  · have : Subsingleton Γ(X.S, V) := by rw [hv]; infer_instance
    exact (Subsingleton.elim (0 : Γ(X.S, V)) z) ▸ Ideal.zero_mem _
  have : Nonempty V := (Set.ne_empty_iff_nonempty.mp (show (V : Set X.S) ≠ ∅
    from fun e => hv (Opens.ext e))).to_subtype
  have ht := hall this
  have hf : f ≠ 0 := fun e => hv (by simp [V,e])
  have inst := U.property.isLocalization_basicOpen f
  change z ∈ (F.ideal hx U).map (algebraMap Γ(X.S, U.val) Γ(X.S, V))
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq (.powers f) z
  have ha : r a ∈ F.ideal hx (X.S.affineBasicOpen f) := by
    change algebraMap Γ(X.S, U.val) Γ(X.S, V) a ∈ _
    rw [← IsLocalization.mk'_spec' _ _ s]
    exact Ideal.mul_mem_left _ _ hz
  obtain ⟨b,hb,h⟩ := ha this
  obtain ⟨N,hN⟩ := clearInput hx F.positive f hf hb
  apply (IsLocalization.mk'_mem_map_algebraMap_iff (.powers f) _ _ _ _).mpr
  refine ⟨f^N,⟨N,rfl⟩,fun _ => ⟨_,hN,?_⟩⟩
  have he : F.T b = X.S.germToFunctionField U.val a := h.trans (hres a)
  rw [F.linear,he,map_mul,map_pow]

def sheaf (hx : IsNormal X.S) : X.S.IdealSheafData where
  ideal := F.ideal hx
  map_ideal_basicOpen := F.ideal_map hx

theorem mem_sheaf (hx : IsNormal X.S) (x : X.S) (f : X.F) :
    InIdeal (F.sheaf hx) x f ↔ ∃ b, Local D x b ∧ F.T b = f := by
  constructor
  · rintro ⟨U,hU,t,ht,rfl⟩
    have : Nonempty U.val := ⟨⟨x,hU⟩⟩
    obtain ⟨b,hb,h⟩ := ht this
    exact ⟨b,hb x hU,h.trans (X.S.algebraMap_germ_eq_germToFunctionField hU t).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨W,hW,hw⟩ := onNear hb
    obtain ⟨U,hU,hxU,hsub⟩ := exists_isAffineOpen_mem_and_subset hW
    have : Nonempty U := ⟨⟨x,hxU⟩⟩
    have hu : On D U b := fun y hy => hw y (hsub hy)
    obtain ⟨t,ht⟩ := onRegular hx (U := U) (b := F.T b)
      (fun y hy => F.regular _ _ (hu y hy))
    exact ⟨⟨U,hU⟩,hxU,t,fun _ => ⟨b,hu,ht.symm⟩,
      (X.S.algebraMap_germ_eq_germToFunctionField hxU t).trans ht⟩

end ImageMap

theorem outsideSupport {I : X.S.IdealSheafData} (h : InIdeal I x 1) : x ∉ I.support := by
  obtain ⟨U,hU,t,ht,he⟩ := h
  have hu : IsUnit (X.S.presheaf.germ U.val x hU t) := by
    have he' : X.S.presheaf.germ U.val x hU t = 1 :=
      IsFractionRing.injective _ X.S.functionField (he.trans (map_one _).symm)
    rw [he']; exact isUnit_one
  intro hx
  have hz := (Scheme.IdealSheafData.mem_support_iff.mp hx) U
  rw [Scheme.mem_zeroLocus_iff] at hz
  exact (hz t ht) ((X.S.mem_basicOpen _ x hU).mpr hu)

end BCHM.Comparison.Frobenius
end
