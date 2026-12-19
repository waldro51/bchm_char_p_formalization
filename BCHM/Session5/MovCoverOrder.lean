module

public import BCHM.Session5.MovPolar
public import BCHM.Session5.UniformOrder
import BCHM.Session5.MovProbe
import BCHM.Session1.Cover
import BCHM.Session1.PrincipalDegree
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Point multiplicity under a finite cover of parametrized curves.
Realize the branch orders by a Cartier divisor on the parameter curve,
then compare each pulled-back uniformizer with the local order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet Session5
variable {k : Type u} [Field k] {X Z : Variety k}

def weights (w : Prime X →₀ ℕ) : Divisor X :=
  w.mapRange Nat.cast Nat.cast_zero

lemma weightEq (w : Prime X →₀ ℕ) (P : Prime X) : weights w P = w P := rfl

lemma weightPos (w : Prime X →₀ ℕ) : 0 ≤ weights w := fun P => Nat.cast_nonneg (w P)

lemma totalWeights (w : Prime X →₀ ℕ) :
    total X (weights w) = ((w.sum (fun _ i => i) : ℕ) : ℝ) := by
  rw [total_eq,Finsupp.sum,Finsupp.sum,Nat.cast_sum]
  have e : (weights w).support = w.support := by ext; simp [weightEq]
  simp only [e,weightEq]

lemma equationAt (C : Curve X) {D : Divisor C.T} (x : C.T.S)
    {f : C.T.F} (hf : f ≠ 0) (h : ∀ Q : Prime C.T, Q.val = x → D Q = (ord Q f : ℝ)) :
    LocalEquation D x f := by
  obtain ⟨G,hG,_⟩ := principalExists f hf
  let T := (D-G).support
  have ht : IsClosed (⋃ P ∈ T, ({P.val} : Set C.T.S)) :=
    isClosed_biUnion_finset fun P _ => curve_prime_closed C P
  refine ⟨⟨_,ht.isOpen_compl⟩,?_,hf,?_⟩
  · intro hm
    obtain ⟨P,hP,he⟩ := Set.mem_iUnion₂.mp hm
    exact Finsupp.mem_support_iff.mp hP (by
      rw [Finsupp.sub_apply,h P (Eq.symm he),hG.2,sub_self])
  · intro P hP
    have hn : P ∉ T := fun hT => hP (Set.mem_iUnion₂.mpr ⟨P,hT,rfl⟩)
    have he := Finsupp.notMem_support_iff.mp hn
    rw [Finsupp.sub_apply,sub_eq_zero,hG.2] at he
    exact he

lemma parameterEquation (C : Curve X) (w : Prime C.T →₀ ℕ) (P : Prime C.T) :
    ∃ t : C.T.S.presheaf.stalk P.val, t ≠ 0 ∧
      LocalEquation (weights w) P.val (algebraMap _ C.T.S.functionField t) ∧
      maximalIdeal (C.T.S.presheaf.stalk P.val) ^ (w P) = Ideal.span {t} := by
  have := primeStalkDVR C.normal P
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible (C.T.S.presheaf.stalk P.val)
  refine ⟨a ^ w P,pow_ne_zero _ ha.ne_zero,
    equationAt C _ (Scheme.algebraMap_functionField_ne_zero (pow_ne_zero _ ha.ne_zero)) ?_,?_⟩
  · intro Q hQ
    rw [show Q = P from Subtype.ext hQ,weightEq,map_pow,ord,Scheme.ord_pow,
      Scheme.ord_algebraMap_irreducible ha]
    simp
  rw [ha.maximalIdeal_eq,Ideal.span_singleton_pow]

lemma weightCartier (C : Curve X) (w : Prime C.T →₀ ℕ) : Cartier (weights w) := by
  intro x
  by_cases h : Order.coheight x = 1
  · let P : Prime C.T := ⟨x,h⟩
    obtain ⟨t,_,V,_⟩ := parameterEquation C w P
    obtain ⟨V,hV⟩ := V
    exact ⟨V,_,hV⟩
  obtain ⟨V,hV⟩ := equationAt C (D := weights w) x (one_ne_zero : (1 : C.T.F) ≠ 0)
    (fun Q e => (h (e ▸ Q.property)).elim)
  exact ⟨V,_,hV⟩

end BCHM.NV.MovingPlace
end

/-! Local comparison of the pullback of the branch divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet Session5
variable {k : Type u} [Field k] {X : Variety k}

lemma mappedOrder (C B : Curve X) (g : B.T.S ⟶ C.T.S) (e : g ≫ C.f = B.f)
    (P : Prime B.T) {t : C.T.S.presheaf.stalk (g P.val)}
    (ht : g.stalkMap P.val t ≠ 0)
    (hl : ∀ u ∈ maximalIdeal (X.S.presheaf.stalk (C.f (g P.val))),
      C.f.stalkMap (g P.val) u ∈ Ideal.span {t}) :
    ∀ u ∈ maximalIdeal (X.S.presheaf.stalk (B.f P.val)),
      B.f.stalkMap P.val u ∈ maximalIdeal _ ^
        (ord P (algebraMap _ B.T.S.functionField (g.stalkMap P.val t))).toNat := by
  rw [← e]
  intro u hu
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (hl u hu)
  rw [Scheme.Hom.stalkMap_comp]
  change g.stalkMap P.val (C.f.stalkMap (g P.val) u) ∈ maximalIdeal _ ^
    (ord P (algebraMap _ B.T.S.functionField (g.stalkMap P.val t))).toNat
  rw [hv,map_mul]
  exact Ideal.mul_mem_right _ _ (orderGreatest B P _ ht).1

set_option maxHeartbeats 1200000 in
lemma scaledOrder [IsAlgClosed k] (C B : Curve X) (g : B.T.S ⟶ C.T.S)
    (hg : g ≫ C.f = B.f) (hs : Function.Surjective g)
    (d : ℕ) (e : C.T.F →+* B.T.F)
    (he : B.T.S.fromSpecStalk (genericPoint B.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S))
    (hd : letI := e.toAlgebra; Module.finrank C.T.F B.T.F = d)
    {x : X.S} {m n : ℕ} (hm : pointOrder C x m) (hn : pointOrder B x n) :
    (d:ℝ) * m ≤ n := by
  obtain ⟨w,rfl,hw⟩ := hm
  obtain ⟨v,rfl,hv⟩ := hn
  have hη : g (genericPoint B.T.S) ∉ support (weights w) := by
    rw [sendGeneric g hs]
    intro h
    obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp h
    have hgen := ((specializes_iff_mem_closure.mpr hp).antisymm
      (genericPoint_specializes P.val)).eq
    exact one_ne_zero (P.property.symm.trans (by rw [hgen]; exact Order.coheight_eq_zero.mpr (fun y _ => (genericPoint_specializes y))))
  obtain ⟨F,hF,_,hf⟩ := traceEffective C.normal g (weightCartier C w) (weightPos w) hη
  rw [← totalWeights w,← totalWeights v,← total_cover C B g hg d e he hd _ F hF]
  suffices F ≤ weights v by
    rw [total_eq,total_eq]
    exact Finsupp.sum_le_sum_index this (fun _ _ => monotone_id) (fun _ _ => rfl)
  intro P
  by_cases hc : Order.coheight (g P.val) = 1
  · let Q : Prime C.T := ⟨g P.val,hc⟩
    obtain ⟨t,_,ht,hs'⟩ := parameterEquation C w Q
    obtain ⟨ht',hF'⟩ := hf P t ht
    rw [hF',weightEq]
    by_cases hx : C.f Q.val = x
    · have hx' : B.f P.val = x := by rw [← hg];exact hx
      have hl := ((hw Q).2 hx).1
      change ∀ u ∈ maximalIdeal (X.S.presheaf.stalk (C.f Q.val)),
        C.f.stalkMap Q.val u ∈ maximalIdeal _ ^ w Q at hl
      rw [hs'] at hl
      have hle := ((hv P).2 hx').2 (mappedOrder C B g hg P ht' hl)
      exact_mod_cast (Int.toNat_le.mp hle)
    · have h0 := (hw Q).1 hx
      rw [h0,pow_zero,Ideal.one_eq_top] at hs'
      have ht0 : IsUnit t := Ideal.span_singleton_eq_top.mp hs'.symm
      rw [ord,Scheme.ord_algebraMap_eq_zero_of_isUnit (ht0.map (g.stalkMap P.val).hom)]
      simp
  have h₀ : LocalEquation (weights w) (g P.val)
      (algebraMap _ C.T.S.functionField (1 : C.T.S.presheaf.stalk (g P.val))) := by
    rw [map_one]
    exact equationAt C _ one_ne_zero (fun Q h => (hc (h ▸ Q.property)).elim)
  rw [(hf P 1 h₀).2,map_one,map_one,weightEq]
  simp [ord]

end BCHM.NV.MovingPlace
end
