module

public import BCHM.Session4.FibreBig
public import BCHM.Session5.DesParts
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A basepoint-free power on the generic fibre is generated there
by the global rational sections after clearing vertical poles. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y : Variety k} {R : Scheme.{u}}
  {D : Divisor X} {L : Line X.S} {π : X.S ⟶ Y.S} {m : ℕ}

set_option backward.isDefEq.respectTransparency false in
private theorem genericCoordinate (j : R ⟶ X.S) [IsPreimmersion j]
    (z : R) (hz : j z = genericPoint X.S) (V : X.S.Opens) (s : Γ(R,⊤ ⊓ j ⁻¹ᵁ V)) :
    ∃ w : X.F, ∀ y, ∀ hy : j y ∈ V, ∃ a : X.S.presheaf.stalk (j y),
      algebraMap _ X.F a = w ∧
      j.stalkMap y a = R.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ V) y ⟨trivial,hy⟩ s := by
  by_cases hV : j z ∈ V
  swap
  · refine ⟨0,fun y hy => ?_⟩
    have h : j z ⤳ j y := hz.symm ▸ genericPoint_specializes (j y)
    exact (hV (h.mem_open V.isOpen hy)).elim
  obtain ⟨a,ha⟩ := j.stalkMap_surjective z (R.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ V) z ⟨trivial,hV⟩ s)
  refine ⟨algebraMap _ X.F a,fun y hy => ?_⟩
  obtain ⟨b,hb⟩ := j.stalkMap_surjective y (R.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ V) y ⟨trivial,hy⟩ s)
  refine ⟨b,?_,hb⟩
  have h : z ⤳ y := j.isEmbedding.isInducing.specializes_iff.mp (by rw [hz]; exact genericPoint_specializes _)
  have hinj (x : X.S) (hx : x = genericPoint X.S)
      (u : X.S.presheaf.stalk x ⟶ R.presheaf.stalk z) : Function.Injective u := by
    subst x
    exact (show X.F →+* R.presheaf.stalk z from u.hom).injective
  rw [← RationalFrames.specialize (j.base.hom.map_specializes h)]
  apply congrArg (algebraMap (X.S.presheaf.stalk (j z)) X.F)
  apply hinj (j z) hz (j.stalkMap z)
  erw [Scheme.Hom.stalkSpecializes_stalkMap_apply j _ _ h,hb,ha,TopCat.Presheaf.germ_stalkSpecializes_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem genericRationalSection (hL : Presents L D)
    (j : R ⟶ X.S) [IsPreimmersion j] (hz : genericPoint X.S ∈ Set.range j)
    (hg : Generates L j m ⊤) (x : R) :
    ∃ t : X.F, t ≠ 0 ∧
      (∀ P : Prime X, P.val ∈ Set.range j → 0 ≤ (ord P t : ℝ) + m * D P) ∧
      (∀ P : Prime X, P.val ⤳ j x → (ord P t : ℝ) + m * D P = 0) := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨f,hf,htr⟩ := hL
  obtain ⟨s,hs,i,hi,hu⟩ := hg x trivial
  choose w hw using fun l => genericCoordinate j z hz (L.V l) (s l)
  obtain ⟨a,ha,he⟩ := hw i x hi.2
  have hau := (isUnit_map_iff (j.stalkMap x).hom a).mp (he.symm ▸ hu)
  have hwne : w i ≠ 0 := ha ▸ (hau.map (algebraMap _ X.F)).ne_zero
  let t := w i / f i ^ m
  have ht := div_ne_zero hwne (pow_ne_zero m (hf i).1)
  have hα (l : L.I) (h : j z ∈ L.V l) : w l = t * f l ^ m := by
    have hi' : j z ∈ L.V i := (show j z ⤳ j x from
      hz.symm ▸ genericPoint_specializes (j x)).mem_open (L.V i).isOpen hi.2
    have : Nonempty ((L.V l ⊓ L.V i) : X.S.Opens) := ⟨⟨j z,h,hi'⟩⟩
    obtain ⟨b,hb,hb'⟩ := hw l z h
    obtain ⟨c,hc,hc'⟩ := hw i z hi'
    have hcomp : w l = (f l / f i)^m * w i := by
      rw [← htr l i,← X.S.algebraMap_germ_eq_germToFunctionField
        (show j z ∈ (L.V l ⊓ L.V i : X.S.Opens) from ⟨h,hi'⟩),← hb,← hc,← map_pow,← map_mul]
      apply congrArg (algebraMap (X.S.presheaf.stalk (j z)) X.F)
      have hinj (y : X.S) (hy : y = genericPoint X.S)
          (u : X.S.presheaf.stalk y ⟶ R.presheaf.stalk z) : Function.Injective u := by
        subst y
        exact (show X.F →+* R.presheaf.stalk z from u.hom).injective
      apply hinj (j z) hz (j.stalkMap z)
      erw [map_mul,map_pow,hb',hc',hs l i z trivial h hi']
    rw [hcomp,div_pow]
    unfold t
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]
  have hord (l : L.I) (P : Prime X) (hp : P.val ∈ L.V l) :
      (ord P t : ℝ) + m * D P = X.S.ord (t * f l ^ m) P.val := by
    rw [(hf l).2 P hp,Scheme.ord_mul ht (pow_ne_zero m (hf l).1),Scheme.ord_pow]
    simp [ord,t]
  refine ⟨t,ht,fun P hP => ?_,fun P hP => ?_⟩
  · obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (show P.val ∈ iSup L.V by rw [L.cover]; trivial)
    have hl' : j z ∈ L.V l := by
      rw [hz]
      exact (genericPoint_specializes P.val).mem_open (L.V l).isOpen hl
    obtain ⟨y,hy⟩ := hP
    obtain ⟨b,hb,_⟩ := hw l y (hy.symm ▸ hl)
    rw [hord l P hl,← hα l hl',← hy,← hb]
    have hbne : b ≠ 0 := fun he => (mul_ne_zero ht (pow_ne_zero m (hf l).1))
      ((hα l hl').symm.trans (hb.symm.trans (by rw [he,map_zero])))
    exact_mod_cast Scheme.ord_algebraMap_nonneg hbne
  · have hi' : j z ∈ L.V i := by
      rw [hz]
      exact (genericPoint_specializes (j x)).mem_open (L.V i).isOpen hi.2
    rw [hord i P (hP.mem_open (L.V i).isOpen hi.2),← hα i hi',← ha,
      ← RationalFrames.specialize hP,Scheme.ord_algebraMap_eq_zero_of_isUnit
        (hau.map (X.S.presheaf.stalkSpecializes hP).hom),Int.cast_zero]

/-- A single power whose complete system has no base points above the
generic point. Clearing poles is done separately for each generator. -/
theorem Fibrewise.genericSystem [IsAffine Y.S]
    (hx : IsNormal X.S) (hs : Function.Surjective π)
    (hL : Presents L D) (hf : ∀ y, Fibrewise π L y) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : X.S, π x = genericPoint Y.S →
      ∃ s : X.F, IsSection D ⊤ m s ∧ GeneratesAt D m s x := by
  let η := genericPoint Y.S
  let j := π.fiberι η
  have hz : genericPoint X.S ∈ Set.range j := by
    rw [show j = π.fiberι η from rfl,π.range_fiberι]
    exact genericImage π hs
  obtain ⟨m,hm,hg⟩ := hf η
  refine ⟨m,hm,fun x hx' => ?_⟩
  have hxr : x ∈ Set.range j := by rw [show j = π.fiberι η from rfl,π.range_fiberι]; exact hx'
  obtain ⟨y,rfl⟩ := hxr
  obtain ⟨t,ht,hr,hzero⟩ := genericRationalSection hL j hz hg y
  obtain ⟨T,hT,_⟩ := principalExists t ht
  let B : Divisor X := -(T + m • D) ⊔ 0
  have hv (P : Prime X) (hP : P ∈ B.support) : π P.val ≠ genericPoint Y.S := by
    intro he
    apply Finsupp.mem_support_iff.mp hP
    have h := hr P (by rw [show j = π.fiberι η from rfl,π.range_fiberι]; exact he)
    change (-(T P + (m • D) P)) ⊔ (0 : ℝ) = 0
    rw [Finsupp.smul_apply,nsmul_eq_mul,hT.2]
    exact sup_eq_right.mpr (neg_nonpos.mpr h)
  obtain ⟨J,u,hJ,hle,hj⟩ := principalBoundWhenVertical π hs hx B hv
  have hne := mul_ne_zero ht hJ.1
  have he (P : Prime X) :
      (ord P (t*u) : ℝ) + m * D P = T P + m * D P + J P := by
    rw [hT.2,hJ.2,ord,Scheme.ord_mul ht hJ.1,Int.cast_add]
    unfold ord
    ring
  refine ⟨t*u,(unroundedSectionTest _ _ _ _ hne).mpr (fun P _ => ?_),
    NV.generatesOfLocalOrders hne (fun P hP => ?_)⟩
  · rw [he]
    have h : -(T P + (m • D) P) ≤ J P := le_trans le_sup_left (hle P)
    rw [Finsupp.smul_apply,nsmul_eq_mul] at h
    linarith
  · have hη : π P.val = genericPoint Y.S := by
      have h := hP.map π.continuous
      rw [hx'] at h
      exact (h.antisymm (genericPoint_specializes _)).eq
    rw [he,hj P hη,add_zero,hT.2,hzero P hP]

end BCHM.BPF
end
