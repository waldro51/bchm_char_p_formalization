module

public import BCHM.Session2.AmbientMoving
import BCHM.Session2.ChartBase
import BCHM.Session2.ChartOpen
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Pushforward of the free system. The affine system downstairs realizes
every prescribed prime order. Smallness identifies its sections with
the whole system on the original model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution
variable {k : Type u} [Field k] {X Y W : Variety k}

theorem away (a : Modification X W) (hw : IsNormal W.S) {D : Divisor X} {H : Divisor W}
    (h : PushesTo a D H) (x : X.S) (hi : IsoAt a.f (a.f x)) (hx : x ∉ support D) :
    a.f x ∉ support H := by
  obtain ⟨U,hxU,hu⟩ := hi
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  intro hm
  obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp hm
  obtain ⟨P,hP,_⟩ := a.primeOver hw Q
  have hPQ : Q.locus ⊆ a.f '' P.locus := closure_minimal
    (Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,hP⟩) (a.f.isClosedMap _ isClosed_closure)
  obtain ⟨y,hy,he⟩ := hPQ hxQ
  have hyU : a.f y ∈ U := he.symm ▸ hxU
  let y' : a.f ⁻¹ᵁ U := ⟨y,hyU⟩
  let x' : a.f ⁻¹ᵁ U := ⟨x,hxU⟩
  have hxy : y' = x' := (a.f ∣_ U).homeomorph.injective (Subtype.ext
    ((morphismRestrict_base_coe a.f U y').trans (he.trans (morphismRestrict_base_coe a.f U x').symm)))
  have hmem : P ∈ D.support := Finsupp.mem_support_iff.mpr (by
    rw [h Q P hP];exact Finsupp.mem_support_iff.mp hQ)
  exact hx (Set.mem_iUnion₂.mpr ⟨P,hmem,(show y = x from congrArg Subtype.val hxy) ▸ hy⟩)

theorem generatePrime [IsAffine W.S] (hw : IsNormal W.S) {D : Divisor W}
    (hd : IntegralDiv D) (P : Prime W) :
    ∃ t ∈ Sections D, t ≠ 0 ∧ (ord P t:ℝ) + D P = 0 := by
  have := primeDVR hw P
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible (W.S.presheaf.stalk P.val)
  let u := algebraMap (W.S.presheaf.stalk P.val) W.S.functionField v
  have hu : u ≠ 0 := Scheme.algebraMap_functionField_ne_zero hv.ne_zero
  have ho : ord P u = 1 := Scheme.ord_algebraMap_irreducible hv
  obtain ⟨z,hz⟩ := hd P
  let t := u^(-z)
  have ht : t ≠ 0 := zpow_ne_zero _ hu
  obtain ⟨F,hF,_⟩ := principalExists t ht
  have he : (F+D) P = 0 := by
    rw [Finsupp.add_apply,hF.2,hz,ord,show t = u^(-z) from rfl,
      Scheme.ord_zpow,show Scheme.ord u P.val = 1 from ho,mul_one,Int.cast_neg,neg_add_cancel]
  obtain ⟨s,hs,hle,_,V,hv,hg⟩ := Systems.avoid hw (F+D) P.val (Refinement.primeOutside he)
  have eq (Q : Prime W) :
      (ord Q (s*t):ℝ)+D Q = (ord Q s:ℝ)+(F+D) Q := by
    rw [Finsupp.add_apply,hF.2,ord,Scheme.ord_mul hs ht,Int.cast_add,add_assoc]
    rfl
  refine ⟨s*t,fun _ => .inr fun Q _ => (eq Q).symm ▸ hle Q,mul_ne_zero hs ht,?_⟩
  rw [eq]
  simpa using hg P hv

theorem Free.push [IsAffine W.S] (a : Modification Y W) (hw : IsNormal W.S)
    (hy : IsNormal Y.S) {D : Divisor W} {H : Divisor Y} (hd : IntegralDiv D)
    (h : Free a D H) : PushesTo a H D := by
  intro P Q hQ
  obtain ⟨s,hs,hs0,he⟩ := generatePrime hw hd P
  have hl := sectionAtPrime (h.sections s hs) ((map_ne_zero _).mpr hs0) Q
  rw [a.ord_pull hw hy Q P hQ] at hl
  obtain ⟨t,ht,ht0,V,hv,hg⟩ := h.gen Q.val
  have hh := hg Q hv
  rw [a.ord_pull hw hy Q P hQ,Nat.cast_one,one_mul] at hh
  have hu := sectionAtPrime ht ((map_ne_zero _).mp ht0) P
  linarith only [he,hl,hh,hu]

theorem sectionsDown (a : Modification X W) (hw : IsNormal W.S) (hx : IsNormal X.S)
    {D : Divisor X} {H : Divisor W} (hd : PushesTo a D H) (s : X.F)
    (hs : s ∈ Sections D) : a.pull.symm s ∈ Sections H := by
  intro w
  by_cases hn : a.pull.symm s = 0
  · exact .inl hn
  have hs' : s ≠ 0 := (map_ne_zero _).mp hn
  refine .inr fun P _ => ?_
  obtain ⟨Q,hq,_⟩ := a.primeOver hw P
  rw [← a.ord_pull hw hx Q P hq, RingEquiv.apply_symm_apply,← hd P Q hq]
  exact sectionAtPrime hs hs' Q

theorem freeOnSmall [IsAffine W.S] (a : Modification X W) (hw : IsNormal W.S)
    (hx : IsNormal X.S) (D : Divisor X) (hd : IntegralDiv D) :
    ∃ I : X.S.IdealSheafData,
      (∀ x, IsoAt a.f (a.f x) → x ∉ support D → x ∉ I.support) ∧
      ∀ {Y : Variety k} (g : Modification Y X), IsNormal Y.S →
        (∀ y, InvertibleAt (I.comap g.f) y) →
        Small a → ∃ H : Divisor Y, Cartier H ∧ Nef (g.f ≫ a.f) H ∧ PushesTo g H D ∧
          ∀ s ∈ Sections D, g.pull s ∈ Sections H := by
  obtain ⟨R,hr,_⟩ := pushforwardUnique a hw hx D
  have hir : IntegralDiv R := by
    intro P
    obtain ⟨Q,hq,_⟩ := a.primeOver hw P
    rw [← hr P Q hq]
    exact hd Q
  obtain ⟨I,hoff,h⟩ := productFree hw R
  refine ⟨I.comap a.f,fun x hi hx' => ?_,?_⟩
  · rw [Scheme.IdealSheafData.support_comap]
    exact hoff _ (away a hw hr x hi hx')
  intro Y g hy hg hsmall
  let b := compose a g
  obtain ⟨H,hH⟩ := h b (by
    change ∀ y, InvertibleAt (I.comap (g.f ≫ a.f)) y
    rw [Scheme.IdealSheafData.comap_comp]
    exact hg)
  refine ⟨H,hH.cartier,hH.nef hy,?_,?_⟩
  · intro Q E he
    let P : Prime W := ⟨a.f Q.val,hsmall Q⟩
    exact (Free.push b hw hy hir hH P E (by
      change a.f (g.f E.val) = a.f Q.val; rw [he])).trans (hr P Q rfl).symm
  · intro s hs
    have h' := hH.sections _ (sectionsDown a hw hx hr s hs)
    rwa [← pull_comp a g b rfl,RingEquiv.apply_symm_apply] at h'

end BCHM.Comparison.Ambient
end
