module

public import BCHM.Session2.RestrictedOrders
public import BCHM.Session2.FiniteCover
import BCHM.Session2.Joint
import BCHM.Session2.Residues
import BCHM.Session1.FrameRelations
import BCHM.Session4.DirSNC
import BCHM.Adjunction
import BCHM.Session2.AdjunctionBaseChange
import Mathlib.Tactic.Linarith

/-! Rational representatives from the original affine base.
At a retained crossing the original contraction is an isomorphism.
Consequently every element of the field of the common cut is the
restriction of a single rational function on the original base. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k}

theorem through {i : Z.S ⟶ Y.S} {π : Y.S ⟶ X.S} {a : X.F} {b : Z.F}
    (h : RestrictsFunction (i ≫ π) a b) :
    ∃ c, RestrictsFunction π a c ∧ RestrictsFunction i c b := by
  obtain ⟨u,hu,hb⟩ := h
  rw [Scheme.Hom.stalkMap_comp] at hb
  rw [← hu]
  exact ⟨_,restrict_germ π (i (genericPoint Z.S)) u,π.stalkMap _ u,rfl,hb⟩

theorem along {i : Z.S ⟶ Y.S} {π : Y.S ⟶ X.S} {a : X.F} {b : Y.F} {c : Z.F}
    (hi : i (genericPoint Z.S) = genericPoint Y.S)
    (h : RestrictsFunction π a b) (hc : RestrictsFunction i b c) :
    RestrictsFunction (i ≫ π) a c := by
  have hr : Reg ((i ≫ π) (genericPoint Z.S)) a := by
    rw [Scheme.Hom.comp_apply,hi]
    obtain ⟨u,hu,_⟩ := h
    exact ⟨u,hu⟩
  obtain ⟨u,hu⟩ := hr
  have h' : RestrictsFunction (i ≫ π) a ((i ≫ π).stalkMap (genericPoint Z.S) u) :=
    ⟨u,hu,rfl⟩
  obtain ⟨d,hd,he⟩ := through h'
  rw [restrictUnique hd h] at he
  exact (restrictUnique he hc) ▸ h'

theorem pullRes (a : Modification X Y) (f : Y.F) : RestrictsFunction a.f f (a.pull f) := by
  have h : Reg (a.f (genericPoint X.S)) f := by
    rw [Adjunction.mapGeneric]
    refine ⟨f,?_⟩
    change Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) f = f
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨t,rfl⟩ := h
  have ht := restrict_germ a.f (genericPoint X.S) t
  rwa [a.pull_stalk] at ht

theorem representative [IsAlgClosed k] {D : TwoFloors X W} {C : Crossing D}
    (hc : Retained C) (G : Cut C) (hg : G.Valid) (b : G.G.F) :
    ∃ a : W.F, RestrictsFunction G.π a b ∧ G.reduces (D.f.pull a) b := by
  have hi := smallIsoAt D.f D.dlt.1.2.1.1 D.contr.2.1 D.small (D.f.f C.x)
    (.inl (le_of_eq hc))
  have := Directed.iso_stalk D.f C.x hi
  obtain ⟨u,hu⟩ := G.onto b
  obtain ⟨v,hv⟩ := (ConcreteCategory.bijective_of_isIso (D.f.f.stalkMap C.x)).surjective u
  let a := algebraMap _ W.S.functionField v
  have hred : G.reduces (D.f.pull a) b := by
    exact ⟨u,by rw [← hv,D.f.pull_stalk],hu⟩
  obtain ⟨hη,_,_,_,_,_,R,_,_,_,⟨E,ν,e,_,_,_,_,_,h⟩,_⟩ := hg
  obtain ⟨c,hc,hc'⟩ := h _ _ hred
  have hg' : Reg (G.π (genericPoint G.G.S)) a := by
    rw [hη]
    exact ⟨v,rfl⟩
  have hr : Reg ((R.ν.ι ≫ D.f.f) (genericPoint R.U.S)) a := by
    rw [Scheme.Hom.comp_apply,R.ν.generic]
    have hs : D.S.val ⤳ C.x := specializes_iff_mem_closure.mpr
      (show C.x ∈ D.S.locus ∩ D.A.locus by rw [C.cut]; exact subset_closure rfl).1
    exact (hs.map D.f.f.continuous).mem_open (FiniteCover.regOpen a) ⟨v,rfl⟩
  obtain ⟨s,hs⟩ := hr
  let d := (R.ν.ι ≫ D.f.f).stalkMap (genericPoint R.U.S) s
  have hd : RestrictsFunction (R.ν.ι ≫ D.f.f) a d := ⟨s,hs,rfl⟩
  obtain ⟨z,hz,hz'⟩ := through hd
  rw [restrictUnique hz (pullRes D.f a)] at hz'
  rw [restrictUnique hz' hc] at hd
  have hC := along (Adjunction.mapGeneric R.r) hd (pullRes R.r c)
  rw [R.comm] at hC
  obtain ⟨t,ht,ht'⟩ := through hC
  have he : R.field c = t := by
    have hn := restrictUnique ht' (pullRes R.s t)
    change R.s.pull.symm (R.r.pull c) = t
    rw [hn,R.s.pull.symm_apply_apply]
  rw [he] at hc'
  obtain ⟨w,hw⟩ := hg'
  have hb : RestrictsFunction G.π a (G.π.stalkMap (genericPoint G.G.S) w) := ⟨w,hw,rfl⟩
  have hh : RestrictsFunction (ν.ι ≫ R.π) a (G.π.stalkMap (genericPoint G.G.S) w) := by
    rw [e]
    exact hb
  obtain ⟨l,hl,hl'⟩ := through hh
  rw [restrictUnique hl ht] at hl'
  exact ⟨a,(restrictUnique hl' hc') ▸ hb,hred⟩

theorem transferSections (hx : IsNormal X.S) {π : Y.S ⟶ X.S}
    {M : Divisor X} {H : Divisor Y} {a : X.F} {b : Y.F} {n : ℕ}
    (hr : Restriction π M H) (hb : b ≠ 0) (h : RestrictsFunction π a b)
    (hs : IsSection M ⊤ n a) :
    IsSection H ⊤ n b ∧ ∀ y, GeneratesAt M n a (π y) → GeneratesAt H n b y := by
  have ha : a ≠ 0 := fun hz => hb (restrictUnique h
    ⟨0,(map_zero _).trans hz.symm,map_zero (π.stalkMap _).hom⟩)
  have hpos := restrictionNat hr n
  have hneg : Restriction π (-(n • M)) (-(n • H)) := by
    simpa using restrictionSub (restrictionNat hr 0) hpos
  have hp (P : Prime Y) : 0 ≤ (ord P b : ℝ) + (n • H) P :=
    restrictionOrder hx π P _ hb (sectionOn.mp hs _ trivial) h hpos
  refine ⟨(unroundedSectionTest _ _ _ _ hb).mpr (fun P _ => by simpa [nsmul_eq_mul] using hp P),?_⟩
  rintro y ⟨_,V,hV,hg⟩
  refine ⟨hb,π ⁻¹ᵁ V,hV,fun P hP => ?_⟩
  have hi : Local (-(n • M)) (π P.val) a⁻¹ := by
    refine .inr fun Q hQ => ?_
    have he := hg Q (hQ.mem_open V.isOpen hP)
    rw [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.nsmul_apply,nsmul_eq_mul]
    unfold ord at he
    linarith
  have hn := restrictionOrder hx π P _ (inv_ne_zero hb) hi (restrict_inv h hb) hneg
  have hl := hp P
  simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.nsmul_apply,
    nsmul_eq_mul] at hl hn ⊢
  linarith

end BCHM.Comparison.PencilReturn
end
end
