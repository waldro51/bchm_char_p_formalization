module

public import BCHM.Types.BasePointFree
public import BCHM.Types.NefReduction
import BCHM.Session4.FibreDimensions
import BCHM.Session5.MovDegrees
import BCHM.Session5.MovPoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U W Y : Variety k}
variable {π : X.S ⟶ U.S} {L : Divisor X}

theorem genericPointOfSurjection {A B : Variety k} (f : A.S ⟶ B.S)
    (hf : Function.Surjective f) : f (genericPoint A.S) = genericPoint B.S := by
  obtain ⟨x,hx⟩ := hf (genericPoint B.S)
  have hη := (genericPoint_specializes x).map f.continuous
  rw [hx] at hη
  exact (hη.antisymm (genericPoint_specializes _)).eq

theorem graphTargetPositive (G : NR.Graph X) (hg : G.Reduction L)
    (hnef : Nef π L) (hn : ¬ NumEq π L 0) :
    0 < topologicalKrullDim G.Y.S := by
  obtain ⟨d,hd⟩ := Session4.dimensionNatural G.Y
  by_contra h
  have hd₀ : d = 0 := by
    by_contra hd'
    apply h
    rw [hd]
    exact_mod_cast Nat.pos_of_ne_zero hd'
  have : Subsingleton G.Y.S := Session4.pointSubsingleton (show PointBase G.Y by
    change topologicalKrullDim G.Y.S = 0
    simpa [hd₀] using hd)
  obtain ⟨_,V,_,⟨hneV,_,hv⟩,_⟩ := hg
  obtain ⟨y,hy⟩ := hneV
  have hycl : IsClosed ({y} : Set G.Y.S) := by
    rw [show ({y} : Set G.Y.S) = Set.univ from Set.eq_univ_of_forall
      fun z => Subsingleton.elim z y]
    exact isClosed_univ
  have hF : G.fibre y = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z,rfl⟩ := Resolution.surjective G.p x
    exact ⟨z,Subsingleton.elim (G.q z) y,rfl⟩
  apply hn
  rw [NumEq,sub_zero]
  exact ⟨hnef.1,fun C _ => (hv y hy hycl).2 C (hF.symm ▸ Set.subset_univ _)⟩

theorem modificationInjectiveOnOpen (a : Modification W X) (O : X.S.Opens)
    (h : IsIso (a.f ∣_ O)) : Set.InjOn a.f (a.f ⁻¹' (O : Set X.S)) := by
  intro x hx y hy he
  let x' : a.f ⁻¹ᵁ O := ⟨x,hx⟩
  let y' : a.f ⁻¹ᵁ O := ⟨y,hy⟩
  have e : (a.f ∣_ O) x' = (a.f ∣_ O) y' := Subtype.ext
    ((morphismRestrict_base_coe a.f O x').trans
      (he.trans (morphismRestrict_base_coe a.f O y').symm))
  exact congrArg Subtype.val ((a.f ∣_ O).injective e)

private theorem closedCurvePoint (C : Curve X) :
    ∃ t : C.T.S, IsClosed ({C.f t} : Set X.S) := by
  have : LocallyOfFiniteType C.T.toSpec := Session4.finiteTypeStructure C.T
  have : JacobsonSpace C.T.S := LocallyOfFiniteType.jacobsonSpace C.T.toSpec
  obtain ⟨t,_,ht⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set C.T.S).Nonempty) isOpen_univ.isLocallyClosed
  have := X.quasiProjective.isSeparated
  have : IsProper (C.f ≫ X.toSpec) := by
    rw [C.overK]
    exact isProper_of_isProjectiveMorphism _ C.proper
  have : IsProper C.f := IsProper.of_comp C.f X.toSpec
  exact ⟨t,by simpa only [Set.image_singleton] using C.f.isClosedMap _ ht⟩

/-- Every curve in a fibre of the retained proper graph lies over a
closed point of its original reduction base. -/
theorem graphClosedFibre (G : NR.Graph X) (O : X.S.Opens) (V : G.Y.S.Opens)
    (hO : G.ProperOpen O V) (y : G.Y.S) (hy : y ∈ V) (C : Curve X)
    (hC : Set.range (⇑C.f) ⊆ G.fibre y) : IsClosed ({y} : Set G.Y.S) := by
  obtain ⟨t,ht⟩ := closedCurvePoint C
  obtain ⟨z,hz,he⟩ := hC (Set.mem_range_self t)
  change G.q z = y at hz
  have hzO : G.p.f z ∈ O := by
    change z ∈ G.p.f ⁻¹ᵁ O
    rw [hO.2.2]
    change G.q z ∈ V
    rwa [hz]
  have hi : G.p.f ⁻¹' {C.f t} = {z} := by
    ext j
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro hj
      have hjz := hj.trans he.symm
      have hjO : G.p.f j ∈ O := by rwa [hjz]
      exact modificationInjectiveOnOpen G.p O hO.2.1 hjO hzO hjz
    · rintro rfl
      exact he
  have hzclosed : IsClosed ({z} : Set G.Γ.S) := hi ▸ ht.preimage G.p.f.continuous
  have : IsProper G.q := isProper_of_isProjectiveMorphism _ G.proj.1
  simpa only [Set.image_singleton,hz] using G.q.isClosedMap _ hzclosed

/-- Transfer the two curve predicates after comparing the point sets of
fibres on a smaller proper graph open. -/
theorem graphPredicatesAfterRefinement (G : NR.Graph X)
    (O : X.S.Opens) (V : G.Y.S.Opens) (hO : G.ProperOpen O V) (hg : G.Good L V)
    (hdetect : NV.VeryGeneral X (fun x => x ∈ O ∧ ∀ C : Curve X, NV.Meets C x →
      (degree C L = 0 ↔ ∃ y ∈ V, Set.range C.f ⊆ G.fibre y)))
    (a : Modification W X) (b : W.S ⟶ Y.S) (j : Y.S ⟶ G.Y.S)
    (O' : X.S.Opens) (V' : Y.S.Opens) (hsub : O' ≤ O)
    (hne : (O' : Set X.S).Nonempty) (hopen : a.f ⁻¹ᵁ O' = b ⁻¹ᵁ V')
    (hj : ∀ y ∈ V', j y ∈ V)
    (hFsub : ∀ y ∈ V', a.f '' (b ⁻¹' {y}) ⊆ G.fibre (j y))
    (hF : ∀ y ∈ V', IsClosed ({j y} : Set G.Y.S) →
      a.f '' (b ⁻¹' {y}) = G.fibre (j y)) :
    (∀ y ∈ V', ∀ C : Curve X, Set.range C.f ⊆ a.f '' (b ⁻¹' {y}) → degree C L = 0) ∧
      NV.VeryGeneral X (fun x => x ∈ O' ∧ ∀ C : Curve X, NV.Meets C x →
        degree C L = 0 → ∃ y ∈ V', Set.range C.f ⊆ a.f '' (b ⁻¹' {y})) := by
  constructor
  · intro y hy C hC
    have hy' := hj y hy
    have hod := hC.trans (hFsub y hy)
    exact (hg.2.2 _ hy' (graphClosedFibre G O V hO _ hy' C hod)).2 C hod
  · apply NV.VeryGeneral.imp (NV.VeryGeneral.inter hdetect (NV.VeryGeneral.ofOpen O' hne))
    intro x ⟨⟨_,hxG⟩,hx⟩
    refine ⟨hx,fun C hm hd => ?_⟩
    obtain ⟨y,hy,hCy⟩ := (hxG C hm).mp hd
    obtain ⟨z,hz⟩ := Resolution.surjective a x
    have hzb : b z ∈ V' := by
      change z ∈ b ⁻¹ᵁ V'
      rw [← hopen]
      change a.f z ∈ O'
      rwa [hz]
    have hjoin : j (b z) = y := by
      have hFz : x ∈ G.fibre (j (b z)) := hFsub _ hzb ⟨z,rfl,hz⟩
      obtain ⟨z₁,hz₁,he₁⟩ := hFz
      obtain ⟨z₂,hz₂,he₂⟩ := hCy hm
      have ho₁ : G.p.f z₁ ∈ O := he₁.symm ▸ hsub hx
      have ho₂ : G.p.f z₂ ∈ O := he₂.symm ▸ hsub hx
      have he := modificationInjectiveOnOpen G.p O hO.2.1 ho₁ ho₂ (he₁.trans he₂.symm)
      change G.q z₁ = j (b z) at hz₁
      change G.q z₂ = y at hz₂
      exact hz₁.symm.trans (he.symm ▸ hz₂)
    refine ⟨b z,hzb,?_⟩
    have hycl : IsClosed ({j (b z)} : Set G.Y.S) :=
      hjoin.symm ▸ graphClosedFibre G O V hO y hy C hCy
    rw [hF _ hzb hycl,hjoin]
    exact hCy

end BCHM.BPF
end
