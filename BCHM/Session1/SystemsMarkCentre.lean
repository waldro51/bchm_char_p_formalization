module

public import BCHM.Session1.SystemsOrders
import BCHM.Session3.GStepsSupport
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A marked Cartier divisor over an exceptional centre. Connectedness
forces an intersection with the strict transform of some marked prime,
even if individual components of the mark are not rational Cartier. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Meeting
variable {k : Type u} [Field k] {X Y : Variety k}

theorem markedCrossing (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} (hq : QCartier D) (hd : 0 ≤ D)
    (R : Prime Y) (he : Exceptional a R) (hc : a.f R.val ∈ support D) :
    ∃ (Q F : Prime Y) (P : Prime X) (y : Y.S),
      Exceptional a Q ∧ a.f F.val = P.val ∧ D P ≠ 0 ∧
      y ∈ Q.locus ∧ y ∈ F.locus ∧ a.f y = a.f R.val := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have hconn := a.f.isConnected_preimage_singleton_of_isIso_app
    (NV.contractionOfModification a hx).2.2.2 (a.f R.val)
  obtain ⟨H,hH,_,hpush⟩ := pullbackExists hx hy a D (qCartierReal hq)
  let A := insert R (H.support.filter (Exceptional a))
  let B := H.support.filter fun F => ¬ Exceptional a F
  let U := ⋃ E ∈ A, E.locus
  let V := ⋃ F ∈ B, F.locus
  have hU : IsClosed U := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hV : IsClosed V := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hcov : a.f ⁻¹' {a.f R.val} ⊆ U ∪ V := by
    intro y hy'
    have hm : y ∈ support H := by
      rw [Graphs.pull_support_eq hx hy hq hd hH,Set.mem_preimage,
        show a.f y = a.f R.val from hy']
      exact hc
    obtain ⟨E,hE,he'⟩ := Set.mem_iUnion₂.mp hm
    by_cases h : Exceptional a E
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨E,Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hE,h⟩),he'⟩)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨E,Finset.mem_filter.mpr ⟨hE,h⟩,he'⟩)
  have hright : (a.f ⁻¹' {a.f R.val} ∩ V).Nonempty := by
    obtain ⟨P,hP,hz⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨F,hF,_⟩ := a.primeOver hx P
    have hn : ¬ Exceptional a F := by simp [Exceptional,hF,P.property]
    have hf : F ∈ H.support := Finsupp.mem_support_iff.mpr
      ((hpush P F hF).trans_ne (Finsupp.mem_support_iff.mp hP))
    have him : P.val ∈ a.f '' F.locus := ⟨F.val,subset_closure rfl,hF⟩
    obtain ⟨y,hy',he'⟩ : a.f R.val ∈ a.f '' F.locus :=
      closure_minimal (Set.singleton_subset_iff.mpr him)
        (a.f.isClosedMap _ isClosed_closure) hz
    exact ⟨y,he',Set.mem_iUnion₂.mpr ⟨F,Finset.mem_filter.mpr ⟨hf,hn⟩,hy'⟩⟩
  obtain ⟨y,he',hA,hB⟩ := isPreconnected_closed_iff.mp hconn.2 U V hU hV hcov
    ⟨R.val,rfl,Set.mem_iUnion₂.mpr ⟨R,Finset.mem_insert_self _ _,subset_closure rfl⟩⟩ hright
  obtain ⟨Q,hQ,hq'⟩ := Set.mem_iUnion₂.mp hA
  obtain ⟨F,hF,hf⟩ := Set.mem_iUnion₂.mp hB
  obtain ⟨hF',hn⟩ := Finset.mem_filter.mp hF
  have hQ' : Exceptional a Q := by
    rcases Finset.mem_insert.mp hQ with rfl|h
    · exact he
    exact (Finset.mem_filter.mp h).2
  let P : Prime X := ⟨_,not_not.mp hn⟩
  exact ⟨Q,F,P,y,hQ',rfl,(hpush P F rfl).symm.trans_ne
    (Finsupp.mem_support_iff.mp hF'),hq',hf,he'⟩

end BCHM.Bounded.Meeting
end
