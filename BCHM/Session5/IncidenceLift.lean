module

public import BCHM.Session5.MovLifts
public import BCHM.Session5.GraphOpen
public import BCHM.Session5.IncidenceOpen

/-! A general curve lifts across the normalization of the total space.
Its image fills the irreducible Stein fibre through the isomorphism locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X B T W Z U : Variety k} {π : X.S ⟶ U.S}

theorem constantOverFinite {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S]
    (q : S ⟶ Z.S) (v : Z.S ⟶ B.S) [AlgebraicGeometry.IsFinite v]
    (b : B.S) (h : ∀ x, v (q x) = b) (x y : S) : q x = q y := by
  let t : S → v ⁻¹' {b} := fun u => ⟨q u,h u⟩
  have ht : Continuous t := q.continuous.subtype_mk _
  have : DiscreteTopology (v ⁻¹' {b}) :=
    isDiscrete_iff_discreteTopology.mp (v.isDiscrete_preimage_singleton b)
  have he (u : S) : t u = t (genericPoint S) :=
    ((genericPoint_specializes u).map ht).mem_closed isClosed_singleton (Set.mem_singleton _)
  exact congrArg Subtype.val ((he x).trans (he y).symm)

set_option maxHeartbeats 900000 in
theorem liftSteinMember (a : Modification W T) (g : T.S ⟶ B.S) (h : T.S ⟶ X.S)
    (hk : h ≫ X.toSpec = T.toSpec) (f : W.S ⟶ Z.S) (v : Z.S ⟶ B.S)
    [AlgebraicGeometry.IsFinite v] (he : f ≫ v = a.f ≫ g)
    (O : T.S.Opens) [IsIso (a.f ∣_ O)] (z : Z.S) (w : W.S) (hw : f w = z)
    (ho : a.f w ∈ O) (hi : IsIrreducible (f ⁻¹' {z}))
    (C : Curve X) (j : C.T.S ⟶ T.S) (hj : Set.range j = g ⁻¹' {v z})
    (hc : j ≫ h = C.f) :
    ∃ i : C.T.S ⟶ W.S, Set.range i = f ⁻¹' {z} ∧ i ≫ a.f = j := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have he' (x : W.S) : v (f x) = g (a.f x) := congrArg (fun l : W.S ⟶ B.S => l x) he
  have hj' (x : W.S) (hx : f x = z) : a.f x ∈ Set.range j :=
    hj.ge ((he' x).symm.trans (congrArg v hx))
  obtain ⟨s,hs⟩ := hj' w hw
  have hη : j (genericPoint C.T.S) ∈ O :=
    (genericPoint_specializes s).mem_open (j ⁻¹ᵁ O).isOpen (show j s ∈ O from hs.symm ▸ ho)
  have hK : j ≫ T.toSpec = C.T.toSpec := by
    rw [← hk,← Category.assoc,hc,C.overK]
  have hn : ∃ u v, j u ≠ j v := by
    obtain ⟨p,q,hpq⟩ := C.nonconstant
    rw [← hc] at hpq
    exact ⟨p,q,fun e => hpq (congrArg h e)⟩
  let A : Curve T := ⟨C.T,C.normal,C.dim,C.proper,j,hK,hn⟩
  obtain ⟨i,hi'⟩ := liftCurveOverOpen A a.f O hη
  change i ≫ a.f = j at hi'
  have hi'' (u : C.T.S) : a.f (i u) = j u := congrArg (fun l : C.T.S ⟶ T.S => l u) hi'
  have huniq (x : W.S) (hx : a.f x ∈ O) (t : C.T.S) (ht : j t = a.f x) : i t = x :=
    pointUnique (a := a.f) ⟨O,hx,inferInstance⟩ ((hi'' t).trans ht)
  have hconst (t : C.T.S) : v (f (i t)) = v z := by
    rw [he',hi'']
    exact hj.le (Set.mem_range_self t)
  refine ⟨i,Set.Subset.antisymm ?_ ?_,hi'⟩
  · rintro _ ⟨u,rfl⟩
    exact (constantOverFinite (i ≫ f) v _ hconst u s).trans
      ((congrArg f (huniq w ho s hs)).trans hw)
  have : IsProper (i ≫ W.toSpec) := by
    rw [← a.projective.2,← Category.assoc,hi',hK]
    exact isProper_of_isProjectiveMorphism _ C.proper
  have := W.quasiProjective.isSeparated
  have := IsProper.of_comp i W.toSpec
  have hsub : f ⁻¹' {z} ⊆ Set.range i ∪ ((a.f ⁻¹ᵁ O) : Set W.S)ᶜ := by
    intro x hx
    by_cases hxo : a.f x ∈ O
    · obtain ⟨u,hu⟩ := hj' x hx
      exact .inl ⟨u,huniq x hxo u hu⟩
    exact .inr hxo
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp hi.2 _ _
    i.isClosedMap.isClosed_range (a.f ⁻¹ᵁ O).isOpen.isClosed_compl hsub).resolve_right
      (fun H => H (show w ∈ f ⁻¹' {z} from hw) ho)

end BCHM.NR
end
