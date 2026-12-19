module

public import BCHM.Session4.PatchPieces
public import BCHM.Session4.GlueLift

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
  {R : Quotient π L} {A : LocalStart R} {T : LocalReplacement A} (G : Gluing T)

theorem gluedIntegral (hn : IsNormal G.Y) : IsIntegral G.Y := by
  have : AlgebraicGeometry.IsReduced G.Y := by
    have : ∀ y : G.Y, _root_.IsReduced (G.Y.presheaf.stalk y) := fun y => by
      obtain ⟨hd,_⟩ := (isNormal_iff_stalk_normal G.Y).mp hn y
      infer_instance
    exact isReduced_of_isReduced_stalk _
  obtain ⟨u,hu,h⟩ := G.overlap
  have := G.openMaps.1
  have := T.puncture.1
  have := T.puncture.2.1
  have := A.openSource.1
  have : IsOpenImmersion (u ≫ G.i) := by rw [hu]; infer_instance
  have : IsOpenImmersion u := IsOpenImmersion.of_comp u G.i
  let η := (u ≫ G.j) (genericPoint T.O.S)
  have he : IsGenericPoint η Set.univ := by
    refine isGenericPoint_iff_specializes.mpr fun y => iff_of_true ?_ (Set.mem_univ y)
    have hy : y ∈ Set.range G.j ∪ Set.range G.t := G.cover.symm ▸ Set.mem_univ y
    rcases hy with ⟨x,rfl⟩|⟨x,rfl⟩
    · unfold η
      rw [Scheme.Hom.comp_apply,genericPoint_eq_of_isOpenImmersion u]
      exact (genericPoint_specializes x).map G.j.continuous
    · unfold η
      rw [h.w,Scheme.Hom.comp_apply,genericPoint_eq_of_isOpenImmersion T.j]
      exact (genericPoint_specializes x).map G.t.continuous
  have : IrreducibleSpace G.Y := (irreducibleSpace_def _).mpr
    (show IsIrreducible (Set.univ : Set G.Y) from he.def ▸ isIrreducible_singleton.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem outsideIff (y : T.T.S) : G.t y ∉ Set.range G.j ↔ y ∈ support T.S := by
  obtain ⟨u,_,h⟩ := G.overlap
  have he : G.t y ∈ Set.range G.j ↔ y ∈ Set.range T.j := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback h x y hx
      exact ⟨w,hw⟩
    · rintro ⟨w,rfl⟩
      exact ⟨u w,congrArg (fun a : T.O.S ⟶ G.Y => a w) h.w⟩
  rw [he,T.puncture.2.2.2.2,Set.notMem_compl_iff]

def identify (T : LocalReplacement A) : X.F ≃+* T.T.F := by
  have := T.puncture.1
  have := T.puncture.2.1
  have := A.openSource.1
  exact (fieldPull (T.i ≫ A.i)).trans (fieldPull T.j).symm

theorem transport [IsIntegral G.Y] [IsOpenImmersion G.i] [IsOpenImmersion G.j]
    [IsOpenImmersion G.t] (s : X.F) :
    fieldPull G.t ((fieldPull G.j).symm (fieldPull G.i s)) = identify T s := by
  obtain ⟨u,hu,h⟩ := G.overlap
  have := T.puncture.1
  have := T.puncture.2.1
  have := A.openSource.1
  have : IsOpenImmersion (u ≫ G.i) := by rw [hu]; infer_instance
  have : IsOpenImmersion u := IsOpenImmersion.of_comp u G.i
  apply (fieldPull T.j).injective
  change _ = fieldPull T.j ((fieldPull T.j).symm (fieldPull (T.i ≫ A.i) s))
  rw [RingEquiv.apply_symm_apply,← fieldPull_comp,fieldPull_congr h.w.symm,fieldPull_comp,
    RingEquiv.apply_symm_apply,← fieldPull_comp,fieldPull_congr hu]

/-- Express the tests entirely on the two original varieties. The new
model need only see regularity and vanishing at points on its special
fibre. No divisor on the glued scheme is required as input. -/
theorem projectiveFromOld [IsAffine U.S] (hn : IsNormal G.Y) (hp : IsProper G.v)
    (u : X.S → X.F) (v : T.T.S → T.T.F)
    (ho : ∀ x : X.S, x ∉ R.I.support → ∃ (V : X.S.Opens) (d : ℕ) (s : X.F),
      x ∈ V ∧ IsAffineOpen V ∧ (∀ z ∈ V, z ∉ R.I.support) ∧ 0 < d ∧ s ≠ 0 ∧
      (∀ t : X.S, t ∉ R.I.support → Value t (s * (u t)^d) (t ∈ V)) ∧
      ∀ y ∈ support T.S, Value y (identify T s * (v y)^d) False)
    (hi : ∀ y ∈ support T.S, ∃ (W : T.T.S.Opens) (d : ℕ) (s : X.F),
      y ∈ W ∧ IsAffineOpen W ∧ 0 < d ∧ s ≠ 0 ∧
      (∀ t : X.S, t ∉ R.I.support → ∃ b : X.S.presheaf.stalk t, algebraMap _ X.F b = s * (u t)^d) ∧
      ∀ z ∈ support T.S, Value z (identify T s * (v z)^d) (z ∈ W)) :
    IsHProjective G.v := by
  have := gluedIntegral G hn
  have := G.openMaps.1
  have := G.openMaps.2.1
  have := G.openMaps.2.2
  have : IsLocallyNoetherian G.Y := LocallyOfFiniteType.isLocallyNoetherian G.v
  have := U.compact
  have : CompactSpace G.Y := QuasiCompact.compactSpace_of_compactSpace G.v
  have : AlgebraicGeometry.IsNoetherian G.Y := {}
  have hx (x : G.O.S) : G.i x ∉ R.I.support :=
    (show G.i x ∈ (R.I.support : Set X.S)ᶜ by rw [← G.original]; exact Set.mem_range_self _)
  let e := (fieldPull G.i).trans (fieldPull G.j).symm
  have he (s : X.F) : fieldPull G.j (e s) = fieldPull G.i s :=
    RingEquiv.apply_symm_apply _ _
  have ht (s : X.F) : fieldPull G.t (e s) = identify T s := transport G s
  refine projectiveOnPieces G.j G.t G.v G.cover (fun x => fieldPull G.i (u (G.i x))) v ?_ ?_
  · intro x
    obtain ⟨V,d,s,hx',ha,hdis,hd,hs,h₁,h₂⟩ := ho (G.i x) (hx x)
    refine ⟨G.i ⁻¹ᵁ V,d,e s,hx',?_,hd,(map_ne_zero _).mpr hs,fun t => ?_,fun y hy => ?_⟩
    · apply G.i.isAffineOpen_iff_of_isOpenImmersion.mp
      rw [G.i.image_preimage_eq_opensRange_inf,inf_eq_right.mpr]
      · exact ha
      change (V : Set X.S) ⊆ Set.range G.i
      rw [G.original]
      exact hdis
    · rw [he,← map_pow,← map_mul]
      exact (value_open G.i t _ _).mp (h₁ _ (hx t))
    · rw [ht]
      exact h₂ _ ((outsideIff G y).mp hy)
  intro y hy
  obtain ⟨W,d,s,hy',ha,hd,hs,h₁,h₂⟩ := hi y ((outsideIff G y).mp hy)
  refine ⟨W,d,e s,hy',ha,hd,(map_ne_zero _).mpr hs,fun t => ?_,fun z hz => ?_⟩
  · obtain ⟨b,hb⟩ := h₁ (G.i t) (hx t)
    exact ⟨G.i.stalkMap t b,by rw [fieldPull_stalk,hb,map_mul,map_pow,he]⟩
  · rw [ht]
    exact h₂ _ ((outsideIff G z).mp hz)

end BCHM.BPF.Patch
end
