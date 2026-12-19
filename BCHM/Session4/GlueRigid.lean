module
public import BCHM.Session4.GlueFixed
public import BCHM.Session4.FibreDimensions

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k K : Type u} [Field k] [Field K] {X Y : Variety k}

/-- Multiply by a nonzero section vanishing at the chosen point to remove
the vanishing condition from the fixed-function calculation. -/
theorem fixedAffine (q : X.S ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hx : IsNormal X.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsAffine Y.S]
    (e : Y.S ⟶ Y.S) [IsIso e] (he : ∀ y, e y = y)
    (z w : Y.S) (hz : IsClosed ({z} : Set Y.S)) (hw : w ≠ z) : e = 𝟙 _ := by
  let V : Y.S.Opens := ⟨{z}ᶜ,hz.isOpen_compl⟩
  obtain ⟨s,hs,hw'⟩ := (isAffineOpen_top Y.S).exists_basicOpen_le (V := V) ⟨w,hw⟩ trivial
  have hzero : Y.S.Γevaluation z s = 0 :=
    (Y.S.evaluation_eq_zero_iff_notMem_basicOpen z trivial s).mpr fun hz' => hs hz' rfl
  have hne : s ≠ 0 := fun h =>
    (Y.S.evaluation_ne_zero_iff_mem_basicOpen w trivial s).mpr hw' (by rw [h,map_zero])
  have hident : e.appTop = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change e.appTop t = t
    apply mul_left_cancel₀ hne
    have ht := fixedVanishing q hx i e he z (s*t) (by rw [map_mul,hzero,zero_mul])
    rwa [map_mul,fixedVanishing q hx i e he z s hzero] at ht
  rw [← cancel_mono Y.S.toSpecΓ,Scheme.toSpecΓ_naturality,hident,Spec.map_id,
    Category.comp_id,Category.id_comp]

theorem affineMaps (q : X.S ⟶ Spec (CommRingCat.of K)) (hq : IsProper q)
    (hx : IsNormal X.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsAffine Y.S]
    (z w : Y.S) (hz : IsClosed ({z} : Set Y.S)) (hw : w ≠ z)
    {S : Scheme.{u}} (a b : S ⟶ Y.S) [IsIso a.appTop] [IsIso b.appTop]
    (ha : Function.Surjective a) (he : ∀ x : S, a x = b x) : a = b := by
  let e := Y.S.toSpecΓ ≫ Spec.map (b.appTop ≫ inv a.appTop) ≫ inv Y.S.toSpecΓ
  have : IsIso e := by unfold e; infer_instance
  have hcomp : a ≫ e = b := by
    unfold e
    rw [← cancel_mono Y.S.toSpecΓ]
    simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    rw [← Category.assoc,Scheme.toSpecΓ_naturality,Category.assoc,← Spec.map_comp,
      Category.assoc,IsIso.inv_hom_id,Category.comp_id,Scheme.toSpecΓ_naturality]
  have he' : ∀ y, e y = y := by
    intro y
    obtain ⟨x,rfl⟩ := ha y
    rw [← Scheme.Hom.comp_apply,hcomp,he]
  rwa [fixedAffine q hx i e he' z w hz hw,Category.comp_id] at hcomp

end BCHM.BPF.Patch
end
