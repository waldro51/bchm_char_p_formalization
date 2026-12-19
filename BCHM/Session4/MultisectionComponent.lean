module

public import BCHM.Session4.MultisectionChoice
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! The dominant component through the diagonal, and the persistence
of the diagonal through subsequent proper covers of that component. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective Order
open scoped Classical
universe u
namespace BCHM.BPF
variable {C Z M U B D T : Scheme.{u}}

/-- Select a component of the pullback through the diagonal. Neither
the pullback nor its generic fibre needs to be irreducible. -/
theorem multisectionComponent [IsIntegral C] [IsIntegral Z] [IsIntegral M]
    (f : C ⟶ Z) (hf : IsHProjective f) (i : M ⟶ C) (hi : IsHProjective i)
    (hs : Function.Surjective (i ≫ f)) :
    ∃ (D : Scheme.{u}) (_ : IsIntegral D) (j : D ⟶ C) (m : D ⟶ M)
      (he : j ≫ f = m ≫ i ≫ f),
      IsHProjective j ∧ Function.Surjective j ∧ IsHProjective m ∧ Function.Surjective m ∧
      multisectionDiagonal f i (genericPoint M) ∈ Set.range (pullback.lift j m he) := by
  obtain ⟨x,hx,hδ⟩ := diagonalComponent f i hs
  obtain ⟨D,hD,k,hk,e⟩ := closureScheme x
  let j := k ≫ pullback.fst f (i ≫ f)
  let m := k ≫ pullback.snd f (i ≫ f)
  have he : j ≫ f = m ≫ i ≫ f := by
    unfold j m
    rw [Category.assoc,Category.assoc,pullback.condition]
  have hm : IsHProjective m := by
    obtain ⟨n,l,hl,hel⟩ := IsProjectiveMorphism.baseChange hf (i ≫ f)
    exact ⟨n,k ≫ l,inferInstance,by rw [Category.assoc,hel]⟩
  have := isProper_of_isProjectiveMorphism _ hf
  have hj : IsHProjective j := IsProjectiveMorphism.of_comp j f
    (by rw [he]; exact IsProjectiveMorphism.comp hm (IsProjectiveMorphism.comp hi hf))
  have := isProper_of_isProjectiveMorphism _ hj
  have := isProper_of_isProjectiveMorphism _ hm
  obtain ⟨y,hy⟩ : x ∈ Set.range k := by rw [e]; exact subset_closure rfl
  obtain ⟨z,hz⟩ : multisectionDiagonal f i (genericPoint M) ∈ Set.range k := by
    rw [e]
    exact specializes_iff_mem_closure.mp hδ
  have hk' : pullback.lift j m he = k := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  refine ⟨D,hD,j,m,he,hj,properOntoOfGeneric j ⟨y,?_⟩,hm,properOntoOfGeneric m ⟨z,?_⟩,?_⟩
  · unfold j
    rw [Scheme.Hom.comp_apply,hy,hx]
  · unfold m
    rw [Scheme.Hom.comp_apply,hz,← Scheme.Hom.comp_apply]
    simp [multisectionDiagonal]
  · exact ⟨z,by rw [hk',hz]⟩

private theorem finiteSpecialization (ρ : T ⟶ B) [IsFinite ρ] {x y : T}
    (h : x ⤳ y) (he : ρ x = ρ y) : x = y := by
  obtain ⟨w,hw⟩ : y ∈ Set.range (ρ.fiberι (ρ x)) := by rw [ρ.range_fiberι]; exact he.symm
  have h' : ρ.asFiber x ⤳ w := by
    rw [← (ρ.fiberι (ρ x)).isEmbedding.isInducing.specializes_iff,ρ.fiberι_asFiber,hw]
    exact h
  have hh : w = ρ.asFiber x := h'.mem_closed (isClosed_discrete {ρ.asFiber x}) rfl
  rw [hh,ρ.fiberι_asFiber] at hw
  exact hw

theorem primeOfFinite [IrreducibleSpace T] [IrreducibleSpace B]
    (ρ : T ⟶ B) [IsFinite ρ] (x : T) (hx : coheight (ρ x) ≤ 1) :
    x = genericPoint T ∨ coheight x = 1 := by
  have hv : coheight x ≤ 1 := by
    by_contra! hh
    have h : ¬ coheight x ≤ (1 : ℕ) := by simpa using not_le.mpr hh
    rw [coheight_le_coe_iff] at h
    push Not at h
    obtain ⟨y,hy,hy'⟩ := h
    have hlt : ∀ x y : T, x < y → ρ x < ρ y := by
      intro a b hab
      have hsp : b ⤳ a := Scheme.le_iff_specializes.mp hab.le
      refine lt_iff_le_not_ge.mpr ⟨hsp.map ρ.continuous,fun h' => ?_⟩
      exact hab.ne (finiteSpecialization ρ hsp
        ((hsp.map ρ.continuous).antisymm h').eq).symm
    have hn : y ≠ genericPoint T := by
      intro he
      rw [he,show coheight (genericPoint T) = 0 from coheight_eq_zero.mpr (fun _ _ => genericPoint_specializes _)] at hy'
      simp at hy'
    have hg : y < genericPoint T := lt_iff_le_not_ge.mpr ⟨genericPoint_specializes y,
      fun h' => hn (((genericPoint_specializes y).antisymm h').eq.symm)⟩
    have h₁ := coheight_add_one_le (hlt x y hy)
    have h₂ := coheight_add_one_le (hlt _ _ hg)
    have he : (1 : ℕ∞) + 1 ≤ 1 :=
      (add_le_add (le_trans le_add_self h₂) le_rfl).trans (h₁.trans hx)
    exact absurd he (by decide)
  by_cases h : coheight x = 0
  · exact .inl (((Scheme.le_iff_specializes.mp ((coheight_eq_zero.mp h)
      (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)))).antisymm
      (genericPoint_specializes x)).eq)
  · exact .inr (le_antisymm hv (Order.one_le_iff_pos.mpr (pos_of_ne_zero h)))

theorem uniqueAboveGeneric [IrreducibleSpace T] [IrreducibleSpace B] [IrreducibleSpace M]
    (ρ : T ⟶ B) [IsFinite ρ] (hρ : Function.Surjective ρ)
    (β : B ⟶ M) (hβ : Function.Surjective β) (V : M.Opens) (hv : genericPoint M ∈ V)
    (hiso : IsIso (β ∣_ V)) (t : T) (ht : (ρ ≫ β) t = genericPoint M) :
    t = genericPoint T := by
  have he : β (ρ (genericPoint T)) = genericPoint M := genericImage (ρ ≫ β) (hβ.comp hρ)
  let x : β ⁻¹ᵁ V := ⟨ρ t,show (ρ ≫ β) t ∈ V from ht.symm ▸ hv⟩
  let y : β ⁻¹ᵁ V := ⟨ρ (genericPoint T),show β _ ∈ V from he.symm ▸ hv⟩
  have hEq : (β ∣_ V) x = (β ∣_ V) y := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe β V x).trans
      ((ht.trans he.symm).trans (morphismRestrict_base_coe β V y).symm)
  have heq : ρ t = ρ (genericPoint T) :=
    congrArg Subtype.val ((β ∣_ V).homeomorph.injective hEq)
  exact (finiteSpecialization ρ (genericPoint_specializes t) heq.symm).symm

theorem liftMultisection [IsIntegral M] [IsIntegral T] (f : C ⟶ Z) [IsSeparated f]
    (i : M ⟶ C) (j : D ⟶ C) (m : D ⟶ M) (he : j ≫ f = m ≫ i ≫ f)
    (hδ : multisectionDiagonal f i (genericPoint M) ∈ Set.range (pullback.lift j m he))
    (e : U ⟶ D) (he' : Function.Surjective e) (q : U ⟶ T) [IsProper q]
    (β : T ⟶ M) (h : q ≫ β = e ≫ m)
    (hη : ∀ t : T, β t = genericPoint M → t = genericPoint T) :
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (v : W ⟶ U),
      Function.Surjective (v ≫ q) ∧ v ≫ e ≫ j = v ≫ q ≫ β ≫ i := by
  let a := e ≫ pullback.lift j m he
  let b := multisectionDiagonal f i
  have hb : IsProper b := by
    have : IsProper (b ≫ pullback.snd f (i ≫ f)) := by
      have h' : b ≫ pullback.snd f (i ≫ f) = 𝟙 M := pullback.lift_snd _ _ _
      rw [h']
      infer_instance
    exact IsProper.of_comp b (pullback.snd f (i ≫ f))
  obtain ⟨x,hx⟩ := hδ
  obtain ⟨y,rfl⟩ := he' x
  have hy : a y = b (genericPoint M) := hx
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback y (genericPoint M) hy
  obtain ⟨W,hW,k,hk,hr⟩ := closureScheme z
  let v := k ≫ pullback.fst a b
  have hm : pullback.fst a b ≫ e ≫ m = pullback.snd a b := by
    have h' := congrArg (fun u => u ≫ pullback.snd f (i ≫ f)) (pullback.condition (f := a) (g := b))
    simpa [a,b,multisectionDiagonal] using h'
  have hj : pullback.fst a b ≫ e ≫ j = pullback.snd a b ≫ i := by
    have h' := congrArg (fun u => u ≫ pullback.fst f (i ≫ f)) (pullback.condition (f := a) (g := b))
    simpa [a,b,multisectionDiagonal] using h'
  obtain ⟨u,hu⟩ : z ∈ Set.range k := by rw [hr]; exact subset_closure rfl
  refine ⟨W,hW,v,properOntoOfGeneric _ ⟨u,hη _ ?_⟩,?_⟩
  · rw [← Scheme.Hom.comp_apply,Category.assoc,h]
    unfold v
    rw [Category.assoc,hm,Scheme.Hom.comp_apply,hu]
    exact hz
  · rw [← Category.assoc q β,h,Category.assoc e]
    unfold v
    rw [Category.assoc,Category.assoc,hj,← Category.assoc e,← Category.assoc (pullback.fst a b) (e ≫ m),hm]

end BCHM.BPF
end
