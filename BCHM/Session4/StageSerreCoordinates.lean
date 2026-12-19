module

public import BCHM.Session4.StageSerreUnit
public import BCHM.Session4.PowerGlue
public import BCHM.Session4.PullLine

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction Stacks.Ample Stacks.SheafOfModules
open scoped Classical
universe u
namespace BCHM.BPF
namespace Serre
attribute [local instance] Stacks.SheafOfModules.UnitTransitionCocycle.sectionsProductModule
variable {S T : Scheme.{u}} (i : T ⟶ S) (P : Line S) (n : ℕ)

abbrev pulledModule : T.Modules :=
  (modulePullback i.toLRSHom.toShHom).obj (P.tensorModule n)

abbrev pulledFrame (j : P.I) :
    GeneratorSections T.toRingedSpace (pulledModule i P n) (i ⁻¹ᵁ P.V j) :=
  pullbackGenerator i _ (P.tensorModuleInvertible n) (P.V j) (Jets.frame P n j)

set_option backward.isDefEq.respectTransparency false in
private theorem pullTransition (j k : P.I) (V : S.Opens) (hj : V ≤ P.V j) (hk : V ≤ P.V k) :
    (generatorCocycle (pulledModule i P n) (pulledFrame i P n)).transition j k
      (i ⁻¹ᵁ V) (i.preimage_mono hj) (i.preimage_mono hk) =
      Units.map (i.app V).hom.toMonoidHom (P.powerTransition n j k V hj hk) := by
  refine (congrArg₂ (generatorRatioUnit _ (i ⁻¹ᵁ V))
    (pullbackGenerator_restrict i _ (P.tensorModuleInvertible n) hk (Jets.frame P n k))
    (pullbackGenerator_restrict i _ (P.tensorModuleInvertible n) hj (Jets.frame P n j))).trans ?_
  refine (generatorRatioUnit_pullbackGenerator i _ (P.tensorModuleInvertible n) V _ _).trans ?_
  exact congrArg (Units.map (i.app V).hom.toMonoidHom)
    ((P.moduleCocycle n).generatorRatioUnit_chartGenerator P.cover.symm.le j k hj hk)

set_option backward.isDefEq.respectTransparency false in
private theorem coordsSection {t : ∀ j, Γ(T,P.window i j)} (ht : P.Matches i n t) :
    ∃ x : Γ(pulledModule i P n,⊤), ∀ j,
      chartCoords (pulledModule i P n) (pulledFrame i P n) ⊤ x j = t j := by
  let D := generatorCocycle (pulledModule i P n) (pulledFrame i P n)
  have hmem : t ∈ D.sectionsSubmodule ⊤ := by
    intro j k
    let W (j : P.I) := (⊤ : S.Opens) ⊓ P.V j
    let V := W j ⊓ W k
    have hj : V ≤ P.V j := inf_le_left.trans inf_le_right
    have hk : V ≤ P.V k := inf_le_right.trans inf_le_right
    have h₁ : i ⁻¹ᵁ V ≤ P.window i j := fun _ h => h.1
    have h₂ : i ⁻¹ᵁ V ≤ P.window i k := fun _ h => h.2
    change (D.transition j k (i ⁻¹ᵁ V) (i.preimage_mono hj) (i.preimage_mono hk)).val *
        T.presheaf.map (homOfLE h₁).op (t j) = T.presheaf.map (homOfLE h₂).op (t k)
    unfold D
    rw [pullTransition]
    change i.app V (P.powerTransition n j k V hj hk).val * _ = _
    apply TopCat.Presheaf.section_ext T.sheaf
    intro y hy
    have he := ht k j y hy.2.2 hy.1.2
    have hp : (P.powerTransition n j k V hj hk).val =
        S.presheaf.map (homOfLE (le_inf hk hj)).op ((P.u k j).val^n) := rfl
    erw [hp,map_mul,← Scheme.Hom.germ_stalkMap_apply,TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,map_pow,map_pow]
    exact he.symm
  obtain ⟨x,hx⟩ := reconstructionApp_surjective (pulledModule i P n) (pulledFrame i P n)
    (P.pull i).cover.symm.le ⊤ ⟨t,hmem⟩
  exact ⟨x,fun j => congrFun (congrArg Subtype.val hx) j⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem coordPullback (s : Γ(P.tensorModule n,⊤)) (j : P.I) :
    chartCoords (pulledModule i P n) (pulledFrame i P n) ⊤
      (Stacks.RingedSpace.pullbackUnit i.toLRSHom.toShHom (P.tensorModule n) (op ⊤) s) j =
      i.app _ (chartCoords (P.tensorModule n) (Jets.frame P n) ⊤ s j) := by
  let W := (⊤ : S.Opens) ⊓ P.V j
  let M := P.tensorModule n
  let g := generatorRestrict M (inf_le_right : W ≤ P.V j) (Jets.frame P n j)
  let a : Γ(S,W) := Jets.coord s g
  let h := P.tensorModuleInvertible n
  have he : generatorRestrict (pulledModule i P n) (inf_le_right : P.window i j ≤ i ⁻¹ᵁ P.V j)
      (pulledFrame i P n j) = pullbackGenerator i M h W g :=
    pullbackGenerator_restrict i M h (inf_le_right : W ≤ P.V j) (Jets.frame P n j)
  unfold chartCoords
  apply generatorCoord_unique
  rw [he]
  change i.app W a • Stacks.RingedSpace.pullbackUnit i.toLRSHom.toShHom M (op W) g.val = _
  refine (Stacks.RingedSpace.pullbackUnit_smul i.toLRSHom.toShHom M (op W) a g.val).symm.trans ?_
  rw [show a • g.val = M.presheaf.map (homOfLE le_top).op s from Jets.coord_eq s g]
  exact (Stacks.RingedSpace.pullbackUnit_restrict i.toLRSHom.toShHom M
    (homOfLE (le_top : W ≤ ⊤)).op s).symm

set_option backward.isDefEq.respectTransparency false in
private theorem matchingLift (s : Γ(P.tensorModule n,⊤)) :
    P.Matches (𝟙 S) n (chartCoords (P.tensorModule n) (Jets.frame P n) ⊤ s) := by
  have hh := chartCoords_mem (P.tensorModule n) (Jets.frame P n) ⊤ s
  have hmem : chartCoords (P.tensorModule n) (Jets.frame P n) ⊤ s ∈
      (P.moduleCocycle n).sectionsSubmodule ⊤ := by
    intro j k
    have h := hh j k
    change ((generatorCocycle _ (Jets.frame P n)).transition j k _ _ _).val * _ = _ at h
    erw [generatorCocycle_transition,
      (P.moduleCocycle n).generatorRatioUnit_chartGenerator P.cover.symm.le] at h
    exact h
  intro j k y hj hk
  rw [Scheme.Hom.stalkMap_id]
  exact (P.memTensorSections n ⊤ _).mp hmem j k y trivial hj hk

end Serre

/-- On a closed subscheme, any section in a positive degree lifts after
taking a further power. This version keeps the coefficients in the
original trivializations for use in closed-union gluing. -/
theorem serreExtendPower {S T B : Scheme.{u}} (q : S ⟶ B) [IsProper q]
    [IsAffine B] [IsLocallyNoetherian B] (i : T ⟶ S) [IsClosedImmersion i]
    (P : Line S) (ha : letI := Jets.invModule P 1; IsAmple S (P.tensorModule 1))
    {n : ℕ} (hn : 0 < n) {t : ∀ j, Γ(T,P.window i j)} (ht : P.Matches i n t) :
    ∃ (r : ℕ) (s : ∀ j, Γ(S,P.window (𝟙 S) j)), 0 < r ∧ P.Matches (𝟙 S) (n*r) s ∧
      ∀ j, i.app _ (s j) = (t j)^r := by
  obtain ⟨n₀,hn₀⟩ := serreUnit i q P ha
  let r := n₀+1
  have hpow : P.Matches i (n*r) (fun j => (t j)^r) := by
    intro j k y hj hk
    rw [map_pow,ht j k y hj hk,mul_pow,pow_mul,map_pow]
  obtain ⟨x,hx⟩ := Serre.coordsSection i P _ hpow
  obtain ⟨s,hs⟩ := hn₀ (n*r) ((Nat.le_succ n₀).trans (Nat.le_mul_of_pos_left r hn)) x
  refine ⟨r,_,Nat.succ_pos _,Serre.matchingLift P _ s,fun j => ?_⟩
  erw [← Serre.coordPullback i P (n*r) s j,hs,hx]

end BCHM.BPF
end
