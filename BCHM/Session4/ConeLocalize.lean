module

public import BCHM.Session4.ConeCoord
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line.Cone
variable {X Y Z : Scheme.{u}} {U V : X.Opens}

theorem evalOn_congr {f g : Y ⟶ X} (e : f = g) (s : Γ(X,U))
    {hf : ∀ y, f y ∈ U} {hg : ∀ y, g y ∈ U} :
    evalOn f s hf = evalOn g s hg := by subst g; rfl

theorem evalOn_res (s : Γ(X,U)) (h : V ≤ U) (f : Y ⟶ X) (hf : ∀ y, f y ∈ V) :
    evalOn f (X.presheaf.map (homOfLE h).op s) hf = evalOn f s (fun y => h (hf y)) :=
  congrArg (fun φ : Γ(X,U) ⟶ Γ(Y,⊤) => φ s)
    (f.map_appLE (V:=⊤) (fun y _ => hf y) (homOfLE h).op)

theorem eq_of_affine_tests {s t : Γ(X,U)}
    (h : ∀ (W : X.Opens), IsAffineOpen W → ∀ hw : W ≤ U,
      evalOn W.ι s (fun z => hw z.property) = evalOn W.ι t (fun z => hw z.property)) :
    s = t := by
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  obtain ⟨_,⟨W₀,hw,rfl⟩,hxW,hU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  let W : X.Opens := W₀
  let z : W.toScheme := ⟨x,hxW⟩
  have he := congrArg (W.toScheme.presheaf.germ ⊤ z trivial) (h W hw hU)
  erw [germ_evalOn,germ_evalOn] at he
  exact (ConcreteCategory.bijective_of_isIso (W.ι.stalkMap z)).1 he

/-- Compatible affine tests determine a section on a possibly nonaffine open. -/
theorem of_affine_tests
    (c : ∀ {Y : Scheme.{u}} [IsAffine Y], (f : Y ⟶ X) → (∀ y, f y ∈ U) → Γ(Y,⊤))
    (hc : ∀ {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z] (a : Z ⟶ Y)
      (f : Y ⟶ X) (h : ∀ y, f y ∈ U), a.appTop (c f h) = c (a ≫ f) (fun z => h (a z))) :
    ∃ s : Γ(X,U), ∀ {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ X)
      (h : ∀ y, f y ∈ U), evalOn f s h = c f h := by
  let I := {W : X.Opens // IsAffineOpen W ∧ W ≤ U}
  let W (i : I) := i.val
  have hw (i : I) : W i ≤ U := i.property.2
  have hcov : U ≤ ⨆ i, W i := by
    intro x hx
    obtain ⟨_,⟨V,hv,rfl⟩,hV,hU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨V,hv,hU⟩,hV⟩
  let (i : I) : IsAffine (W i).toScheme := i.property.1
  have hc' {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z] (a : Z ⟶ Y)
      {f : Y ⟶ X} {g : Z ⟶ X} (he : a ≫ f = g)
      (h : ∀ y, f y ∈ U) (hg : ∀ z, g z ∈ U) : a.appTop (c f h) = c g hg := by
    subst g
    exact hc a f h
  have ex (i : I) : ∃ s : Γ(X,W i),
      evalOn (W i).ι s (fun y => y.property) =
      c (W i).ι (fun y => hw i y.property) :=
    (ConcreteCategory.bijective_of_isIso ((W i).ι.appLE (W i) ⊤ (W i).ι_preimage_self.ge)).2 _
  choose q hq using ex
  have he (i : I) {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ X) (h : ∀ y, f y ∈ W i) :
      evalOn f (q i) h = c f (fun y => hw i (h y)) := by
    have hr : Set.range f ⊆ Set.range (W i).ι := by
      rw [(W i).range_ι]
      rintro _ ⟨y,rfl⟩
      exact h y
    let a := IsOpenImmersion.lift (W i).ι f hr
    have ha : a ≫ (W i).ι = f := IsOpenImmersion.lift_fac _ _ _
    have hh := congrArg a.appTop (hq i)
    erw [evalOn_comp] at hh
    exact (evalOn_congr ha.symm _).trans (hh.trans (hc' a ha _ _))
  have hq' : TopCat.Presheaf.IsCompatible X.presheaf W q := by
    intro i j
    apply eq_of_affine_tests
    intro V hv h
    have : IsAffine V.toScheme := hv
    erw [evalOn_res,evalOn_res,he,he]
  obtain ⟨s,hs,_⟩ := X.sheaf.existsUnique_gluing' W U (fun i => homOfLE (hw i)) hcov q hq'
  refine ⟨s,?_⟩
  intro Y _ f h
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcov (h y))
  obtain ⟨_,⟨V₀,hv,rfl⟩,hV,hU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ f ⁻¹ᵁ W i from hi) (f ⁻¹ᵁ W i).isOpen
  let V : Y.Opens := V₀
  have : IsAffine V.toScheme := hv
  let z : V.toScheme := ⟨y,hV⟩
  have hg : ∀ z, (V.ι ≫ f) z ∈ W i := fun z => hU z.property
  have ht : V.ι.appTop (evalOn f s h) = V.ι.appTop (c f h) := by
    rw [evalOn_comp,hc]
    have hi' : X.presheaf.map (homOfLE (hw i)).op s = q i := hs i
    exact (evalOn_res s (hw i) _ hg).symm.trans (hi'.symm ▸ he i _ hg)
  apply (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap z)).1
  erw [Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply]
  exact congrArg (V.toScheme.presheaf.germ ⊤ z trivial) ht

end BCHM.BPF.Line.Cone
end
