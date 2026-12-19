module

public import BCHM.Session4.ConnectedPower
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.NoetherianSpace

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y : Scheme.{u}} {p : ℕ} {f : X ⟶ Y}

set_option backward.isDefEq.respectTransparency false in
theorem ConnectedOver.powerAffine (hp : p.Prime)
    (hchar : (p : Γ(Y,⊤)) = 0) [IsProper f] (hs : Function.Surjective f)
    (hc : ConnectedOver f Set.univ) (V : Y.Opens) (hv : IsAffineOpen V)
    (s : Γ(X,f ⁻¹ᵁ V)) : ∃ e : ℕ, ∃ t : Γ(Y,V), f.app V t = s^(p^e) := by
  have : Surjective f := ⟨hs⟩
  have : IsAffine V.toScheme := hv
  have hc' : ConnectedOver (f ∣_ V) Set.univ :=
    hc.baseChange (isPullback_morphismRestrict f V).flip
  have hchar' : (p : Γ(V,⊤)) = 0 := by
    simpa using congrArg V.ι.appTop hchar
  have hs' : Function.Surjective (f ∣_ V) := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨⟨x,hy⟩,Subtype.ext (morphismRestrict_base_coe f V _)⟩
  obtain ⟨e,t,ht⟩ := hc'.sectionPower hp hchar' _ hs'
    ((f ⁻¹ᵁ V).topIso.inv s)
  refine ⟨e,V.topIso.hom t,?_⟩
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top,Scheme.Hom.appLE_eq_app,
    ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,← map_pow] at ht
  exact (ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ V).topIso.inv).1 ht

theorem appPowerLarger {V : Y.Opens} {s : Γ(X,f ⁻¹ᵁ V)}
    {e d : ℕ} (h : ∃ t : Γ(Y,V), f.app V t = s^(p^e)) (hle : e ≤ d) :
    ∃ t : Γ(Y,V), f.app V t = s^(p^d) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨t^(p^n),by rw [map_pow,ht,pow_add,pow_mul]⟩

private theorem restrictApp {V W : Y.Opens} (f : X ⟶ Y) (h : W ≤ V)
    (s : Γ(Y,V)) :
    f.app W (Y.presheaf.map (homOfLE h).op s) =
      X.presheaf.map (homOfLE (show f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V from fun _ hx => h hx)).op
        (f.app V s) := by
  rw [← ConcreteCategory.comp_apply,f.naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Descent along a schematically dominant morphism is local on the
target, including for sections on a nonaffine open. -/
theorem liftOfCover [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    {ι : Type u} (V : Y.Opens) (W : ι → Y.Opens) (hw : ∀ i, W i ≤ V)
    (hcov : V ≤ iSup W) (s : Γ(X,f ⁻¹ᵁ V)) (t : ∀ i, Γ(Y,W i))
    (ht : ∀ i, f.app (W i) (t i) =
      X.presheaf.map (homOfLE (show f ⁻¹ᵁ W i ≤ f ⁻¹ᵁ V from fun _ hx => hw i hx)).op s) :
    ∃ r : Γ(Y,V), f.app V r = s := by
  have hc : TopCat.Presheaf.IsCompatible Y.presheaf W t := by
    intro i j
    apply f.app_injective (W i ⊓ W j)
    change f.app _ (Y.presheaf.map (homOfLE inf_le_left).op (t i)) =
      f.app _ (Y.presheaf.map (homOfLE inf_le_right).op (t j))
    rw [restrictApp,restrictApp,ht,ht,← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp]
    rfl
  obtain ⟨r,hr,_⟩ := Y.sheaf.existsUnique_gluing' W V (fun i => homOfLE (hw i)) hcov t hc
  refine ⟨r,?_⟩
  have hc' : f ⁻¹ᵁ V ≤ ⨆ i, f ⁻¹ᵁ W i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcov hx)
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  refine X.sheaf.eq_of_locally_eq' _ _ (fun i => homOfLE (show f ⁻¹ᵁ W i ≤ f ⁻¹ᵁ V from
    fun _ hx => hw i hx)) hc' _ _ (fun i => ?_)
  exact (restrictApp f (hw i) r).symm.trans ((congrArg (f.app _) (hr i)).trans (ht i))

private theorem finiteAffineFamily [NoetherianSpace Y] (V : Y.Opens) :
    ∃ (ι : Type u) (_ : Fintype ι) (W : ι → Y.Opens),
      (∀ i, IsAffineOpen (W i) ∧ W i ≤ V) ∧ V ≤ iSup W := by
  have h (x : V) : ∃ W : Y.Opens, IsAffineOpen W ∧ W ≤ V ∧ x.val ∈ W := by
    obtain ⟨_,⟨W,hW,rfl⟩,hx,hV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      x.property V.isOpen
    exact ⟨W,hW,hV,hx⟩
  choose W hw hw' hx using h
  obtain ⟨I,hI⟩ := (NoetherianSpace.isCompact (V : Set Y)).elim_finite_subcover
    (fun x => (W x : Set Y)) (fun x => (W x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
  refine ⟨I,inferInstance,fun i => W i.val,fun i => ⟨hw _,hw' _⟩,?_⟩
  intro y hy
  obtain ⟨i,hi,hy'⟩ := Set.mem_iUnion₂.mp (hI hy)
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hy'⟩

theorem ConnectedOver.powerOpen (hp : p.Prime)
    (hchar : (p : Γ(Y,⊤)) = 0) [IsProper f] [IsReduced Y] [NoetherianSpace Y]
    (hs : Function.Surjective f) (hc : ConnectedOver f Set.univ) (V : Y.Opens)
    (s : Γ(X,f ⁻¹ᵁ V)) : ∃ e : ℕ, ∃ t : Γ(Y,V), f.app V t = s^(p^e) := by
  have : Surjective f := ⟨hs⟩
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  obtain ⟨ι,hι,W,hW,hcov⟩ := finiteAffineFamily V
  let i (a : ι) := homOfLE (show f ⁻¹ᵁ W a ≤ f ⁻¹ᵁ V from fun _ hx => (hW a).2 hx)
  choose e he using fun a => hc.powerAffine hp hchar hs (W a) (hW a).1 (X.presheaf.map (i a).op s)
  let d := Finset.univ.sup e
  choose t ht using fun a => appPowerLarger (he a) (show e a ≤ d from
    Finset.le_sup (f := e) (Finset.mem_univ a))
  exact ⟨d,liftOfCover V W (fun a => (hW a).2) hcov _ t (fun a => by
    rw [map_pow]; exact ht a)⟩

end BCHM.BPF
end
end
