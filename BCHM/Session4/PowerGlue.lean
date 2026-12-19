module

public import BCHM.Session4.PowerOpen
public import BCHM.Types.BasePointFree
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {p n : ℕ} {L : Line Z}

abbrev Line.window (L : Line Z) (g : Y ⟶ Z) (i : L.I) := (⊤ : Y.Opens) ⊓ g ⁻¹ᵁ L.V i

def Line.Matches (L : Line Z) (g : Y ⟶ Z) (n : ℕ) (s : ∀ i, Γ(Y,L.window g i)) : Prop :=
  ∀ i j y, ∀ hi : g y ∈ L.V i, ∀ hj : g y ∈ L.V j,
    Y.presheaf.germ (L.window g i) y ⟨trivial,hi⟩ (s i) =
    g.stalkMap y (Z.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨hi,hj⟩ (L.u i j).val)^n *
    Y.presheaf.germ (L.window g j) y ⟨trivial,hj⟩ (s j)

def Line.multiplier (L : Line Z) (g : Y ⟶ Z) (i j : L.I) :
    Γ(Y,L.window g i ⊓ L.window g j) :=
  g.appLE (L.V i ⊓ L.V j) (L.window g i ⊓ L.window g j) (fun _ h => ⟨h.1.2,h.2.2⟩) (L.u i j).val

theorem Line.multiplier_germ (L : Line Z) (g : Y ⟶ Z) (i j : L.I) (y : Y)
    (h : y ∈ L.window g i ⊓ L.window g j) :
    Y.presheaf.germ _ y h (L.multiplier g i j) =
      g.stalkMap y (Z.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨h.1.2,h.2.2⟩ (L.u i j).val) := by
  unfold multiplier Scheme.Hom.appLE
  erw [ConcreteCategory.comp_apply,TopCat.Presheaf.germ_res_apply,
    Scheme.Hom.germ_stalkMap_apply]

private def windowRes {W V : Y.Opens} (h : W ≤ V) (s : Γ(Y,V)) : Γ(Y,W) :=
  Y.presheaf.map (homOfLE h).op s

private theorem res_germ {W V : Y.Opens} (h : W ≤ V) (s : Γ(Y,V)) (y : Y) (hy : y ∈ W) :
    Y.presheaf.germ W y hy (windowRes h s) = Y.presheaf.germ V y (h hy) s :=
  Y.presheaf.germ_res_apply _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRatio {s : ∀ i, Γ(X,L.window (f ≫ g) i)}
    (hs : L.Matches (f ≫ g) n s) (i j : L.I) (d : ℕ)
    {t : Γ(Y,L.window g j)} (ht : f.app _ t = (s j)^d) :
    f.app (L.window g i ⊓ L.window g j)
      ((L.multiplier g i j)^(n*d) * windowRes inf_le_right t) =
      windowRes (show f ⁻¹ᵁ (L.window g i ⊓ L.window g j) ≤ L.window (f ≫ g) i
        from fun _ h => h.1) ((s i)^d) := by
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  erw [← Scheme.Hom.germ_stalkMap_apply f _ x hx,map_mul,map_pow,
    Line.multiplier_germ,res_germ,map_mul,map_pow,Scheme.Hom.germ_stalkMap_apply f _ x,
    ht,res_germ,map_pow,map_pow]
  have h := hs i j x hx.1.2 hx.2.2
  erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply] at h
  erw [h,mul_pow,pow_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem matchesOfLift [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    {s : ∀ i, Γ(X,L.window (f ≫ g) i)} (hs : L.Matches (f ≫ g) n s) (d : ℕ)
    (t : ∀ i, Γ(Y,L.window g i)) (ht : ∀ i, f.app _ (t i) = (s i)^d) :
    L.Matches g (n*d) t := by
  intro i j y hi hj
  let W := L.window g i ⊓ L.window g j
  have he : windowRes (show W ≤ L.window g i from inf_le_left) (t i) =
      (L.multiplier g i j)^(n*d) * windowRes inf_le_right (t j) := by
    apply f.app_injective
    rw [liftedRatio hs i j d (ht j),← ht i]
    unfold windowRes
    rw [← ConcreteCategory.comp_apply,f.naturality]
    rfl
  have hy : y ∈ W := ⟨⟨trivial,hi⟩,⟨trivial,hj⟩⟩
  have e := congrArg (Y.presheaf.germ W y hy) he
  erw [res_germ,map_mul,map_pow,Line.multiplier_germ,res_germ] at e
  exact e

private theorem finiteWindows [CompactSpace Y] (L : Line Z) (g : Y ⟶ Z) :
    ∃ I : Finset L.I, ∀ y : Y, ∃ i ∈ I, y ∈ L.window g i := by
  have h : Set.univ ⊆ ⋃ i, (L.window g i : Set Y) := by
    intro y _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show g y ∈ iSup L.V from
      L.cover.symm ▸ (Opens.mem_top _))
    exact Set.mem_iUnion.mpr ⟨i,trivial,hi⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover _ (fun i => (L.window g i).isOpen) h
  refine ⟨I,fun y => ?_⟩
  obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
  exact ⟨i,hi,hyi⟩

/-- Pullbacks of sections are detected on a finite set of frames.
The transition equations reconstruct the other frames with the same exponent. -/
theorem ConnectedOver.descendSection [IsProper f] [IsReduced Y] [NoetherianSpace Y]
    (hp : p.Prime) (hchar : (p : Γ(Y,⊤)) = 0)
    (hsur : Function.Surjective f) (hc : ConnectedOver f Set.univ)
    {s : ∀ i, Γ(X,L.window (f ≫ g) i)} (hs : L.Matches (f ≫ g) n s) :
    ∃ (e : ℕ) (t : ∀ i, Γ(Y,L.window g i)), L.Matches g (n*p^e) t ∧
      ∀ i, f.app _ (t i) = (s i)^(p^e) := by
  have : Surjective f := ⟨hsur⟩
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  obtain ⟨I,hI⟩ := finiteWindows L g
  choose e he using fun i => hc.powerOpen hp hchar hsur (L.window g i) (s i)
  let d := I.sup e
  choose u hu using fun i : I => appPowerLarger (he i.val)
    (show e i.val ≤ d from Finset.le_sup i.property)
  have aux (i : L.I) : ∃ t : Γ(Y,L.window g i), f.app _ t = (s i)^(p^d) := by
    let W (j : I) := L.window g i ⊓ L.window g j.val
    have hcov : L.window g i ≤ iSup W := by
      intro y hy
      obtain ⟨j,hj,hy'⟩ := hI y
      exact Opens.mem_iSup.mpr ⟨⟨j,hj⟩,hy,hy'⟩
    exact liftOfCover (f := f) _ W (fun _ => inf_le_left) hcov _ _
      (fun j => liftedRatio hs i j.val _ (hu j))
  choose t ht using aux
  exact ⟨d,t,matchesOfLift hs _ t ht,ht⟩

end BCHM.BPF
end
end
