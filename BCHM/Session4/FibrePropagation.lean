module

public import BCHM.Session4.GenericFrames
public import BCHM.Session4.FibreUnit
import Mathlib.Tactic.Ring

/-! A dual section nonzero somewhere on a connected proper fibre is a
unit along the whole fibre if the line itself is semiample there. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.RationalFrames
variable {S T F : Scheme.{u}} [IsIntegral T] {L : Line S} {g : T ⟶ S} {m : ℕ}

private theorem pullFunction (j : F ⟶ T) (V : F.Opens) (a : T.functionField)
    (h : ∀ y : F, y ∈ V → ∃ u : T.presheaf.stalk (j y), algebraMap _ T.functionField u = a) :
    ∃ t : Γ(F,V), ∀ y : F, ∀ hy : y ∈ V, ∃ u : T.presheaf.stalk (j y),
      algebraMap _ T.functionField u = a ∧ F.presheaf.germ V y hy t = j.stalkMap y u := by
  let U : Set T := {x | ∃ u : T.presheaf.stalk x, algebraMap _ T.functionField u = a}
  have hu : IsOpen U := by
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨u,hu⟩ := hx
    obtain ⟨W,hw,s,hs⟩ := T.presheaf.exists_germ_eq u
    have : Nonempty W := ⟨⟨x,hw⟩⟩
    refine ⟨W,fun z hz => ⟨T.presheaf.germ W z hz s,?_⟩,W.isOpen,hw⟩
    rw [T.algebraMap_germ_eq_germToFunctionField hz,
      ← T.algebraMap_germ_eq_germToFunctionField hw,hs,hu]
  let W : T.Opens := ⟨U,hu⟩
  obtain ⟨s,hs⟩ := sectionOfRegular W a (fun _ hx => hx)
  have hv : V ≤ j ⁻¹ᵁ W := fun y hy => h y hy
  refine ⟨j.appLE W V hv s,fun y hy => ⟨_,hs (j y) (hv hy),?_⟩⟩
  unfold Scheme.Hom.appLE
  erw [ConcreteCategory.comp_apply,TopCat.Presheaf.germ_res_apply,Scheme.Hom.germ_stalkMap_apply]

omit [IsIntegral T] in
private theorem glueTop {I : Type u} (V : I → F.Opens) (hc : ⊤ ≤ iSup V)
    (s : ∀ i, Γ(F,V i))
    (hs : ∀ i l y, ∀ hi : y ∈ V i, ∀ hl : y ∈ V l,
      F.presheaf.germ _ y hi (s i) = F.presheaf.germ _ y hl (s l)) :
    ∃ t : Γ(F,⊤), ∀ i y, ∀ hi : y ∈ V i,
      F.presheaf.germ ⊤ y trivial t = F.presheaf.germ _ y hi (s i) := by
  have hh : TopCat.Presheaf.IsCompatible F.presheaf V s := by
    intro i l
    apply TopCat.Presheaf.section_ext F.sheaf
    intro y hy
    change F.presheaf.germ (V i ⊓ V l) y hy
        (F.presheaf.map (Opens.infLELeft _ _).op (s i)) =
      F.presheaf.germ (V i ⊓ V l) y hy
        (F.presheaf.map (Opens.infLERight _ _).op (s l))
    erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply]
    exact hs i l y hy.1 hy.2
  obtain ⟨t,ht,_⟩ := F.sheaf.existsUnique_gluing' V ⊤ (fun i => homOfLE le_top) hc s hh
  refine ⟨t,fun i y hy => ?_⟩
  have hres : F.presheaf.map (homOfLE (show V i ≤ ⊤ from le_top)).op t = s i := ht i
  rw [← hres,TopCat.Presheaf.germ_res_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem dualIdentity (r : RationalFrames L g m) (A : T.functionField) (b : ℕ)
    (i l : L.I) (x : T) (hi : g x ∈ L.V i) (hl : g x ∈ L.V l)
    (u v : T.presheaf.stalk x)
    (hu : algebraMap _ T.functionField u = A / r.weight i ^ b)
    (hv : algebraMap _ T.functionField v = A / r.weight l ^ b) :
    u * (g.stalkMap x (S.presheaf.germ (L.V i ⊓ L.V l) _ ⟨hi,hl⟩
      (L.u i l).val))^(m*b) = v := by
  let w := g.stalkMap x (S.presheaf.germ (L.V i ⊓ L.V l) _ ⟨hi,hl⟩ (L.u i l).val)
  have hw : IsUnit w := ((L.u i l).isUnit.map
    (S.presheaf.germ (L.V i ⊓ L.V l) (g x) ⟨hi,hl⟩).hom).map (g.stalkMap x).hom
  have hw' := (hw.map (algebraMap _ T.functionField)).ne_zero
  apply IsFractionRing.injective _ T.functionField
  rw [map_mul,map_pow,hu,hv,r.trans i l x hi hl,mul_pow,← pow_mul]
  change A / (algebraMap _ T.functionField w ^ (m*b) * r.weight l ^ b) *
    algebraMap _ T.functionField w ^ (m*b) = A / r.weight l ^ b
  field_simp [r.ne l]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
theorem propagate {K : Type u} [Field K] (p : F ⟶ Spec (.of K))
    [IsProper p] [PreconnectedSpace F] (j : F ⟶ T)
    (r : RationalFrames L g m) (A : T.functionField) (b : ℕ)
    {n : ℕ} (hn : 0 < n) (hgen : Generates L (j ≫ g) n ⊤)
    (hreg : ∀ y : F, ∀ i, g (j y) ∈ L.V i → ∃ u : T.presheaf.stalk (j y),
      algebraMap _ T.functionField u = A / r.weight i ^ b)
    (x : F) (hx : ∀ i, g (j x) ∈ L.V i → ∀ u : T.presheaf.stalk (j x),
      algebraMap _ T.functionField u = A / r.weight i ^ b → IsUnit u) :
    ∀ y : F, ∀ i, g (j y) ∈ L.V i → ∃ u : T.presheaf.stalk (j y),
      IsUnit u ∧ algebraMap _ T.functionField u = A / r.weight i ^ b := by
  let V (i : L.I) := (⊤ : F.Opens) ⊓ (j ≫ g) ⁻¹ᵁ L.V i
  have hc : ⊤ ≤ iSup V := by
    intro y _
    have h : g (j y) ∈ iSup L.V := L.cover.symm ▸ Opens.mem_top _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
    exact Opens.mem_iSup.mpr ⟨i,trivial,hi⟩
  choose t ht using fun i => pullFunction j (V i) (A / r.weight i ^ b)
    (fun y hy => hreg y i hy.2)
  obtain ⟨s,hs,i,hi,hu⟩ := hgen x trivial
  let w (l : L.I) : Γ(F,V l) := (t l)^n * (s l)^(m*b)
  have hw (a l : L.I) (y : F) (ha : y ∈ V a) (hl : y ∈ V l) :
      F.presheaf.germ _ y ha (w a) = F.presheaf.germ _ y hl (w l) := by
    obtain ⟨u,hu,hu'⟩ := ht a y ha
    obtain ⟨v,hv,hv'⟩ := ht l y hl
    have h := congrArg (j.stalkMap y) (dualIdentity r A b a l (j y) ha.2 hl.2 u v hu hv)
    rw [map_mul,map_pow] at h
    have h' := hs a l y trivial ha.2 hl.2
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply] at h'
    unfold w
    erw [map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,hu',hv',h',← h,
      mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n (m*b)]
    exact (mul_assoc _ _ _).symm
  obtain ⟨d,hd⟩ := glueTop V hc w hw
  have hunit : IsUnit (F.presheaf.germ ⊤ x trivial d) := by
    obtain ⟨u,he,he'⟩ := ht i x hi
    rw [hd i x hi]
    unfold w
    erw [map_mul,map_pow,map_pow,he']
    exact (((hx i hi.2 u he).map (j.stalkMap x).hom).pow n).mul (hu.pow _)
  intro y l hl
  have hy := unitOnFibre p d hunit y
  obtain ⟨v,he,he'⟩ := ht l y ⟨trivial,hl⟩
  rw [hd l y ⟨trivial,hl⟩] at hy
  unfold w at hy
  erw [map_mul,map_pow,he'] at hy
  exact ⟨v,(isUnit_map_iff (j.stalkMap y).hom _).mp
    ((isUnit_pow_iff hn.ne').mp (isUnit_of_mul_isUnit_left hy)),he⟩

end BCHM.BPF.RationalFrames
end
