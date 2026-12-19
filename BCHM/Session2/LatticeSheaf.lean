module

public import BCHM.Session2.Lattice
public import BCHM.Session2.FoundationsSheaf

/-! A sheaf of modules with sections in a fixed rational vector space.
The empty open is handled by evaluating only on witnesses of nonemptiness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
open BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ} (M : Lattice X r)

abbrev onVectors (U : X.S.Opens) : Module Γ(X.S,U) (PLift (Nonempty U) → Fin r → X.F) :=
  Module.compHom _ (scalar (X := X) U)

def vectors (U : X.S.Opens) :
    letI := onVectors (X := X) (r := r) U
    Submodule Γ(X.S,U) (PLift (Nonempty U) → Fin r → X.F) := by
  letI := onVectors (X := X) (r := r) U
  refine { carrier := {s | ∀ h, ∀ y ∈ U, s h ∈ M.stalk y}
           zero_mem' := fun _ y _ => M.zero y
           add_mem' := fun ha hb h y hy => M.add (ha h y hy) (hb h y hy)
           smul_mem' := ?_ }
  intro c s hs h y hy
  have := h.down
  exact M.mul (show Reg y (X.S.germToFunctionField U c) from
    ⟨_,X.S.algebraMap_germ_eq_germToFunctionField hy c⟩) (hs h y hy)

def res {U V : X.S.Opens} (h : V ≤ U) (s : M.vectors U) : M.vectors V :=
  ⟨fun hv => s.val ⟨subset_nonempty h hv.down⟩,fun _ y hy => s.property _ y (h hy)⟩

def presheaf : PresheafOfModules.{u} X.S.ringCatSheaf.obj where
  obj U := ModuleCat.of Γ(X.S,U.unop) (M.vectors U.unop)
  map {U V} f := by
    letI := Module.compHom (M.vectors V.unop) (X.S.presheaf.map f).hom
    refine ModuleCat.ofHom ?_
    exact
      { toFun := M.res (leOfHom f.unop)
        map_add' := fun _ _ => rfl
        map_smul' := by
          intro c s
          refine Subtype.ext (funext (fun hV => ?_))
          have hU := subset_nonempty (leOfHom f.unop) hV.down
          have := hV.down
          have he : X.S.germToFunctionField V.unop (X.S.presheaf.map f c) =
              X.S.germToFunctionField U.unop c :=
            TopCat.Presheaf.germ_res_apply' _ _ _ _ _
          exact congrArg (fun z : X.F => z • s.val ⟨hU⟩) he.symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem gluing {ι : Type u} (U : ι → X.S.Opens) (s : ∀ i, M.vectors (U i))
    (h : ∀ i j, M.res (show U i ⊓ U j ≤ U i from inf_le_left) (s i) =
      M.res inf_le_right (s j)) :
    ∃! t : M.vectors (⨆ i, U i), ∀ i, M.res (le_iSup U i) t = s i := by
  have compat (i j) (hi : Nonempty (U i)) (hj : Nonempty (U j)) :
      (s i).val ⟨hi⟩ = (s j).val ⟨hj⟩ :=
    congrArg (fun z : M.vectors (U i ⊓ U j) =>
      z.val ⟨⟨⟨genericPoint X.S,generic hi,generic hj⟩⟩⟩) (h i j)
  have ht (h : Nonempty (⨆ i, U i : X.S.Opens)) : ∃ i, Nonempty (U i) := by
    obtain ⟨⟨x,hx⟩⟩ := h
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i,⟨⟨x,hi⟩⟩⟩
  choose a ha using ht
  let z := fun u : PLift (Nonempty (⨆ i, U i : X.S.Opens)) => (s (a u.down)).val ⟨ha u.down⟩
  have hz (u) (x) (hx : x ∈ (⨆ i, U i : X.S.Opens)) : z u ∈ M.stalk x := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    rw [show z u = (s i).val ⟨⟨⟨x,hi⟩⟩⟩ from compat _ _ _ _]
    exact (s i).property _ x hi
  refine ⟨⟨z,hz⟩,fun i => Subtype.ext (funext fun u => compat _ _ _ u.down),fun t ht => ?_⟩
  exact Subtype.ext (funext fun u =>
    congrArg (fun y : M.vectors (U (a u.down)) => y.val ⟨ha u.down⟩) (ht (a u.down)))

def moduleSheaf : SheafOfModules.{u} X.S.ringCatSheaf := by
  refine ⟨M.presheaf,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  exact fun _ U s hs => M.gluing U s hs

end BCHM.Comparison.Lattice
end
