module

public import BCHM.Session2.ResolutionPencilMark
import BCHM.Session3.GStepsStein
import BCHM.Session1.Restriction
import BCHM.Session2.ResolutionStalk

/-! The generic point of the comparison bundle maps to the centre of
the exceptional prime on the base graph. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilRoots
variable {k : Type u} [Field k] {X W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
variable {G : Cut C} {B : Pencil J} {T : PencilModel B G}

theorem residue (ht : T.Compares) {f : B.V.F} (hf : Reg (B.f.f B.E.val) f)
    {b : T.R.T.F} (hb : RestrictsFunction T.π f b) :
    RestrictsFunction T.ν.ι (B.f.pull f) (T.field.symm b) := by
  have h : Reg B.E.val (B.f.pull f) := by
    obtain ⟨r,rfl⟩ := hf
    exact ⟨_,B.f.pull_stalk B.E.val r⟩
  obtain ⟨s,hs⟩ := restrictOfReg T.ν h
  rwa [← marking ht hs hb,T.field.symm_apply_apply]

private theorem zero {Y : Variety k} {i : Y.S ⟶ X.S} {V : X.S.Opens}
    [Nonempty V] (hv : i (genericPoint Y.S) ∈ V) (a : Γ(X.S,V)) {b : Y.F}
    (hb : RestrictsFunction i (X.S.germToFunctionField V a) b) :
    i (genericPoint Y.S) ∈ X.S.basicOpen a ↔ b ≠ 0 := by
  let η := genericPoint Y.S
  let u := X.S.presheaf.germ V (i η) hv a
  have he : b = i.stalkMap η u := restrictUnique hb
    ⟨u,X.S.algebraMap_germ_eq_germToFunctionField hv a,rfl⟩
  rw [X.S.mem_basicOpen a _ hv,← isUnit_map_iff (i.stalkMap η).hom u,he]
  exact isUnit_iff_ne_zero

theorem genericOfRegular (ht : ScalarRegular T) :
    T.π (genericPoint T.R.T.S) = B.f.f B.E.val := by
  let x := T.π (genericPoint T.R.T.S)
  let y := B.f.f (T.ν.ι (genericPoint T.U.S))
  obtain ⟨V,hV,h⟩ := Graphs.affine_for_finite B.V
    (show ({x,y} : Set B.V.S).Finite from (Set.finite_singleton _).insert _)
  have hx : x ∈ V := h (by simp)
  have hy : y ∈ V := h (by simp)
  have : Nonempty V := ⟨⟨x,hx⟩⟩
  suffices he : x = y by simpa only [x,y,T.ν.generic] using he
  suffices hxy : (⟨x,hx⟩ : V) = (⟨y,hy⟩ : V) from congrArg Subtype.val hxy
  apply hV.isoSpec.hom.injective
  change hV.primeIdealOf ⟨x,hx⟩ = hV.primeIdealOf ⟨y,hy⟩
  ext a
  apply not_iff_not.mp
  rw [← hV.mem_basicOpen_iff_notMem_primeIdealOf,← hV.mem_basicOpen_iff_notMem_primeIdealOf]
  let f := B.V.S.germToFunctionField V a
  let t := B.V.S.presheaf.germ V x hx a
  let r := B.V.S.presheaf.germ V y hy a
  let b : T.R.T.F := T.π.stalkMap (genericPoint T.R.T.S) t
  let s : T.U.F := (T.ν.ι ≫ B.f.f).stalkMap (genericPoint T.U.S) r
  have hb : RestrictsFunction T.π f b := ⟨t,B.V.S.algebraMap_germ_eq_germToFunctionField hx a,rfl⟩
  have hs : RestrictsFunction (T.ν.ι ≫ B.f.f) f s :=
    ⟨r,B.V.S.algebraMap_germ_eq_germToFunctionField hy a,rfl⟩
  have he : RestrictsFunction T.ν.ι (B.f.pull f) s := by
    refine ⟨B.f.f.stalkMap _ r,?_,?_⟩
    · rw [B.f.pull_stalk]
      exact congrArg B.f.pull (B.V.S.algebraMap_germ_eq_germToFunctionField hy a)
    · unfold s
      rw [Scheme.Hom.stalkMap_comp]
      rfl
  exact (zero hx a hb).trans (by rw [← markingOfRegular ht he hb,map_ne_zero];exact (zero hy a hs).symm)

theorem generic (ht : T.Compares) :
    T.π (genericPoint T.R.T.S) = B.f.f B.E.val :=
  genericOfRegular (fun hf hs _ hr => regular ht hf hs hr)

end BCHM.Comparison.PencilRoots
end
end
