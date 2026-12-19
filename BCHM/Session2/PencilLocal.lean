module
public import BCHM.Session2.PencilChartBound
public import BCHM.Session2.FiniteCover
import BCHM.Session1.Restriction
import BCHM.Session2.Lattice
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Localization of the comparison using the marking over the normalized graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {T : PencilModel B G} {m : ℕ} {x : T.R.T.S}

/-- The generic point and field map of the morphism to the normalized
graph are those defined by the marked exceptional divisor. -/
def Compatible (T : PencilModel B G) : Prop :=
  T.π (genericPoint T.R.T.S) = B.f.f B.E.val ∧
  ∀ {f : B.V.F} {s : T.U.F} {b : T.R.T.F},
    RestrictsFunction T.ν.ι (B.f.pull f) s → RestrictsFunction T.π f b → T.field s = b

def region (B : Pencil J) (σ : Bool) : B.V.S.Opens :=
  ⟨{y | Reg y (signed σ (base B))},FiniteCover.regOpen _⟩

theorem scalarUnit (ht : Compatible T) {U : B.V.S.Opens} [Nonempty U]
    [Nonempty (B.f.f ⁻¹ᵁ U)] (t : Γ(B.V.S,U)) (hx : T.π x ∈ B.V.S.basicOpen t) :
    ∃ s, RestrictsFunction T.ν.ι (B.Y.S.germToFunctionField _ (B.f.f.app U t)) s ∧
      T.field s ≠ 0 ∧ Reg x (T.field s)⁻¹ := by
  have hxU := B.V.S.basicOpen_le t hx
  have hy : B.f.f B.E.val ∈ U := by
    rw [← ht.1]
    exact (((genericPoint_spec _).specializes (Set.mem_univ x)).map T.π.continuous).mem_open
      U.isOpen hxU
  have hr : Reg B.E.val (B.f.pull (B.V.S.germToFunctionField U t)) := by
    refine ⟨B.f.f.stalkMap B.E.val (B.V.S.presheaf.germ U _ hy t),?_⟩
    rw [B.f.pull_stalk,B.V.S.algebraMap_germ_eq_germToFunctionField hy]
  obtain ⟨s,hs⟩ := restrictOfReg T.ν hr
  have h := Session1.restrict_germ T.π x (B.V.S.presheaf.germ U _ hxU t)
  rw [B.V.S.algebraMap_germ_eq_germToFunctionField hxU] at h
  have hu := ((B.V.S.mem_basicOpen t _ hxU).mp hx).map (T.π.stalkMap x).hom
  refine ⟨s,?_,?_⟩
  · rw [← Polynomial.C_injective (FiniteCover.scalarEq B.f U t)]
    exact hs
  rw [ht.2 hs h]
  refine ⟨(hu.map (algebraMap _ T.R.T.S.functionField)).ne_zero,?_⟩
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨v,(inv_eq_of_mul_eq_one_right ?_).symm⟩
  rw [← map_mul,show T.π.stalkMap x _ * v = 1 from hv,map_one]

theorem localBound (hb : B.Properties) (hw : Bound G J) (ht : Compatible T)
    (ha : ∀ σ, IsAffineOpen (region B σ)) (V : B.V.S.affineOpens)
    {f : B.Y.F} {s : T.U.F} (hf : IsSection B.P (B.f.f ⁻¹ᵁ V.1) m f)
    (hs : RestrictsFunction T.ν.ι f s) :
    IsSection T.H (T.π ⁻¹ᵁ V.1) m (T.field s) := by
  refine sectionOn.mpr fun x hx => ?_
  change T.π x ∈ V.1 at hx
  obtain ⟨σ,hu⟩ : ∃ σ, T.π x ∈ region B σ := by
    rcases B.gw.2.1 (T.π x) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  let U := region B σ
  have : Nonempty U := ⟨⟨T.π x,hu⟩⟩
  obtain ⟨t,htV,hxt⟩ := (ha σ).exists_basicOpen_le (V := V.1) ⟨T.π x,hx⟩ hu
  have hη : B.f.f B.E.val ∈ B.V.S.basicOpen t := by
    rw [← ht.1]
    exact (((genericPoint_spec _).specializes (Set.mem_univ x)).map T.π.continuous).mem_open
      (B.V.S.basicOpen t).isOpen hxt
  have : Nonempty (B.f.f ⁻¹ᵁ B.V.S.basicOpen t) := ⟨⟨B.E.val,hη⟩⟩
  have : Nonempty (B.f.f ⁻¹ᵁ U) := ⟨⟨B.E.val,B.V.S.basicOpen_le t hη⟩⟩
  have hp : IsSection B.P (B.f.f ⁻¹ᵁ B.V.S.basicOpen t) m f :=
    sectionOn.mpr fun y hy => sectionOn.mp hf y (htV hy)
  obtain ⟨n,hn⟩ := FiniteCover.clearOne (a := B.f) B.gx.1 t m hp
  obtain ⟨u,hu',hu0,hur⟩ := scalarUnit ht t (x := x) hxt
  have hr := restrictMul (restrictPow hu' n) hs
  by_cases hz : (B.Y.S.germToFunctionField _ (B.f.f.app U t))^n*f = 0
  · have e := restrictUnique hr (show RestrictsFunction T.ν.ι _ 0 from
        ⟨0,(map_zero _).trans hz.symm,map_zero (T.ν.ι.stalkMap _).hom⟩)
    exact .inl ((mul_eq_zero.mp (by rw [← map_pow,← map_mul,e,map_zero] :
      T.field u^n * T.field s = 0)).resolve_left (pow_ne_zero n hu0))
  have h := chart (m := m) hb hw σ (x := x) hu
    (fun P hP => (sectionOn.mp (hn n le_rfl) P.val hP).resolve_left hz P
      (specializes_refl _)) hr
  have hh := localMul (localPow (Lattice.localOfReg hur) n) h
  rwa [smul_zero,zero_add,map_mul,map_pow,← mul_assoc,← mul_pow,inv_mul_cancel₀ hu0,
    one_pow,one_mul] at hh

end BCHM.Comparison.PencilExpansion
end
