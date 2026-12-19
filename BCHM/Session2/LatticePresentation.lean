module

public import BCHM.Session2.LatticeSheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackLocalGeneration
import BCHM.Session2.LatticeRelations
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleFinitePresentation
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-! Finite presentations for the sheaf of a rational lattice. A finite
system for the stalks on one affine open supplies a finite set of
generators and the kernel over the coordinate ring supplies the relations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Sheaves.LocalGeneration
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
open BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {r n : ℕ} {U V : X.S.Opens}
    (M : Lattice X r)

def evaluate (U : X.S.Opens) [Nonempty U] : M.vectors U →+ (Fin r → X.F) where
  toFun z := z.val ⟨inferInstance⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evaluate_injective (U : X.S.Opens) [Nonempty U] :
    Function.Injective (M.evaluate U) :=
  fun _ _ h => Subtype.ext (funext fun _ => h)

theorem evaluate_combination [Nonempty U] (a : Fin n → Γ(X.S,U))
    (s : Fin n → M.vectors U) :
    M.evaluate U (combinationValue M.moduleSheaf a s) =
      ∑ i, X.S.germToFunctionField U (a i) • M.evaluate U (s i) := by
  change M.evaluate U (∑ i, a i • s i) = _
  rw [map_sum]
  rfl

private theorem restrictedValue [Nonempty U] [Nonempty V] (g : V ⟶ U) (f : Γ(X.S,U)) :
    X.S.germToFunctionField V (X.S.presheaf.map g.op f) =
      X.S.germToFunctionField U f :=
  TopCat.Presheaf.germ_res_apply' _ _ _ _ _

theorem presentation [Nonempty U] (hu : IsAffineOpen U) (b : Fin n → Fin r → X.F)
    (hb : ∀ y ∈ U, ∀ z : Fin r → X.F, z ∈ M.stalk y ↔
      ∃ c : Fin n → X.F, (∀ i, Reg y (c i)) ∧ z = ∑ i, c i • b i) :
    ∃ P : (M.moduleSheaf.over U).Presentation, P.IsFinite := by
  have hv (i : Fin n) (y) (hy : y ∈ U) : b i ∈ M.stalk y := by
    refine (hb y hy _).mpr ⟨fun j => if j = i then 1 else 0,fun j => ?_,?_⟩
    · change Reg y (if j = i then 1 else 0)
      split
      · exact (ringAt y).one_mem
      · exact (ringAt y).zero_mem
    · simp [ite_smul]
  let s (i : Fin n) : M.vectors U := ⟨fun _ => b i,fun _ => hv i⟩
  obtain ⟨l,t,ht,hh⟩ := finiteRelations hu b
  refine Stacks.SheafOfModules.exists_isFinite_presentation_over_of_isPresentationData
    M.moduleSheaf s t ⟨?_,?_,?_⟩
  · intro j
    apply M.evaluate_injective U
    erw [evaluate_combination,map_zero]
    exact ht j
  · intro V g z x hx
    have : Nonempty V := ⟨⟨x,hx⟩⟩
    let v : M.vectors V := z
    obtain ⟨c,hc,he⟩ := (hb x (leOfHom g hx) _).mp (v.property ⟨this⟩ x hx)
    obtain ⟨W,hw,hle,hne,a,ha⟩ := tupleSection hx c hc
    refine ⟨W,homOfLE hle,⟨a,?_⟩,hw⟩
    apply M.evaluate_injective W
    erw [evaluate_combination]
    change (∑ i, X.S.germToFunctionField W (a i) • b i) = v.val ⟨_⟩
    simp only [ha,← he]
  · intro V g a e x hx
    have : Nonempty V := ⟨⟨x,hx⟩⟩
    have hzero := congrArg (M.evaluate V) e
    erw [evaluate_combination,map_zero] at hzero
    let a' (i : Fin n) : X.F := X.S.germToFunctionField V (a i)
    obtain ⟨c,hc,he⟩ := hh x (leOfHom g hx) a' (fun i => regSection hx _) hzero
    obtain ⟨W,hw,hle,hne,d,hd⟩ := tupleSection hx c hc
    refine ⟨W,homOfLE hle,⟨d,fun i => ?_⟩,hw⟩
    apply X.S.germToFunctionField_injective W
    change X.S.germToFunctionField W (∑ j, d j *
      X.S.presheaf.map (homOfLE hle).op (X.S.presheaf.map g.op (t j i))) =
      X.S.germToFunctionField W (X.S.presheaf.map (homOfLE hle).op (a i))
    simp only [map_sum,map_mul,restrictedValue,hd]
    exact he i

theorem coherent : M.moduleSheaf.IsCoherent := by
  apply Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation
  have hh (x : X.S) : ∃ U : X.S.Opens, x ∈ U ∧
      ∃ P : (M.moduleSheaf.over U).Presentation, P.IsFinite := by
    obtain ⟨V,n,b,hv,hb⟩ := M.finite x
    obtain ⟨U,hu,hx,h⟩ := exists_isAffineOpen_mem_and_subset hv
    have : Nonempty U := ⟨⟨x,hx⟩⟩
    exact ⟨U,hx,M.presentation hu b (fun y hy => hb y (h hy))⟩
  choose U hx h using hh
  refine Stacks.SheafOfModules.isFinitePresentation_of_coversTop U ?_ h
  refine (Opens.coversTop_iff (X.S : Type u) U).2 (IsOpenCover.mk ?_)
  exact eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ⟨z,hx z⟩

end BCHM.Comparison.Lattice
end
