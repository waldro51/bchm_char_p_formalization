module

public import BCHM.Session2.LatticeSheaf
public import BCHM.Session2.FoundationsCech
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechCohomologyIso
import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComparison
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! The first two differentials on rational cochains. Irreducibility lets
us compare section values at the generic point of every intersection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Cohomology Stacks.Cohomology.CechSheaf
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
open BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {r m : ℕ}
    (M : Lattice X r) (V : Atlas X m)

private abbrev opens (i : ULift.{u} (Fin m)) := V.U i.down

private theorem covered : (⊤ : X.S.Opens) = ⨆ i, opens V i := by
  symm
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := V.cover x
  exact Opens.mem_iSup.mpr ⟨⟨i⟩,hi⟩

private theorem live {n : ℕ} (i : Fin (n+1) → Fin m) :
    Nonempty (⨅ j, V.U (i j) : X.S.Opens) := by
  refine ⟨⟨genericPoint X.S,?_⟩⟩
  rw [← SetLike.mem_coe,Opens.coe_iInf,Set.mem_iInter]
  exact fun j => generic (V.live (i j))

private abbrev complex := cechModuleComplex ⊤ (opens V) (covered V) M.moduleSheaf

private abbrev component {n : ℕ} (z : (complex M V).X n) (i : Fin (n+1) → Fin m) :
    M.vectors (⨅ j, V.U (i j)) :=
  (show ∀ i : Fin (n+1) → ULift.{u} (Fin m), M.vectors (⨅ j, opens V (i j)) from z)
    (ULift.up ∘ i)

private def read (n : ℕ) : (complex M V).X n →+ ((Fin (n+1) → Fin m) → Fin r → X.F) where
  toFun z i := (component M V z i).val ⟨live V i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem injective (n : ℕ) : Function.Injective (read M V n) := by
  intro y z h
  funext i
  exact Subtype.ext (funext fun _ => congrFun h (ULift.down ∘ i))

private def val {U : X.S.Opens} (hu : Nonempty U) : M.vectors U →+ (Fin r → X.F) where
  toFun z := z.val ⟨hu⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem read_diff (n : ℕ) (z : (complex M V).X n) (i : Fin (n+2) → Fin m) :
    read M V (n+1) (((complex M V).d n (n+1)).hom z) i =
      ∑ j : Fin (n+2), (-1:ℤ)^j.val • read M V n z (i ∘ j.succAbove) := by
  unfold complex
  rw [cechModuleComplex_d]
  let U := ⨅ j, V.U (i j)
  let h (j : Fin (n+2)) : U ≤ ⨅ l, V.U ((i ∘ j.succAbove) l) :=
    le_iInf fun l => iInf_le (fun j => V.U (i j)) (j.succAbove l)
  change val M (live V i)
    (∑ j : Fin (n+2), (-1:ℤ)^j.val •
      M.res (h j) (component M V z (i ∘ j.succAbove))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  rfl

private theorem exactOne (hc : M.moduleSheaf.IsCoherent)
    (hz : IsZero (Hgroup X.S.ringCatSheaf ⊤ 1 M.moduleSheaf)) :
    ((complex M V).sc' 0 1 2).Exact := by
  have := X.quasiProjective.isSeparated
  have : IsSeparated (terminal.from X.S) := by
    rw [← terminal.comp_from X.toSpec]
    infer_instance
  have ha (p : ℕ) (s : Fin (p+1) → ULift.{u} (Fin m)) :
      IsAffineOpen (⨅ j, opens V (s j)) :=
    IsAffineOpen.iInf (fun j => V.aff (s j).down)
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    M.moduleSheaf).1
  have h := (CechVanishing.isZero_Hgroup_iff_isZero_cechHomology
    X.S ⊤ (opens V) (covered V) ha M.moduleSheaf 1).mp hz
  let e := HomologicalComplex.homologyMapIso
    (cechComplexModuleIso ⊤ (opens V) (covered V) M.moduleSheaf) 1
  let e' := (complex M V).homologyIsoSc' 0 1 2 (by simp) (by simp)
  exact (ShortComplex.exact_iff_isZero_homology _).mpr (h.of_iso (e ≪≫ e').symm)

theorem splitCocycle (hc : M.moduleSheaf.IsCoherent)
    (hz : IsZero (Hgroup X.S.ringCatSheaf ⊤ 1 M.moduleSheaf))
    (c : Fin m → Fin m → Fin r → X.F)
    (hs : ∀ i j x, x ∈ V.U i → x ∈ V.U j → c i j ∈ M.stalk x)
    (he : ∀ i j l, c i j + c j l = c i l) :
    ∃ b : Fin m → Fin r → X.F, (∀ i x, x ∈ V.U i → b i ∈ M.stalk x) ∧
      ∀ i j, c i j = b j - b i := by
  let z (i : Fin 2 → ULift.{u} (Fin m)) : M.vectors (⨅ j, opens V (i j)) :=
    ⟨fun _ => c (i 0).down (i 1).down,fun _ x h =>
      hs _ _ x (iInf_le (fun j => opens V (i j)) 0 h) (iInf_le (fun j => opens V (i j)) 1 h)⟩
  have hd : ((complex M V).d 1 2).hom z = 0 := by
    apply injective M V 2
    rw [map_zero]
    funext i
    erw [read_diff M V 1 z i,Fin.sum_univ_three]
    change (1:ℤ) • c (i 1) (i 2) + (-1:ℤ) • c (i 0) (i 2) + (1:ℤ) • c (i 0) (i 1) = 0
    rw [one_smul,one_smul,neg_one_smul,← he (i 0) (i 1) (i 2)]
    abel
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp (exactOne M V hc hz) z hd
  change ((complex M V).d 0 1).hom w = z at hw
  refine ⟨fun i => read M V 0 w (fun _ => i),fun i x h => ?_,fun i j => ?_⟩
  · exact (component M V w (fun _ => i)).property ⟨live V _⟩ x (by simpa)
  have e := read_diff M V 0 w ![i,j]
  rw [hw,Fin.sum_univ_two,
    show (![i,j] ∘ (0:Fin 2).succAbove) = fun _ => j by funext l; fin_cases l; rfl,
    show (![i,j] ∘ (1:Fin 2).succAbove) = fun _ => i by funext l; fin_cases l; rfl] at e
  change c i j = (1:ℤ) • read M V 0 w (fun _ => j) + (-1:ℤ) • read M V 0 w (fun _ => i) at e
  simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using e

end BCHM.Comparison.Lattice
end
