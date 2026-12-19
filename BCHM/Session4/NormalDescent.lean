module

public import BCHM.Session4.PullLine

public import BCHM.Session4.NormalGenerator
public import BCHM.Session4.LocalSemi
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {T S B : Scheme.{u}} {k : Type u} [Field k] {Z U : Variety k}

theorem uniformGenerators (P : Line S) (O : S.Opens) (ho : IsCompact (O : Set S))
    (h : ∀ x : S, x ∈ O → ∃ m : ℕ, 0 < m ∧ P.generator (𝟙 S) m O x) :
    ∃ m : ℕ, 0 < m ∧ Generates P (𝟙 S) m O := by
  choose m hm hgen using fun x : O => h x x.property
  unfold Line.generator at hgen
  choose t ht hi using hgen
  choose i hi hu using hi
  let V (x : O) := S.basicOpen (t x (i x))
  obtain ⟨I,hI⟩ := ho.elim_finite_subcover (fun x => (V x : Set S)) (fun x => (V x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(S.mem_basicOpen _ _ (hi ⟨x,hx⟩)).mpr (hu _)⟩)
  refine ⟨∏ x ∈ I, m x, Finset.prod_pos (fun x _ => hm x),fun y hy => ?_⟩
  obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp (hI hy)
  have hv := S.basicOpen_le (t x (i x)) hyx
  have hunit := (S.mem_basicOpen _ _ hv).mp hyx
  obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem m hx
  rw [hr]
  exact ⟨fun j => (t x j)^r,fun j l z hz hj hl => by
    rw [map_pow,ht x j l z hz hj hl,mul_pow,pow_mul,map_pow],
    i x,hv,by rw [map_pow]; exact hunit.pow _⟩

/-- Normal descent for a proper surjection to a variety. Choose the
reduced closure of one point above the generic point. Each coefficient
of the minimal polynomial of a generator descends on every chart.
Compactness supplies the common exponent required by SemiPull. -/
theorem normalDescentVariety (q : Z.S ⟶ U.S) (i : T ⟶ Z.S)
    (hq : ProjectiveOver q) (hi : IsProper i) (hs : Function.Surjective i)
    (hz : IsNormal Z.S) (P : Line Z.S) (h : SemiPull q P i) :
    SemiPull q P (𝟙 Z.S) := by
  obtain ⟨x,hx⟩ := hs (genericPoint Z.S)
  let C : Closeds T := ⟨closure {x},isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let j := I.subschemeι
  have hj : Set.range j = closure {x} :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal C
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
      (hj.symm ▸ isIrreducible_singleton.closure)
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have sur : Function.Surjective (j ≫ i) := by
    obtain ⟨z,hz⟩ : x ∈ Set.range j := by rw [hj]; exact subset_closure rfl
    have hη : genericPoint Z.S ∈ Set.range (j ≫ i) := ⟨z,by rw [Scheme.Hom.comp_apply,hz,hx]⟩
    exact fun y => (genericPoint_specializes y).mem_closed (j ≫ i).isClosedMap.isClosed_range hη
  obtain ⟨n,hn,hg⟩ := h
  have := Z.compact
  have : AlgebraicGeometry.IsNoetherian Z.S := {}
  refine semiPullOfAffinePowers q (fun A => ?_)
  rw [Category.id_comp]
  let O := q ⁻¹ᵁ A.1
  have hv : Generates P (j ≫ i) n ((j ≫ i) ⁻¹ᵁ O) := (hg A).pullOpen j
  exact uniformGenerators P O (NoetherianSpace.isCompact _) (NormalCoefficients.generator sur hz P O hn hv)

end BCHM.BPF
end
