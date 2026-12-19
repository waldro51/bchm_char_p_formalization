module

public import BCHM.Types.NefReduction
public import BCHM.Intersection
public import BCHM.Session1.BoundedChart
import BCHM.Session1.BoundedPairing
import BCHM.Session1.JetLength
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith

/-! A fixed matrix size for any generated factorization of a divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open Session1 Bounded
variable {k : Type u} [Field k] {X : Variety k} {A B D : Divisor X}
attribute [local instance] Variety.scalars

def Free (A : Divisor X) : Prop :=
  Cartier A ∧ ∀ x : X.S, ∃ t : X.F, IsSection A ⊤ 1 t ∧ GeneratesAt A 1 t x

abbrev space (A : Divisor X) := Submodule.span k (complete A 1)

theorem generator (hn : IsNormal X.S) {x : X.S} {t : X.F} (ht : GeneratesAt A 1 t x)
    {n : ℕ} (s : Fin n → X.F) (hs : ∀ i, s i ∈ complete A 1)
    (c : Fin n → k) (he : ∑ i, c i • s i = t) : ∃ i, GeneratesAt A 1 (s i) x := by
  have ht' : LocalEquation A x t⁻¹ := by
    obtain ⟨ht,V,hV,h⟩ := ht
    refine ⟨V,hV,inv_ne_zero ht,fun P hp => ?_⟩
    have hP := h P hp
    simp only [ord,Scheme.ord_inv,Int.cast_neg,Nat.cast_one,one_mul] at hP ⊢
    linarith
  let R := X.S.presheaf.stalk x
  let a (i : Fin n) : R := X.S.presheaf.germ ⊤ x (Opens.mem_top x)
    (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv (c i)))
  have ha (i) : algebraMap R X.S.functionField (a i) = algebraMap k X.F (c i) :=
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
  choose u hu using fun i => Pairing.section_germ hn ht' (hs i)
  have hsum : ∑ i, a i * u i = 1 := by
    apply IsFractionRing.injective R X.S.functionField
    rw [map_sum,map_one]
    calc
      _ = t⁻¹ * ∑ i, c i • s i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul,ha,hu,Algebra.smul_def]; ring
      _ = 1 := by rw [he,inv_mul_cancel₀ ht.1]
  by_contra! h
  have hmem : ∑ i, a i * u i ∈ IsLocalRing.maximalIdeal R :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (show ¬ IsUnit (u i) from
      fun hi => h i (Pairing.unit_generates ht' _ hi (hu i)))
  rw [hsum] at hmem
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

theorem pad (hn : IsNormal X.S) (ha : Free A) [Module.Finite k (space A)]
    {n : ℕ} (hle : hZero A ≤ n) : ∃ s : Fin n → X.F, GeneratedBy A s := by
  let b := Module.finBasis k (space A)
  let v : Fin (hZero A) → X.F := fun i => (b i).val
  let e := Fin.castLEEmb hle
  let s := Function.extend e v (fun _ => 0)
  have hv (i) : v i ∈ complete A 1 := section_span_mem hn _ _ (b i).property
  refine ⟨s,ha.1,fun j => ?_,fun x => ?_⟩
  · by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [show s (e i) = v i from e.injective.extend_apply _ _ _]
      exact hv i
    exact .inl (Function.extend_apply' _ _ _ h)
  obtain ⟨t,ht,hg⟩ := ha.2 x
  let u : space A := ⟨t,Submodule.subset_span ht⟩
  have h : ∑ i, b.repr u i • v i = t := by
    have hh := congrArg Subtype.val (b.sum_repr u)
    rw [Submodule.coe_sum] at hh
    exact hh
  obtain ⟨i,hi⟩ := generator hn hg v hv _ h
  exact ⟨e i,by rw [show s (e i) = v i from e.injective.extend_apply _ _ _]; exact hi⟩

theorem multiply {s t : X.F} (hs : s ∈ complete A 1) (ht : t ∈ complete B 1) :
    s * t ∈ complete (A+B) 1 := by
  by_cases h : s = 0
  · exact Or.inl (by rw [h,zero_mul])
  by_cases h' : t = 0
  · exact Or.inl (by rw [h',mul_zero])
  exact ProductChart.section_mul h h' hs ht

theorem bound (hn : IsNormal X.S) (hb : Free B) (he : A + B = D)
    (hfin : Module.Finite k (space D)) : Module.Finite k (space A) ∧ hZero A ≤ hZero D := by
  obtain ⟨t,ht,hg⟩ := hb.2 (genericPoint X.S)
  let f : space A →ₗ[k] space D := (LinearMap.mulRight k t).restrict
    (fun _ hs => Submodule.subset_span (he ▸ multiply (section_span_mem hn A _ hs) ht))
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext
    (mul_right_cancel₀ hg.1 (congrArg Subtype.val h))
  refine ⟨Module.Finite.of_injective f hinj,?_⟩
  change Module.finrank k (space A) ≤ Module.finrank k (space D)
  exact LinearMap.finrank_le_finrank_of_injective (f := f) hinj

theorem matrix (hn : IsNormal X.S) (ha : Free A) (hb : Free B) (he : A+B = D)
    (hfin : Module.Finite k (space D)) :
    ∃ M : Fin (hZero D) → Fin (hZero D) → X.F, RankOneMatrix D M ∧ Factors M A B := by
  obtain ⟨hA,h₁⟩ := bound hn hb he hfin
  obtain ⟨hB,h₂⟩ := bound hn ha ((add_comm B A).trans he) hfin
  obtain ⟨s,hs⟩ := pad hn ha h₁
  obtain ⟨t,ht⟩ := pad hn hb h₂
  refine ⟨fun i j => s i * t j,⟨he ▸ cartier_add ha.1 hb.1,fun i j =>
    he ▸ multiply (hs.2.1 i) (ht.2.1 j),fun _ _ _ _ => by ring,fun x => ?_⟩,
    s,t,hs,ht,fun _ _ => rfl⟩
  obtain ⟨i,hi⟩ := hs.2.2 x
  obtain ⟨j,hj⟩ := ht.2.2 x
  exact ⟨i,j,he ▸ (ProductChart.gen_mul hi.1 hj.1 (hs.2.1 i) (ht.2.1 j) x).mpr ⟨hi,hj⟩⟩

end BCHM.NR.Matrices
end
