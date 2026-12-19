module
public import BCHM.Session3.ValWeightData
public import BCHM.Dilution
import BCHM.Session1.JetLength
import BCHM.Session2.DilutionSmooth
import BCHM.Session2.DilutionDlt
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Actual linear combinations witnessing the marked boundary on a resolution. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.CoordinateGraph.WeightData
open Dilution
attribute [local instance] Variety.scalars

variable {k : Type u} [Field k] {T X : Variety k} {Z : Chart T}
  {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F} {𝔞 : G.Z.S.IdealSheafData} {B : Marks Z} {I : Finset T.F}
  (R : WeightData G B I 𝔞)

/-- The generated system on the principalization remembers the coefficients
in the original function field. -/
theorem free_system (hz : 0 ∉ I) :
    ∃ U : FreeSystem R.R.M, U.D = -R.L ∧
      ∀ s ∈ U.V, ∃ f ∈ spanOf T I, R.R.c.pull (Z.ι f) = s := by
  let b := Z.ι.trans R.R.c.pull
  have hb (x : k) : b (algebraMap k T.F x) = algebraMap k R.R.M.F x := by
    exact (congrArg R.R.c.pull (Z.const x)).trans (R.R.c.pull_constants x)
  let e := (AlgEquiv.ofCommutes b hb).toLinearMap
  let V := Submodule.span k (I : Set T.F)
  have hfin : Module.Finite k V := Module.Finite.span_of_finite k I.finite_toSet
  have hcar : Cartier (-R.L) := by
    apply R.R.reg.integralCartier
    intro P
    obtain ⟨f,hf,U,hU,_,he⟩ := R.fixed.free P.val
    exact ⟨-ord P (b f), by simp only [Finsupp.neg_apply,he P hU,Int.cast_neg]; try rfl⟩
  refine ⟨⟨-R.L,hcar,V.map e,Module.Finite.map _ _,?_,?_⟩,rfl,?_⟩
  · intro s hs
    apply Session1.section_span_mem R.R.reg.normal
    change s ∈ (Submodule.span k (I : Set T.F)).map e at hs
    rw [Submodule.map_span] at hs
    refine Submodule.span_mono ?_ hs
    rintro _ ⟨f,hf,rfl⟩
    have hf0 : f ≠ 0 := fun h => hz (h ▸ hf)
    apply (unroundedSectionTest (-R.L) ⊤ 1 (b f) ((map_ne_zero b).mpr hf0)).mpr
    intro P _
    have hfin : {x | ∃ g ∈ I, g ≠ 0 ∧ x = R.weight P g}.Finite := by
      refine (I.finite_toSet.image (R.weight P)).subset ?_
      rintro _ ⟨g,hg,_,rfl⟩
      exact ⟨g,hg,rfl⟩
    have hle : idealOrder I (R.weight P) ≤ R.weight P f :=
      csInf_le hfin.bddBelow ⟨f,hf,hf0,rfl⟩
    simpa only [Finsupp.neg_apply,Nat.cast_one,one_mul,← sub_eq_add_neg,
      sub_nonneg,R.order] using! hle
  · intro x
    obtain ⟨f,hf,U,hU,h0,he⟩ := R.fixed.free x
    refine ⟨e f,Submodule.mem_map_of_mem (Submodule.subset_span hf),h0,U,hU,fun P hP => ?_⟩
    rw [Finsupp.neg_apply,he P hP,Nat.cast_one,one_mul]
    exact add_neg_cancel _
  · rintro _ ⟨f,hf,rfl⟩
    obtain ⟨u,_,hu⟩ := Submodule.mem_span_finset.mp hf
    exact ⟨f,⟨u,by simpa only [scalar,← Algebra.smul_def] using hu.symm⟩,rfl⟩

private theorem snc_truncate {D G : Divisor X} {x : X.S}
    (h : SNCAt D x) (hG : ∀ P, G P ≠ 0 → D P ≠ 0) : SNCAt G x := by
  obtain ⟨hx,n,t,hd,hs,j,hj,he⟩ := h
  let e : {P : Prime X // G P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} := fun P => ⟨_,hG _ P.property.1,P.property.2⟩
  exact ⟨hx,n,t,hd,hs,j ∘ e,hj.comp (fun _ _ h => Subtype.ext (congrArg (fun p : {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} => p.val) h)),
    fun P => he (e P)⟩

private theorem reduced_crepant {G : Divisor X} (hs : ∀ x, SNCAt G x) (hle : ∀ P, G P ≤ 1) :
    ∃ R, Dilution.ReducedSNC R ∧ G ≤ R := by
  let R : Divisor X := ∑ P ∈ G.support, P.divisor
  have hr (P : Prime X) : R P = if P ∈ G.support then 1 else 0 := by
    simp [R, Prime.divisor, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ⟨R,⟨fun P => by rw [hr]; split <;> simp,fun x => snc_truncate (hs x) ?_⟩,?_⟩
  · intro P h
    by_contra hn
    exact h (by simp [hr,hn])
  · intro P
    rw [hr]
    split
    · exact hle _
    · rename_i h
      exact (Finsupp.notMem_support_iff.mp h).le

/-- At the midpoint of the doubled average the resulting dlt boundary
has the original floor. Every member of the average realizes the minimum
order on each such prime. -/
theorem representatives [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K Ω : Divisor R.R.M} (hd : Dlt K Ω) (hs : ∀ x, SNCAt Ω x)
    (hz : 0 ∉ I) {t : ℚ} (ht : 0 < t) :
    ∃ (n : ℕ) (g : Fin n → T.F) (A : Fin n → Divisor R.R.M), 0 < n ∧
      (∀ i, g i ∈ spanOf T I ∧ 0 ≤ A i ∧ Principal (A i + R.L) (R.R.c.pull (Z.ι (g i)))) ∧
      (∀ P : Prime R.R.M, Ω P = 1 → ∀ i, R.weight P (g i) = idealOrder I (R.weight P)) ∧
      let H := ((t:ℝ)/n) • ∑ i, A i
      Dlt K (Ω+H) ∧ RationalDiv H ∧ (∀ P, (Ω+H) P = 1 ↔ Ω P = 1) ∧
      QLinEq H ((t:ℝ) • (-R.L)) := by
  obtain ⟨U,hU,hpre⟩ := R.free_system hz
  obtain ⟨J,hJ,hΩ⟩ := reduced_crepant hs hd.1.2.bound
  have hsm : Smooth R.R.M.toSpec := by
    have := R.R.M.locallyFiniteType
    exact smooth_of_isRegular_over_perfectField R.R.M.toSpec
      ((isRegular_iff_regular_stalks R.R.M.S).mpr ⟨inferInstance,R.R.reg⟩)
  obtain ⟨d,hdim,-⟩ := hd.1.2.1.2.1
  obtain ⟨b,hb,havg⟩ := simultaneousAverage hp hsm hdim K J hd.1.2.1.2.1 hJ
    (fun _ : Fin 1 => U)
  obtain ⟨r,n,hr,hbr,he⟩ := averageMultiplicities 1 b one_pos hb (2*t) (by positivity)
  have he' : (r:ℝ)*(2*t) = n := by simpa using he
  have hn : 0 < n := by
    have h : 0 < (n:ℝ) := he' ▸ (by positivity : 0 < (r:ℝ)*(2*t))
    exact_mod_cast h
  obtain ⟨E,hE,-,-,hbound⟩ := havg (fun _ => n)
  let A := E 0
  let S := ∑ i, A i
  let H := (r:ℝ)⁻¹ • S
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => (hE 0 i).1
  have hH : 0 ≤ H := smul_nonneg (by positivity) hS
  have hchoose (i : Fin n) : ∃ f ∈ spanOf T I,
      Principal (A i + R.L) (R.R.c.pull (Z.ι f)) := by
    obtain ⟨s,hs,hpr⟩ := (hE 0 i).2
    obtain ⟨f,hf,hfs⟩ := hpre s hs
    rw [hU,sub_neg_eq_add] at hpr
    exact ⟨f,hf,hfs.symm ▸ hpr⟩
  choose g hg hg' using hchoose
  obtain ⟨hQ,hlin⟩ := averagePrincipal U.D (-R.L) U.cartier 1 (by simpa using hU)
    n r hr (2*t) he A (fun i => by obtain ⟨s,_,h⟩ := (hE 0 i).2; exact ⟨s,h⟩)
  have hqc : QCartier H := by
    refine ⟨r,hr,?_⟩
    have ehr : r • H = S := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact smul_inv_smul₀ (by positivity : (r:ℝ) ≠ 0) S
    rw [ehr]
    apply R.R.reg.integralCartier
    intro P
    obtain ⟨f,_,U,hU,_,he⟩ := R.fixed.free P.val
    refine ⟨∑ i, (ord P (R.R.c.pull (Z.ι (g i))) - ord P (R.R.c.pull (Z.ι f))),?_⟩
    rw [Int.cast_sum]
    simp only [S,Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (hg' i).2 P
    rw [Finsupp.add_apply,he P hU] at h
    rw [Int.cast_sub]
    exact eq_sub_of_add_eq h
  have hJ0 : 0 ≤ J := hd.1.1.trans hΩ
  have hlc : LC K (Ω+H) := by
    refine ⟨add_nonneg hd.1.1 hH,?_⟩
    refine (perturbByBound K Ω J S hd.1.2 hΩ hJ0 hS R.R.reg.realCartier b r hb hbr ?_).2.1
    intro Y hy a P δ v hδ hv
    exact hbound Y hy a P δ v hδ (by simpa only [Fin.sum_univ_one] using hv)
  obtain ⟨hdlt,_,hfloor⟩ := interpolate K Ω H hd hH (R.R.reg.realCartier _)
    hlc (.inl hqc) (1/2) (by norm_num) (by norm_num)
  have hratio : ((t:ℝ)/n) • S = (1/2:ℝ) • H := by
    dsimp only [H]
    rw [smul_smul]
    congr 1
    apply (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    rw [← he']
    field_simp
  refine ⟨n,g,A,hn,fun i => ⟨hg i,(hE 0 i).1,hg' i⟩,?_,?_⟩
  · intro P hP i
    have h := hlc.2.bound P
    change (Ω + (r:ℝ)⁻¹ • S) P ≤ 1 at h
    rw [Finsupp.add_apply,hP,Finsupp.smul_apply,smul_eq_mul] at h
    have hsum : S P ≤ 0 := nonpos_of_mul_nonpos_right
      (by linarith only [h] : (r:ℝ)⁻¹ * S P ≤ 0) (by positivity)
    have hi : A i P = 0 := by
      simp only [S,Finsupp.finsetSum_apply] at hsum
      exact le_antisymm ((Finset.single_le_sum (f := fun j => A j P)
        (fun j _ => (hE 0 j).1 P) (Finset.mem_univ i)).trans hsum) ((hE 0 i).1 P)
    have hi' := (hg' i).2 P
    rw [Finsupp.add_apply,hi,zero_add,R.order] at hi'
    exact hi'.symm
  · dsimp only
    rw [hratio]
    refine ⟨hdlt,?_,hfloor,2*r,by positivity,?_⟩
    · intro P
      obtain ⟨q,hq⟩ := hQ P
      refine ⟨(1/2)*q,?_⟩
      rw [Finsupp.smul_apply,smul_eq_mul]
      change (1/2:ℝ) * H P = _
      rw [show H P = q from hq]
      push_cast
      rfl
    · have hleft : (2*r) • ((1/2:ℝ) • H) = r • H := by
        rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
        push_cast
        congr 1
        ring
      have hright : (2*r) • ((t:ℝ) • (-R.L)) = r • (((2*t:ℚ):ℝ) • (-R.L)) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul]
        push_cast
        congr 1
        ring
      rw [hleft,hright]
      exact hlin

end BCHM.Graphs.CoordinateGraph.WeightData
end
