module

public import BCHM.Types.Systems
import BCHM.Session1.SystemsOrders
import BCHM.Session1.BBDegree
import BCHM.Numerical
import BCHM.Session3.ValRegular
import BCHM.Session4.StageCurve
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Integral Weil degrees on a rationally factorial projective variety.
Push the integral numerical Cartier lattice from a regular model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded
open Session1

variable {k : Type u} [Field k] {X Z W : Variety k} {π : X.S ⟶ Z.S}

theorem integralPrime (P : Prime X) : IntegralDiv P.divisor := by
  intro Q
  by_cases e : P = Q
  · exact ⟨1, by simp [Prime.divisor,e]⟩
  · exact ⟨0, by simp [Prime.divisor,e]⟩

theorem integralCanonical {K : Divisor X} (hk : IsCanonical K) : IntegralDiv K := by
  obtain ⟨_,_,_,_,h⟩ := hk
  intro P
  obtain ⟨z,hz,_⟩ := h P
  exact ⟨z,hz⟩

theorem integralNegative {D : Divisor X} (h : IntegralDiv D) : IntegralDiv (-D) := by
  intro P
  obtain ⟨z,hz⟩ := h P
  exact ⟨-z, by simp [hz]⟩

private theorem normalizeDegrees (w : Divisor X →ₗ[ℝ] ℝ)
    (h : ∀ D, IntegralDiv D → ∃ z : ℤ, w D = z)
    {A : Divisor X} (hA : IntegralDiv A) (hp : 0 < w A) :
    ∃ c : ℝ, 0 < c ∧ (∀ D, IntegralDiv D → ∃ z : ℤ, c * w D = z) ∧
      ∃ D, IntegralDiv D ∧ c * w D = 1 := by
  let H : AddSubgroup ℤ :=
    { carrier := {z | ∃ D, IntegralDiv D ∧ w D = z}
      zero_mem' := ⟨0, fun _ => ⟨0,by simp⟩, by simp⟩
      add_mem' := by
        rintro a b ⟨D,hD,hd⟩ ⟨E,hE,he⟩
        refine ⟨D+E,fun P => ?_,by rw [map_add,hd,he,Int.cast_add]⟩
        obtain ⟨r,hr⟩ := hD P
        obtain ⟨s,hs⟩ := hE P
        exact ⟨r+s, by simp [hr,hs]⟩
      neg_mem' := by
        rintro z ⟨D,hD,hd⟩
        exact ⟨-D, integralNegative hD, by rw [map_neg,hd,Int.cast_neg]⟩ }
  obtain ⟨a,ha⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one H
  rw [zsmul_eq_mul,mul_one,← Int.zmultiples_natAbs] at ha
  have hdiv (z : ℤ) (hz : z ∈ H) : (a.natAbs : ℤ) ∣ z := Int.mem_zmultiples_iff.mp (ha.symm ▸ hz)
  have hap : 0 < (a.natAbs : ℝ) := by
    obtain ⟨z,hz⟩ := h A hA
    obtain ⟨r,hr⟩ := hdiv z ⟨A,hA,hz⟩
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by simp [hz, hr, h0] at hp)
  refine ⟨(a.natAbs : ℝ)⁻¹, inv_pos.mpr hap, fun D hd => ?_, ?_⟩
  · obtain ⟨z,hz⟩ := h D hd
    obtain ⟨r,hr⟩ := hdiv z ⟨D,hd,hz⟩
    exact ⟨r, by rw [hz,hr,Int.cast_mul,Int.cast_natCast,inv_mul_cancel_left₀ hap.ne']⟩
  · have hmem : (a.natAbs : ℤ) ∈ H := by rw [← ha, Int.mem_zmultiples_iff]; exact dvd_refl _
    obtain ⟨D,hD,e⟩ := hmem
    exact ⟨D,hD, by rw [e, Int.cast_natCast, inv_mul_cancel₀ hap.ne']⟩

private theorem integralLift (a : Modification W X) (hx : IsNormal X.S) {D : Divisor X}
    (hd : IntegralDiv D) : ∃ G, IntegralDiv G ∧ PushesTo a G D := by
  choose f hf using fun P => (a.primeOver hx P).exists
  let e : Prime X ↪ Prime W :=
    ⟨f,fun P Q he => Subtype.ext ((hf P).symm.trans
      ((congrArg (fun J : Prime W => a.f J.val) he).trans (hf Q)))⟩
  refine ⟨D.embDomain e, fun Q => ?_, fun P Q hQ => ?_⟩
  · by_cases h : Q ∈ Set.range e
    · obtain ⟨P,rfl⟩ := h
      rw [Finsupp.embDomain_apply_self]
      exact hd P
    exact ⟨0,by rw [Finsupp.embDomain_of_notMem_range e D Q h, Int.cast_zero]⟩
  rw [show Q = e P from (a.primeOver hx P).unique hQ (hf P), Finsupp.embDomain_apply_self]

private theorem pushDegree [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hf : QFactorial X) (C : Curve X) (hv : C.Vertical π)
    (a : Modification W X) (hw : IsNormal W.S) {D E : Divisor X} {G H : Divisor W}
    (hg : PushesTo a G D) (hh : PushesTo a H E) (he : NumEq (a.f ≫ π) G H) :
    degree C D = degree C E := by
  let φ : BirationalContraction (a.f ≫ π) :=
    ⟨X,hx,π,hπ,W,hw,.identity W,a,Category.id_comp _,fun P _ => P.property⟩
  apply degree_eq hx (realCartierOfFactorial hf _) (realCartierOfFactorial hf _) _ hv
  refine numerical_transform (a.f ≫ π) hw (φ := φ) hf ?_ ?_ he
  · intro Q P R hP hR
    rw [← show Q = P from Subtype.ext hP]
    exact (hg R Q hR).symm
  · intro Q P R hP hR
    rw [← show Q = P from Subtype.ext hP]
    exact (hh R Q hR).symm

set_option maxHeartbeats 900000 in
private theorem integralDegreeScale [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hπ : ProjectiveOver π) (hf : QFactorial X)
    (C : Curve X) (hv : C.Vertical π) :
    ∃ M : ℝ, 0 < M ∧ ∀ D, IntegralDiv D → ∃ z : ℤ, M * degree C D = z := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Y,a,_,hr,_⟩ := initialResolution
    (RingHom.Finite.of_surjective _ (surjective_frobenius k p)) hx
  have hy : Graphs.Regular Y := hr
  have hρ : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
      by rw [Category.assoc,hπ.2,a.projective.2]⟩
  obtain ⟨b⟩ := numericalLattice _ hρ hy.normal
  obtain ⟨m,hm,hlat⟩ := b.lattice
  choose J hJ using fun i => (pushforwardUnique a hx hy.normal (b.basis i)).exists
  have hji (i) : IntegralDiv (J i) := by
    intro P
    obtain ⟨Q,hQ⟩ := (a.primeOver hx P).exists
    rw [← hJ i P Q hQ]
    exact coeff_integer (b.cartier i) Q
  choose n hn hc using fun i => hf (J i) (hji i)
  let N := ∏ i, n i
  have hN : 0 < N := Finset.prod_pos (fun i _ => hn i)
  have hi (i) : ∃ z : ℤ, (N : ℝ) * degree C (J i) = z := by
    obtain ⟨z,hz⟩ := integralDegree hx C _ (hc i)
    rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul hx C (realCartierOfFactorial hf _)] at hz
    obtain ⟨q,hq⟩ : n i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(q : ℤ)*z, ?_⟩
    rw [hq,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← hz]
    ring
  choose z hz using hi
  refine ⟨(m : ℝ) * N, by positivity, fun D hd => ?_⟩
  obtain ⟨G,hg,hG⟩ := integralLift a hx hd
  let E := ∑ i, b.coord G i • J i
  have hp' : PushesTo a (∑ i, b.coord G i • b.basis i) E := by
    intro P Q hQ
    unfold E
    simp only [Finset.sum_apply', Finsupp.smul_apply, hJ _ P Q hQ]
  have he := pushDegree hx hπ hf C hv a hy.normal hG hp' (b.expression G (hy.realCartier G))
  choose r hrr using hlat G (hy.integralCartier G hg)
  refine ⟨∑ i, r i*z i, ?_⟩
  rw [he]
  unfold E
  rw [degree_sum hx C _ _ (fun i => realCartierOfFactorial hf _),
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [degree_smul hx C (realCartierOfFactorial hf _),Int.cast_mul,← hrr,← hz]
  ring

private def curveLinear [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X) (C : Curve X) :
    Divisor X →ₗ[ℝ] ℝ where
  toFun := degree C
  map_add' D E := by
    simpa using linearDegree hx C D E 1 (realCartierOfFactorial hf D) (realCartierOfFactorial hf E)
  map_smul' s D := degree_smul hx C (realCartierOfFactorial hf _) _

private theorem ampleOnCurve [IsAlgClosed k] (hx : IsNormal X.S)
    (C : Curve X) (hv : C.Vertical π) {A : Divisor X} (ha : Ample π A) :
    0 < degree C A := by
  obtain ⟨n,r,M,h,he⟩ := ha
  rw [he,degree_sum hx C _ _ (fun i => realSmul (realCartier (h i).2.1) _)]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [degree_smul hx C (realCartier (h i).2.1)]
  obtain ⟨G,hg⟩ := restrictCartier_exists hx C.f (h i).2.1
  refine mul_pos (h i).1 ?_
  rw [(degreeRestriction C _ (realCartier (h i).2.1) hx).2 G
    ⟨1, fun _ => 1, fun _ => M i, fun _ => G, fun _ => hg, by simp, by simp⟩]
  exact ampleCurveTotal hx (h i).2 hv hg

private theorem primeCurve [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X)
    (hp : IsHProjective X.toSpec) (P : Prime X) :
    ∃ C : Curve X, 0 < degree C P.divisor := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have hdim : 0 < topologicalKrullDim X.S := by
    have h := Order.coheight_le_krullDim P.val
    rw [P.property,← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S))] at h
    exact lt_of_lt_of_le (by norm_num) h
  let U : X.S.Opens := ⟨P.locusᶜ,isClosed_closure.isOpen_compl⟩
  have hu : genericPoint X.S ∈ U := by
    intro h
    have e : P.val = genericPoint X.S := ((specializes_iff_mem_closure.mpr h).antisymm
      (genericPoint_specializes _)).eq
    have hc := P.property
    rw [e,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hc
    exact zero_ne_one hc
  obtain ⟨x,hxP,hxc⟩ := (show IsClosed P.locus from isClosed_closure).exists_closed_singleton
    ⟨P.val,subset_closure (Set.mem_singleton _)⟩
  obtain ⟨T,f,hn,hd,hf',ho,_,⟨y,hy⟩,_,⟨z,rfl⟩,hz⟩ :=
    BPF.exists_normal_projective_curve_meets X.toSpec hp x hxc hdim U ⟨_,hu⟩
  have hy' : f y ∉ U := hy.symm ▸ (show x ∉ U from fun e => e hxP)
  let C : Curve X := ⟨T,hn,hd,hf',f,ho,y,z,fun e => hy' (e.symm ▸ hz)⟩
  have hη : f (genericPoint T.S) ∈ U := (genericPoint_specializes z).mem_open
    (f ⁻¹ᵁ U).isOpen hz
  have hlt : y < genericPoint T.S := by
    refine ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes y),fun h => ?_⟩
    exact hy' ((Scheme.le_iff_specializes.mp h).mem_open (f ⁻¹ᵁ U).isOpen hη)
  have hle : (Order.coheight y : WithBot ℕ∞) ≤ 1 := by
    rw [← hd,topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  let Q : Prime C.T := ⟨y, le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩
  obtain ⟨m,hm,hc⟩ := hf _ (integralPrime P)
  let D := m • P.divisor
  have hs : IsSection D ⊤ 1 1 := by
    rw [unroundedSectionTest _ _ _ _ one_ne_zero]
    intro R _
    simp [D,Prime.divisor,Finsupp.single_apply,ord]
    split <;> simp
  have hg : GeneratesAt D 1 1 (C.f (genericPoint C.T.S)) := by
    refine ⟨one_ne_zero,U,hη,fun R hR => ?_⟩
    have hne : P ≠ R := by
      rintro rfl
      exact hR (subset_closure (Set.mem_singleton _))
    simp [D,Prime.divisor,hne,ord]
  have hg' : ¬ GeneratesAt D 1 1 (C.f Q.val) := by
    rintro ⟨_,V,hV,h⟩
    have hxV : x ∈ V := hy ▸ (show f y ∈ V from hV)
    have hP := h P ((specializes_iff_mem_closure.mpr hxP).mem_open V.isOpen hxV)
    simp [D,Prime.divisor,ord,hm.ne'] at hP
  obtain ⟨G,hG⟩ := restrictCartier_exists hx C.f hc
  obtain ⟨w,L,hL,hpos⟩ := pulledSection hx hG (fun _ => trivial) one_ne_zero hs hg
  have hq := (hpos Q).2 hg'
  have he : 0 < total C.T (L+G) := by
    exact Finset.sum_pos' (fun i _ => (hpos i).1) ⟨Q,Finsupp.mem_support_iff.mpr hq.ne',hq⟩
  rw [map_add, degree_principal C hL, zero_add] at he
  have hh : 0 < degree C D := by
    rw [(degreeRestriction C _ (realCartier hc) hx).2 G
      ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => hG,by simp [D],by simp⟩]
    exact he
  unfold D at hh
  rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul hx C (realCartierOfFactorial hf _)] at hh
  exact ⟨C,pos_of_mul_pos_right hh (Nat.cast_nonneg m)⟩

set_option maxHeartbeats 800000 in
theorem primitiveLogFano [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K : Divisor X} (hiso : IsIso Z.toSpec) (hπ : Contraction π)
    (hrank : RankOne π) (hf : QFactorial X) (ha : Ample π (-K))
    (hx : IsNormal X.S) (hk : IsCanonical K) :
    ∃ w, PrimitiveDegree π w ∧ ∀ P : Prime X, 0 < w P.divisor := by
  obtain ⟨H,hH,hH',hr⟩ := hrank
  have hv (C : Curve X) : C.Vertical π :=
    fun _ _ => Z.toSpec.homeomorph.injective (Subsingleton.elim _ _)
  obtain ⟨C,hC⟩ : ∃ C : Curve X, degree C H ≠ 0 := by
    by_contra! h
    exact hH' ⟨by simpa using hH,fun C _ => by simpa using h C⟩
  have hdeg (D : Divisor X) : ∃ t : ℝ, ∀ E : Curve X, degree E D = t * degree E H := by
    obtain ⟨t,ht⟩ := hr D (realCartierOfFactorial hf D)
    exact ⟨t,fun E => (degree_eq hx (realCartierOfFactorial hf _)
      (realSmul hH t) ht (hv E)).trans (degree_smul hx E hH t)⟩
  have hpos := ampleOnCurve hx C (hv C) ha
  obtain ⟨m,hm,he⟩ := integralDegreeScale hp hx hπ.1 hf C (hv C)
  let u := m • curveLinear hx hf C
  obtain ⟨c,hc,hi,hj⟩ := normalizeDegrees u he
    (integralNegative (integralCanonical hk)) (mul_pos hm hpos)
  let w := c • u
  have hw (D) : w D = c * (m * degree C D) := rfl
  have hwpos (D) : 0 < degree C D → 0 < w D := fun h => mul_pos hc (mul_pos hm h)
  refine ⟨w,⟨hi,hj,fun D => ⟨?_,?_⟩,fun D hD => hwpos D (ampleOnCurve hx C (hv C) hD)⟩,
    fun P => hwpos P.divisor ?_⟩
  · intro h
    obtain ⟨t,ht⟩ := hdeg D
    rw [hw,ht] at h
    have ht0 := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')).resolve_left
      hm.ne')).resolve_right hC
    exact ⟨realCartierOfFactorial hf _,fun E _ => by rw [sub_zero,ht,ht0,zero_mul]⟩
  · intro h
    simp [hw,show degree C D = 0 by simpa using h.2 C (hv C)]
  have hproj : IsHProjective X.toSpec := by
    have : IsProper π := isProper_of_isProjectiveMorphism _ hπ.1.1
    exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
      ⟨X.quasiProjective,by rw [← hπ.1.2]; infer_instance⟩
  obtain ⟨E,hE⟩ := primeCurve hx hf hproj P
  obtain ⟨s,hs⟩ := hdeg (-K)
  obtain ⟨t,ht⟩ := hdeg P.divisor
  have e : degree E (-K) * degree C P.divisor = degree C (-K) * degree E P.divisor := by
    rw [hs,hs,ht,ht]
    ring
  exact pos_of_mul_pos_right (e.symm ▸ mul_pos hpos hE)
    (ampleOnCurve hx E (hv E) ha).le

theorem primitiveExists [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} {I : Set ℚ} (h : RankOneCompletion π K B I) :
    ∃ w, PrimitiveDegree π w ∧ ∀ P : Prime X, 0 < w P.divisor := by
  obtain ⟨hiso,hπ,hrank,hf,ha,hk,_⟩ := h
  exact primitiveLogFano hp hiso hπ hrank hf ha hk.1.1 hk.1.2.1

end BCHM.Bounded
end
