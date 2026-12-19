module

public import BCHM.Session1.BoundedApproximation
public import BCHM.Session1.BoundedMixed
public import BCHM.Session1.BoundedPlace
public import BCHM.Session1.BoundedResolveCharts
public import BCHM.Session1.BoundedTower
import BCHM.Divisors
import BCHM.Session1.BoundedDegree
import BCHM.Session1.BoundedEquations
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedHasse
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BoundedLoss
import BCHM.Session1.BoundedMoving
import BCHM.Session1.BoundedUltra
import BCHM.Session1.IntersectionOrder
import BCHM.Session1.Volume
import BCHM.Session2.DilutionRegular
import BCHM.Session2.TraceCoordinates
import BCHM.Session3.Frames
import BCHM.Session3.ParameterForms
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Marked degree of a prime on a bounded regular model -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Submodule Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open GrowthBound
variable {k : Type u} [Field k] {X T : Variety k} {n f : ℕ}
    {H : Divisor X} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

lemma prime_model (hd : topologicalKrullDim X.S = (f+1 : ℕ)) (Q : Prime X) :
    ∃ (T : Variety k) (g : T.S ⟶ X.S), IsClosedImmersion g ∧ g ≫ X.toSpec = T.toSpec ∧
      Set.range g = Q.locus ∧ g (genericPoint T.S) = Q.val ∧ topologicalKrullDim T.S = f := by
  have := X.locallyFiniteType
  let V := Closeds.closure ({Q.val} : Set X.S)
  let I := Scheme.IdealSheafData.vanishingIdeal V
  let j := I.subschemeι
  have he : Set.range j = closure ({Q.val} : Set X.S) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
      (he.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  have hi := Resolution.finiteProjective (X := X) j
  let Z : Variety k := ⟨I.subscheme,j ≫ X.toSpec,Resolution.quasiProjective_comp (X := X) j hi⟩
  have hη : j (genericPoint Z.S) = Q.val := by
    obtain ⟨z,hz⟩ := he.ge (subset_closure (Set.mem_singleton Q.val))
    have h₁ : Q.val ⤳ j (genericPoint Z.S) :=
      specializes_iff_mem_closure.mpr (he.le ⟨_,rfl⟩)
    have h₂ := (genericPoint_specializes z).map j.continuous
    rw [hz] at h₂
    exact (h₂.antisymm h₁).eq
  refine ⟨Z,j,inferInstance,rfl,he,hη,?_⟩
  refine (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq.trans ?_
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec Q.val,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec Q.val,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec Q.val,
    ringKrullDim_stalk_eq_coheight,Q.property] at hd
  generalize topologicalKrullDim (closure ({Q.val} : Set X.S)) = b at hd ⊢
  obtain _ | b := b
  · change (⊥:WithBot ℕ∞) = (((f+1:ℕ) : ℕ∞) : WithBot ℕ∞) at hd
    exact (WithBot.bot_ne_coe hd).elim


  change (b:WithBot ℕ∞) + _ = _ at hd
  have h' : b + 1 = (f:ℕ∞)+1 := by
    apply WithBot.coe_eq_coe.mp
    simpa only [WithBot.coe_add,WithBot.coe_one,WithBot.coe_natCast,Nat.cast_add,Nat.cast_one] using hd
  have hb : b = f := le_antisymm ((ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp h'.le)
    ((ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp h'.ge)
  change (b:WithBot ℕ∞) = _
  rw [hb,WithBot.coe_natCast]









lemma restrict_products (g : T.S ⟶ X.S) (hg : g ≫ X.toSpec = T.toSpec)
    (y : X.S) (hy : g (genericPoint T.S) = y) (z : Fin n → X.S.presheaf.stalk y) :
    letI := residueScalar X y
    ∃ t : Fin n → T.F, (∀ i, RestrictsFunction g (stalkInclusion X y (z i)) (t i)) ∧
      ∀ m, finrank k (span k (products (Set.range t) m)) ≤
        finrank k ((MvPolynomial.restrictTotalDegree (Fin n) k m).map
          (MvPolynomial.aeval (R := k) (stalkResidue X y ∘ z)).toLinearMap) := by
  subst y
  let η := genericPoint T.S
  let y := g η
  letI := stalkScalar X y
  letI := residueScalar X y
  let R := X.S.presheaf.stalk y
  let ρ := (g.stalkMap η).hom
  have hker (x) (hx : x ∈ IsLocalRing.maximalIdeal R) : ρ x = 0 := by
    by_contra h
    exact hx ((isUnit_map_iff ρ x).mp (isUnit_iff_ne_zero.mpr h))
  let φ : X.S.residueField y →ₐ[k] T.F :=
    { Ideal.Quotient.lift _ ρ hker with commutes' := Resolve.scalar_restrict g hg }
  let t := ρ ∘ z
  refine ⟨t,fun i => ⟨z i,rfl,rfl⟩,fun m => ?_⟩
  let A := MvPolynomial.restrictTotalDegree (Fin n) k m
  let p := MvPolynomial.aeval (R := k) (stalkResidue X y ∘ z)
  let B := A.map p.toLinearMap
  have hle : span k (products (Set.range t) m) ≤ B.map φ.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    choose j hj using hw
    let u : Poly n k := ∏ i, MvPolynomial.X (j i)
    have hu : u ∈ A := by
      rw [show A = _ from rfl,MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp)
    refine ⟨_,Submodule.mem_map_of_mem hu,?_⟩
    change φ (p u) = _
    unfold u p
    rw [map_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [MvPolynomial.aeval_X];exact hj i
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

theorem mark_rank (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (he : Embedding H s) (P : Prime X) (i : Fin n) (hi : GeneratesAt H 1 (s i) P.val)
    (z : Fin n → X.S.presheaf.stalk P.val)
    (hz : ∀ j, stalkInclusion X P.val (z j) = s j / s i)
    (A : ℕ) (t : X.F) (ht : t ∈ complete (A • H + P.divisor) 1)
    (ht' : GeneratesAt (A • H + P.divisor) 1 t P.val)
    (M l b : ℕ) (hM : A+1 ≤ M)
    (hb : letI := residueScalar X P.val
      b ≤ finrank k ((MvPolynomial.restrictTotalDegree (Fin n) k (l*(M-(A+1)))).map
        (MvPolynomial.aeval (R := k) (stalkResidue X P.val ∘ z)).toLinearMap)) :
    hZero ((l*M) • H) + l * b ≤ hZero (l • (M • H + P.divisor)) := by
  letI := stalkScalar X P.val
  letI := residueScalar X P.val
  let α := stalkInclusion X P.val
  let ρ := stalkResidue X P.val
  let m := l * (M - (A+1))
  let D (j : ℕ) := (l*M) • H + j • P.divisor
  have aux (j : ℕ) (hj : j ≤ l) : hZero ((l*M) • H) + j*b ≤ hZero (D j) := by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      have hm : m + (j+1)*A ≤ l*M := by
        have hd : m + l*A + l = l*M := by
          unfold m
          rw [add_assoc,← Nat.mul_succ,← Nat.mul_add,
            Nat.sub_add_cancel hM]
        have := Nat.mul_le_mul_right A hj
        omega
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
      have hD : D (j+1) = (j+1) • (A • H + P.divisor) + a • H + m • H := by
        unfold D
        rw [ha,smul_add,← mul_smul,add_smul,add_smul]
        abel
      let w := t^(j+1) * (s i)^a * (s i)^m
      have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht'.1)
        (pow_ne_zero _ hi.1)) (pow_ne_zero _ hi.1)
      have hw' : (ord P w : ℝ) + D (j+1) P = 0 := by
        obtain ⟨h₀,U,hU,hu⟩ := hi
        obtain ⟨h₁,V,hV,hv⟩ := ht'
        have he₀ := hu P hU
        have he₁ := hv P hV
        rw [hD]
        unfold w ord
        rw [Scheme.ord_mul (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₀))
            (pow_ne_zero _ h₀), Scheme.ord_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₀),
          Scheme.ord_pow,Scheme.ord_pow,Scheme.ord_pow]
        simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,
          Int.cast_add,Int.cast_mul,Int.cast_natCast, Nat.cast_one,one_mul,ord] at he₀ he₁ ⊢
        linarith [congrArg (fun x : ℝ => (j+1 : ℕ) * x) he₁,
          congrArg (fun x : ℝ => (a : ℝ) * x) he₀,congrArg (fun x : ℝ => (m : ℝ) * x) he₀]
      have hsec (q : Poly n k) (hq : q.totalDegree ≤ m) :
          w * MvPolynomial.aeval (α ∘ z) q ∈ complete (D (j+1)) 1 := by
        unfold w
        rw [hD,mul_assoc]
        exact multiply (multiply (power ht _) (power (he.2.1 i).2 _))
          (bounded_eval hx he i _ (fun j => ⟨j,hz j⟩) m q hq)
      have : Module.Finite k (span k (complete (D (j+1)) 1)) :=
        finite_all hx hp he _
      have hr := residual_step hx P hw hw' z m hsec
      rw [show D (j+1) - P.divisor = D j by
        unfold D; rw [succ_nsmul,← add_assoc,add_sub_cancel_right]] at hr
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (Nat.add_le_add (ih (by omega)) hb).trans hr
  rw [smul_add,← mul_smul]
  exact aux l le_rfl

private theorem rank_scale (l a b j : ℕ) (hl : 0 < l) (h : a + l * j ≤ b) :
    ((f+1).factorial : ℝ) * a / (l:ℝ)^(f+1) +
      ((f+1 : ℕ):ℝ) * (f.factorial * j / (l:ℝ)^f) ≤
        ((f+1).factorial : ℝ) * b / (l:ℝ)^(f+1) := by
  have hb : (a:ℝ) + l * j ≤ b := by exact_mod_cast h
  have he : (0:ℝ) < l := by exact_mod_cast hl
  have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg ((f+1).factorial))
  rw [Nat.factorial_succ,Nat.cast_mul] at hh ⊢
  rw [pow_succ]
  field_simp
  exact hb

theorem prime_mark (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X (f+1)) (he : Embedding H s) (P : Prime X)
    {B : ℕ} (hle : I.value (Fin.cons P.divisor (fun _ => H)) ≤ B) :
    MarkedDegree H s P.locus B := by
  letI := stalkScalar X P.val
  letI := residueScalar X P.val
  obtain ⟨T,g,hi,hg,hmem,hη,hf⟩ := prime_model I.dimension P
  obtain ⟨i,hi⟩ := he.2.2.1 P.val
  obtain ⟨z,hz,_⟩ := chartGenerators he _ i hi
  obtain ⟨t,ht,hb⟩ := restrict_products g hg _ hη z
  obtain ⟨e,hdeg⟩ := Moving.exist_degree hf (Set.range t)
    (Module.Finite.span_of_finite k (Set.finite_range _))
  refine ⟨T,g,i,t,f,e,inferInstance,hg,hmem,hη.symm ▸ hi,fun j => ?_,hf,hdeg,le_trans ?_ hle⟩
  · rw [← hz]
    exact ht j
  have hc := Dilution.primeCartierOnRegular hx hr P
  obtain ⟨A,_,v,hv,_⟩ := (eventuallyEmbedded hx he hc).exists
  obtain ⟨j,hj⟩ := hv.2.2.1 P.val
  apply mixed_lower_shifted I (Dilution.realCartierOnRegular hx hr) H P.divisor e (A+1)
  filter_upwards [eventually_gt_atTop (A+1),eventuallyEmbedded hx he hc] with M hM hM'
  obtain ⟨_,_,hu,_⟩ := hM'
  have h₀ := Loss.growth_scale (I.normalized H he.1 (ample hp he)) M (by omega)
  have h₁ := I.normalized _ hu.1 (ample hp hu)
  have h₂ := Loss.growth_scale hdeg (M-(A+1)) (by omega)
  rw [Nat.cast_sub hM.le] at h₂
  rw [mul_assoc,mul_comm e]
  apply le_of_tendsto_of_tendsto ((show Tendsto _ atTop _ from h₀).add
    ((show Tendsto _ atTop _ from h₂).const_mul ((f+1 : ℕ) : ℝ))) h₁
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact rank_scale l _ _ _ hl (mark_rank hx hp he P i hi z hz A (v j) (hv.2.1 j).2 hj
    M l _ hM.le (hb _))

end BCHM.Bounded.Assembly
end

/-! # Degrees of the model and the supports we must resolve -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.HProjective Filter Module Submodule
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Bounded.Assembly
open Session1 GrowthBound
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {W : Variety k} {H E : Divisor W}
  {n f B : ℕ} {s : Fin n → W.F}

lemma complete_embedding (he : Embedding H s) : CanEmbed (complete H 1) H := by
  refine ⟨_,_,he,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (he.2.1 i).2

lemma geom_upper (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (f+1)) (he : EmbeddedDegree H s B) :
    mixedDeg I H H ≤ B := by
  obtain ⟨he,m,v,hd,hv,hv'⟩ := he
  have h : m = f+1 := by exact_mod_cast hd.symm.trans I.dimension
  subst m
  have hv'': I.value (fun _ => H) = v := by
    refine tendsto_nhds_unique (I.normalized H he.1 (ample hp he)) (hv.congr' ?_)
    filter_upwards [Moving.eventually_products hw he] with j hj

    rw [Loss.products_pow]
    have hs : span k ((Set.range s)^j) = span k (complete (j • H) 1) := by
      refine le_antisymm (span_mono (Loss.sections_pow ?_ j)) ?_
      · rintro _ ⟨i,rfl⟩
        exact (he.2.1 i).2
      rw [nsmul_complete]
      exact span_le.mpr hj
    rw [hs]
    rfl
  unfold mixedDeg
  rw [show Fin.cons H (fun _ : Fin f => H) = fun _ => H by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp,hv'']
  exact hv'

lemma prime_lower (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hr : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x))
    (I : IntersectionForm W (f+1)) (he : Embedding H s) (Q : Prime W) :
    1 ≤ mixedDeg I H Q.divisor := by
  obtain ⟨m,u,hu,hu',hm⟩ := primeCost hw hp hr I he Q
  refine le_trans ?_ hm
  suffices 0 < m by exact_mod_cast (show 1 ≤ m from this)
  by_contra! hn
  have h (P : Prime W) : Q.divisor P ≤ (ord P u:ℝ) := by
    have hh := (unroundedSectionTest _ _ _ _ hu).mp hu' P trivial
    rw [Nat.eq_zero_of_le_zero hn,zero_smul,zero_sub,Nat.cast_one,one_mul,
      Finsupp.neg_apply,← sub_eq_add_neg] at hh
    exact sub_nonneg.mp hh
  have hzero : u ∈ complete (0 : Divisor W) 1 := by
    apply (unroundedSectionTest _ _ _ _ hu).mpr
    intro P _
    have hq : (0:ℝ) ≤ Q.divisor P := by
      simp [Prime.divisor,Finsupp.single_apply];split <;> simp
    simpa using hq.trans (h P)
  let U := span k (complete (0 : Divisor W) 1)
  let T := shift k u hu
  have hU : U.map T.toLinearMap ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    apply subset_span
    change u*x ∈ complete (0:Divisor W) 1
    simpa only [zero_add] using multiply hzero (section_span_mem hw _ _ hx)
  have : Module.Finite k U := finite_all hw hp he 0
  have eq := Submodule.eq_of_le_of_finrank_eq hU (T.finrank_map_eq U)
  obtain ⟨v,hv,heq⟩ : (1:W.F) ∈ U.map T.toLinearMap := by
    rw [eq]
    exact subset_span (show 1 ∈ complete (0:Divisor W) 1 from Or.inr fun P _ => by simp [ord])
  change u*v = 1 at heq
  have hv' : v ≠ 0 := right_ne_zero_of_mul_eq_one heq
  have hh := member hw _ hv hv' Q
  have ho := h Q
  have hz := congrArg (fun z => (Scheme.ord z Q.val:ℝ)) heq

  rw [Scheme.ord_mul hu hv',Scheme.ord_one,Pi.zero_apply,Int.cast_add,Int.cast_zero] at hz
  rw [Prime.divisor,Finsupp.single_eq_same,ord] at ho
  rw [Finsupp.zero_apply,ord] at hh
  linarith

lemma degree_principal (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hr : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x))
    (I : IntersectionForm W (f+1)) (he : Embedding H s) {z : W.F} (hz : Principal E z) :
    mixedDeg I H E = 0 := by
  obtain ⟨g,_,hg⟩ := Cost.monotone_degree hw hp hr I H (complete_embedding he)
  obtain ⟨Z,π,hu,hπ,ha⟩ := ample hp he
  have hn : NefByPerturbation H :=
    ⟨realCartier he.1,fun A hA t ht =>
      ⟨Z,π,hu,hπ,add_ample ha (pos_ample (ample_at_point π hu hA) ht)⟩⟩
  have pos (D) (hD : LinEq D 0) : 0 ≤ g D := by
    have h := BCHM.Bounded.Comparison.mixed_nonnegative hw hp I
      (Fin.cons H (fun _ => H)) (by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i <;> simpa using hn)
      0 D 0 (Dilution.realCartierOnRegular hw hr _) le_rfl hD
    rw [Fin.update_cons_zero] at h
    rw [hg]; exact h
  have h := pos (-E) ⟨z⁻¹,inv_ne_zero hz.1,fun P => by simp [hz.2,ord,Scheme.ord_inv]⟩
  rw [map_neg,neg_nonneg] at h
  unfold mixedDeg
  rw [← hg]
  exact le_antisymm h (pos E ⟨z,by simpa⟩)

lemma support_budget (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hr : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x))
    (I : IntersectionForm W (f+1)) (he : Embedding H s)
    (A : Finset (Prime W)) (hE : 0 ≤ E)
    {ε C : ℝ} (hε : 0 < ε) (hA : ∀ P ∈ A, ε ≤ E P)
    (hC : mixedDeg I H E ≤ ε*C) :
    (A.card:ℝ) ≤ C ∧ ∀ P ∈ A, mixedDeg I H P.divisor ≤ C := by
  obtain ⟨g,hm,hg⟩ := Cost.monotone_degree hw hp hr I H (complete_embedding he)
  have hl (P : Prime W) : 1 ≤ g P.divisor := by rw [hg];exact prime_lower hw hp hr I he P
  have h : ε • (∑ P ∈ A, P.divisor) ≤ E := by
    intro P
    rw [Finsupp.smul_apply,Finset.sum_apply',smul_eq_mul]
    by_cases h : P ∈ A
    · rw [Finset.sum_eq_single_of_mem P h]
      · simpa [Prime.divisor] using hA P h
      intro Q _ hQ
      simp [Prime.divisor,hQ]
    rw [Finset.sum_eq_zero (fun Q hQ => by
      simp [Prime.divisor,show Q ≠ P from fun e => h (e ▸ hQ)]),mul_zero]
    exact hE P
  have h' := hm h
  rw [map_smul,smul_eq_mul,map_sum,hg E] at h'
  have hs := (mul_le_mul_iff_right₀ hε).mp (h'.trans hC)
  constructor
  · simpa using (Finset.sum_le_sum (s := A) (fun P _ => hl P)).trans hs
  intro P hP
  unfold mixedDeg
  rw [← hg]
  exact (Finset.single_le_sum (f := fun P => g P.divisor)
    (fun Q _ => zero_le_one.trans (hl Q)) hP).trans hs

end BCHM.Bounded.Assembly
end

/-! The discrepancy support on a second model is contained in the
inverse image of the first support together with the non-isomorphism locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BCHM.Comparison
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X : Variety k}
  [Algebra L X.F] {W Y : Variety L} {τ : X.F ≃ₐ[L] W.F} {σ : X.F ≃ₐ[L] Y.F}
  {M U : Divisor W} {N V : Divisor Y} {ε : ℝ} {d : ℕ}

lemma prime_image (a : Modification Y W) (E : Prime Y) {O : W.S.Opens}
    (ho : IsIso (a.f ∣_ O)) (he : a.f E.val ∈ O) : Order.coheight (a.f E.val) = 1 := by
  let y : (a.f ⁻¹ᵁ O).toScheme := ⟨E.val,he⟩
  change Order.coheight (a.f y.val) = 1
  rw [← morphismRestrict_base_coe a.f O y]
  calc
    _ = Order.coheight ((a.f ∣_ O) y) := coheight_eq_of_isOpenImmersion O.ι
    _ = Order.coheight y := coheight_eq_of_isOpenImmersion (a.f ∣_ O)
    _ = Order.coheight E.val := (coheight_eq_of_isOpenImmersion (x := y) (a.f ⁻¹ᵁ O).ι).symm
    _ = 1 := E.property



set_option maxHeartbeats 1200000 in
lemma compatible_frame (D : Frame X d) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (a : Modification Y W) (hσ : ∀ z, σ z = a.pull (τ z))
    (hn : AbsoluteFrame σ D.ω N) (hm : AbsoluteFrame τ D.ω M)
    (E : Prime Y) (he : Order.coheight (a.f E.val) = 1) : N E = M ⟨_,he⟩ := by
  let P : Prime W := ⟨_,he⟩
  have := a.stalkIsoOverPrime hw E P rfl
  have heq (z : X.F) : ord E (σ z) = ord P (τ z) := by
    rw [hσ,a.ord_pull hw hy E P rfl]
  have hg (b : W.S.presheaf.stalk P.val) :
      germ σ E.val (a.f.stalkMap E.val b) = germ τ P.val b := by
    apply σ.injective
    rw [hσ (germ τ _ _)]
    exact (σ.apply_symm_apply _).trans ((a.pull_stalk E.val b).trans
      (congrArg a.pull (τ.apply_symm_apply _).symm))
  obtain ⟨x,hx,hx'⟩ := hn E
  obtain ⟨z,hz,hz'⟩ := hm P
  change N E = M P
  rw [hx',hz']
  apply Int.cast_inj.mpr
  apply le_antisymm
  · rw [heq]
    obtain ⟨_,w,_,_,_,hx⟩ := hx
    apply hz.le D.nz P _ _ hx
    intro i
    obtain ⟨b,hb⟩ := (ConcreteCategory.bijective_of_isIso (a.f.stalkMap E.val)).2 (w i)
    exact ⟨b,(hg b).symm.trans (congrArg (germ σ E.val) hb)⟩
  rw [← heq]
  obtain ⟨_,w,_,_,_,hz⟩ := hz
  exact hx.le D.nz E _ (fun i => ⟨_,hg (w i)⟩) hz

lemma compatible_display {K : Divisor X} (h : Fano K d ε)
    (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (a : Modification Y W) (hσ : ∀ z, σ z = a.pull (τ z))
    (hu : ∀ P, Displays τ K P (U P)) (hv : ∀ E, Displays σ K E (V E))
    (E : Prime Y) (he : Order.coheight (a.f E.val) = 1) : V E = U ⟨_,he⟩ := by
  let P : Prime W := ⟨_,he⟩
  have heq (z : X.F) : ord E (σ z) = ord P (τ z) := by rw [hσ,a.ord_pull hw hy E P rfl]
  obtain ⟨m,hm,hf⟩ := free_Fano h
  have hk := h.2.2.2.2.1
  obtain ⟨x,hx,hx',he₁⟩ := (hu P).attained h.1 hk hw hf
  obtain ⟨y,hy₁,hy₂,he₂⟩ := (hv E).attained h.1 hk hy hf
  change V E = U P
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by positivity)
  apply le_antisymm
  · rw [← he₁,← heq]
    exact (hv E).section h.1 hk hy _ _ hx hx'
  rw [← he₂,heq]
  exact (hu P).section h.1 hk hw _ _ hy₁ hy₂

lemma transfer_support (D : Frame X d) (h : Fano D.K d ε)
    (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (a : Modification Y W) (hσ : ∀ z, σ z = a.pull (τ z))
    (hn : AbsoluteFrame σ D.ω N) (hm : AbsoluteFrame τ D.ω M)
    (hu : ∀ P, Displays τ D.K P (U P)) (hv : ∀ E, Displays σ D.K E (V E))
    {O : W.S.Opens} (ho : IsIso (a.f ∣_ O)) {E : Prime Y}
    (he : a.f E.val ∈ O) (hh : a.f E.val ∉ support (U-M)) :
    (V-N) E = 0 := by
  have hP := prime_image a E ho he
  let P : Prime W := ⟨_,hP⟩
  have hp : (U-M) P = 0 := not_ne_iff.mp fun h => hh
    (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩)
  rw [Finsupp.sub_apply,compatible_display h hw hy a hσ hu hv E hP,
    compatible_frame D hw hy a hσ hn hm E hP]
  exact hp

end BCHM.Bounded.Assembly
end

/-! # Uniform degree bound for the absolute canonical divisor -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BCHM.Comparison
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] [IsAlgClosed k] {X : Variety k}
  [Algebra k L] [Algebra L X.F] [IsScalarTower k L X.F] [Algebra.EssFiniteType k L]
  {W : Variety L} {H : Divisor W} {p d b n B f : ℕ} {s : Fin n → W.F}

def orderCost (p d B : ℕ) (hp : p.Prime) : ℕ :=
  let r := (EquationsBound.all_charts.{u} B).choose + 1
  Finset.univ.sup (fun i : Fin (d+1) × Fin (B+1) =>
    cost.{u} p i.1.val i.2.val d r hp)

set_option maxHeartbeats 1200000 in
theorem frame_cost [CharP k p] [CharP L p] (hp : p.Prime) (D : Frame X d)
    (hb : b ≤ d) (hl : pRankBound L p b)
    (τ : X.F ≃ₐ[L] W.F) (hW : IsHProjective W.toSpec)
    (hw : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x))
    (I : IntersectionForm W (f+1)) (hn : n ≤ B) (he : EmbeddedDegree H s B) :
    ∃ M : Divisor W, AbsoluteFrame τ D.ω M ∧ Cartier M ∧
      mixedDeg I H M ≤ ((d*orderCost.{u} p d B hp*B:ℕ):ℝ) := by
  have hx := Pairing.normal hw
  obtain ⟨hfin,hd⟩ := X.differentialDimension
  have hd' : Module.finrank X.F Ω[X.F⁄k] = d := by exact_mod_cast hd.symm.trans D.dim
  let r := (EquationsBound.all_charts.{u} B).choose
  obtain ⟨i,_⟩ := he.1.2.2.1 (genericPoint W.S)
  let x (j : Fin n) := s j/s i
  have h : Equations (RingHom.ker (MvPolynomial.aeval (R := L)
      (fun j => τ.symm (s j/s i))).toRingHom) (r+1) := by
    have hh : RingHom.ker (MvPolynomial.aeval (R := L) (fun j => τ.symm (s j/s i))).toRingHom =
        RingHom.ker (MvPolynomial.aeval (R := L) x).toRingHom := by
      ext a
      rw [RingHom.mem_ker,RingHom.mem_ker]
      change MvPolynomial.aeval (fun j => τ.symm (x j)) a = 0 ↔ MvPolynomial.aeval x a = 0
      rw [← coordinate_map,map_eq_zero_iff _ τ.symm.injective]
    rw [hh]
    obtain ⟨v,hv,hv'⟩ := (EquationsBound.all_charts.{u} B).choose_spec L W n H s hn he i
    change RingHom.ker (MvPolynomial.aeval (R := L) x).toRingHom = _ at hv'
    rw [hv']
    exact Ultra.pad v (fun j => (hv j).trans (Nat.le_succ _)) (Nat.le_succ _)
  obtain ⟨C⟩ := denominator hp hl hd' τ hx he.1 i (Nat.succ_pos r) h
  have := X.genericDimension.1
  have hd'' : (Cardinal.toENat (Algebra.trdeg k X.F) : WithBot ℕ∞) = d := by
    rw [← D.dim,X.genericDimension.2,Cardinal.toENat_eq_natCast.mpr
      (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)).symm]
    rfl
  obtain ⟨M,hm,hc,G,J,⟨_,hg⟩,hj,hle⟩ := C.divisor hp hx he.1 hd'' hw D.nz
  refine ⟨M,hm,hc,?_⟩
  obtain ⟨g,mono,hg'⟩ := Cost.monotone_degree hx hW hw I H (complete_embedding he.1)
  have hz : g G = 0 := (hg' _).trans (degree_principal hx hW hw I he.1 hg)
  have hz' : g J = 0 := (hg' _).trans (degree_principal hx hW hw I he.1 hj)
  have hH : g H ≤ B := (hg' _).le.trans (geom_upper hx hW I he)
  have hH' : 1 ≤ g H := by
    rw [hg']
    exact GrowthBound.mixedDegree hx hW hw I (complete_embedding he.1) (complete_embedding he.1)
  have hc' : cost.{u} p b n d (r+1) hp ≤ orderCost.{u} p d B hp := by
    let i : Fin (d+1) × Fin (B+1) := (⟨b,Nat.lt_succ_of_le hb⟩,⟨n,Nat.lt_succ_of_le hn⟩)
    exact Finset.le_sup (s := Finset.univ)
      (f := fun j : Fin (d+1) × Fin (B+1) => cost.{u} p j.1.val j.2.val d (r+1) hp)
      (Finset.mem_univ i)
  unfold mixedDeg
  rw [← hg']
  refine (mono hle).trans ?_
  rw [map_add,hz,zero_add,map_nsmul,map_add,hz',zero_add,map_nsmul,
    nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc') (by positivity)) hH
    (zero_le_one.trans hH') (by positivity)

end BCHM.Bounded.Assembly
end

/-! # Bounding the marked support by the absolute determinant -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BCHM.Comparison
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] [IsAlgClosed k] {X : Variety k}
  {p d b n B f r : ℕ} {ε C : ℝ} [CharP k p]

structure Separating (D : Frame X d) (r p : ℕ) where
  t : Fin d → X.F
  z : X.F
  c : X.F
  V : Divisor X
  member : z ∈ complete (-D.K) r
  principal : Principal (V + r • D.K) z
  positive : 0 ≤ V
  sections : ∀ i, t i ∈ complete V 1
  nz : c ≠ 0
  det : wedge X t = c • D.ω
  power : PowerBasis t p

theorem separating {K : Divisor X} (hp : p.Prime) (hd : 0 < d)
    (h : Fano K d ε) (hr : FirstDegree K r) :
    ∃ D : Frame X d, D.K = K ∧ Nonempty (Separating D r p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  obtain ⟨D,z,t,c,rfl,hz,hz',ht,hc,he,hi,hs⟩ := Hasse.system h.2.2.2.1 h.2.2.1 hd hr
  have hpB := (pBasis_iff_basis_differentials (k := k) t p).mpr ⟨hi,hs.ge⟩
  have hf : Function.Bijective (BCHM.Comparison.Frobenius.evaluate t p) :=
    BCHM.Comparison.Frobenius.coordinatesOfBasis t hpB
  obtain ⟨G,hG,_⟩ := principalExists z hz'
  let V := G - r • D.K
  refine ⟨D,rfl,⟨⟨t,z,c,V,hz,by rw [show V = G - r • D.K from rfl,sub_add_cancel];exact hG,
    ?_,?_,hc,he,?_⟩⟩⟩
  · intro P
    have h₀ := (unroundedSectionTest _ _ _ _ hz').mp hz P trivial
    unfold V
    rw [Finsupp.zero_apply,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,hG.2]
    rw [Finsupp.neg_apply,mul_neg,← sub_eq_add_neg] at h₀
    exact h₀
  · intro i
    by_cases h₀ : t i = 0
    · exact Or.inl h₀
    refine (unroundedSectionTest _ _ _ _ h₀).mpr fun P _ => ?_
    have hh := (unroundedSectionTest _ _ _ _ (mul_ne_zero h₀ hz')).mp (ht i) P trivial
    rw [Finsupp.neg_apply,ord,Scheme.ord_mul h₀ hz',Int.cast_add,mul_neg] at hh
    unfold V
    rw [Nat.cast_one,one_mul,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,hG.2]
    unfold ord
    linarith only [hh]
  intro x
  obtain ⟨a,ha⟩ := hf.2 x
  exact ⟨a,ha.symm,fun y hy => hf.1 (hy.symm.trans ha.symm)⟩

variable [Algebra L X.F] {W : Variety L} {H M U R : Divisor W}
  {τ : X.F ≃ₐ[L] W.F} {s : Fin n → W.F} {D : Frame X d}

lemma determinant_budget (hp : p.Prime) (h : Fano D.K d ε) (hr : 0 < r)
    (hw : IsNormal W.S) (A : Separating D r p) (hm : AbsoluteFrame τ D.ω M)
    (hu : ∀ P, Displays τ D.K P (U P) ∧ ε ≤ 1 + M P - U P)
    (hz : Principal (R + r • U) (τ A.z)) (hR : 0 ≤ R) :
    ∃ G : Divisor W, Principal G (τ A.c) ∧ 0 ≤ G + M + (d+2) • R ∧
    ∀ P ∈ (U-M).support, min ε 1 ≤ (G + M + (d+2) • R) P := by
  obtain ⟨G,hG,_⟩ := principalExists (τ A.c) ((map_ne_zero_iff _ τ.injective).mpr A.nz)
  have bound (P) : 0 ≤ (G + M + (d+2) • R) P ∧
      (U P ≠ M P ∨ R P ≠ 0 → min ε 1 ≤ (G + M + (d+2) • R) P) := by
    have he := hz.2 P
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at he
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hG.2]
    exact lower hp D h hr hw hm A.nz A.det A.power A.principal A.positive A.sections
      (hu P).1 (hu P).2 (R P) (eq_sub_of_add_eq he) (hR P)
  refine ⟨G,hG,fun P => (bound P).1,fun P hP => (bound P).2 (.inl ?_)⟩
  rw [Finsupp.mem_support_iff,Finsupp.sub_apply,sub_ne_zero] at hP
  exact hP

lemma support_estimate (hp : p.Prime) (h : Fano D.K d ε) (hε : 0 < ε) (hr : 0 < r)
    (hW : IsHProjective W.toSpec)
    (hw : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x))
    (I : IntersectionForm W (f+1)) (he : Embedding H s)
    (A : Separating D r p) (hm : AbsoluteFrame τ D.ω M)
    (hu : ∀ P, Displays τ D.K P (U P) ∧ ε ≤ 1 + M P - U P)
    (hz : Principal (R + r • U) (τ A.z)) (hR : 0 ≤ R)
    {N : ℕ} (hc : mixedDeg I H M + ((d+2:ℕ):ℝ) * mixedDeg I H R ≤ min ε 1 * N) :
    (U-M).support.card ≤ N ∧ ∀ P ∈ (U-M).support, mixedDeg I H P.divisor ≤ N := by
  have hx := Pairing.normal hw
  obtain ⟨G,hG,h₀,h₁⟩ := determinant_budget hp h hr hx A hm hu hz hR
  have hb : mixedDeg I H (G + M + (d+2) • R) ≤ min ε 1 * N := by
    obtain ⟨g,_,hg⟩ := Cost.monotone_degree hx hW hw I H (complete_embedding he)
    have hg₀ : g G = 0 := (hg _).trans (degree_principal hx hW hw I he hG)
    unfold mixedDeg
    rw [← hg,map_add,map_add,hg₀,zero_add,map_nsmul,nsmul_eq_mul,hg M,hg R]
    exact hc
  obtain ⟨h₁,h₂⟩ := support_budget hx hW hw I he _ h₀ (lt_min hε one_pos) h₁ hb
  exact ⟨by exact_mod_cast h₁,h₂⟩

end BCHM.Bounded.Assembly
end
