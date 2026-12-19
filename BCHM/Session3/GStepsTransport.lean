module

public import BCHM.Session3.GStepsInversion
public import BCHM.Session3.GStepsNormalizeFloor
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.AdjunctionBranches
import BCHM.Session2.AdjunctionResidue
import BCHM.Session2.AdjunctionTransport
import BCHM.Session2.AdjunctionRelation
import BCHM.Session2.Sections
public import BCHM.Session2.ResolutionProduct
import BCHM.Session3.Rational
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

/-! Transport normalized adjunction to the strict transform of a
divisor on a dlt model. The effective exceptional error can only
increase the restricted coefficient. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Inversion
open Session1 Session4 ExceptionalSteps
variable {k : Type u} [Field k] {X Y W T : Variety k} {K B C : Divisor X}
    {p : ℕ} {S : Prime X} {N : PrimeNormalization S}
    {f : Y.S ⟶ X.S} {r : ℕ}

theorem product_order (c : Fin r → ℝ) (φ : ℝ →ₗ[ℚ] ℚ) (m : Fin r → ℤ)
    (hm : ∀ i, φ (c i) = m i) (t : Fin r → X.F) (ht : ∀ i, t i ≠ 0) (P : Prime X) :
    φ (∑ i, c i * (ord P (t i) : ℝ)) = (ord P (∏ i, t i ^ m i) : ℚ) := by
  unfold ord
  rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (ht i)), Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, hm, zsmul_eq_mul,
    Int.cast_mul, mul_comm]

theorem product_restrict (a : Fin r → X.F) (b : Fin r → Y.F)
    (h : ∀ i, RestrictsFunction f (a i) (b i)) (hb : ∀ i, b i ≠ 0)
    (m : Fin r → ℤ) (I : Finset (Fin r)) :
    RestrictsFunction f (∏ i ∈ I, a i ^ m i) (∏ i ∈ I, b i ^ m i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact ⟨1,map_one _,map_one (f.stalkMap _).hom⟩
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    refine restrict_mul ?_ ih
    cases m i with
    | ofNat n => simpa using Comparison.restrictPow (h i) n
    | negSucc n =>
      simpa [zpow_negSucc] using restrict_inv
        (Comparison.restrictPow (h i) (n+1)) (pow_ne_zero _ (hb i))

theorem nonnegative_restriction (hx : IsNormal X.S) (c : Fin r → ℝ) (Q : Prime Y)
    (a : Fin r → X.F) (b : Fin r → Y.F)
    (h : ∀ i, a i ≠ 0 ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0)
    (D : Divisor X) (he : 0 ≤ D)
    (hd : ∀ P : Prime X, P.val ⤳ f Q.val → D P = ∑ i, c i * (ord P (a i) : ℝ)) :
    0 ≤ ∑ i, c i * (ord Q (b i) : ℝ) := by
  by_contra! hn
  let y := ∑ i, c i * (ord Q (b i) : ℝ)
  let A := insert (-y) (D.support.image D)
  have hA : ∀ z ∈ A, 0 < z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact neg_pos.mpr hn
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hz
    exact lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm
  obtain ⟨φ,m,hφ,hm⟩ := integerFunctional c A hA
  let M := D.mapRange (fun z => (φ z : ℝ)) (by simp)
  have hM (P : Prime X) : M P = (φ (D P) : ℝ) := rfl
  have hpos (P : Prime X) : 0 ≤ M P := by
    rw [hM]
    by_cases hP : D P = 0
    · simp [hP]
    exact_mod_cast (hφ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem D (Finsupp.mem_support_iff.mpr hP)))).le
  let t := ∏ i, a i ^ m i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h i).1
  obtain ⟨V,hv,_,hv'⟩ := equation_of_generization M (f Q.val) ht (by
    intro P hp
    rw [hM,hd P hp,product_order c φ m hm a (fun i => (h i).1)]
    simp [t])
  obtain ⟨u,hu⟩ := germ_of_order_nonneg hx hv t (fun P hp => by
    exact_mod_cast (hpos P).trans_eq (hv' P hp))
  have hres := restrict_germ f Q.val u
  rw [hu] at hres
  have hp := restrict_unique
    (product_restrict a b (fun i => (h i).2.1) (fun i => (h i).2.2) m Finset.univ) hres
  have hne : f.stalkMap Q.val u ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hp
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h i).2.2) hp
  have hnonneg : 0 ≤ φ y := by
    unfold y
    rw [product_order c φ m hm b (fun i => (h i).2.2) Q,hp,ord]
    exact_mod_cast Scheme.ord_algebraMap_nonneg hne
  have hneg := hφ (-y) (Finset.mem_insert_self _ _)
  rw [map_neg] at hneg
  exact (neg_pos.mp hneg).not_ge hnonneg

variable {a : Modification Y X}

theorem generic_prime (N : PrimeNormalization S) :
    N.ν (genericPoint N.T.S) = S.val ∧
      Function.Surjective (N.ν.stalkMap (genericPoint N.T.S)) := by
  have hi := N.closed
  constructor
  · have hmem : N.ν (genericPoint N.T.S) ∈ S.locus := by
      rw [← N.image]
      exact ⟨_,rfl⟩
    have hP : S.val ∈ Set.range N.i := by rw [N.image]; exact subset_closure rfl
    obtain ⟨x,hx⟩ := hP
    obtain ⟨y,hy⟩ := Resolution.surjective N.n x
    have h : N.ν (genericPoint N.T.S) ⤳ N.ν y :=
      (genericPoint_specializes y).map N.ν.continuous
    have he : N.ν y = S.val := (congrArg N.i hy).trans hx
    exact ((he ▸ h : N.ν (genericPoint N.T.S) ⤳ S.val).antisymm
      (specializes_iff_mem_closure.mpr hmem)).eq
  · rw [PrimeNormalization.ν, Scheme.Hom.stalkMap_comp]
    have := N.n.birational.isIso_stalkMap (genericPoint N.T.S)
      (by rw [genericPoints_eq_singleton]; exact rfl)
    exact (ConcreteCategory.bijective_of_isIso
      (N.n.f.stalkMap (genericPoint N.T.S))).surjective.comp
      (N.i.stalkMap_surjective (N.n.f (genericPoint N.T.S)))

private theorem normalized_lift (a : Modification W X) (hw : IsNormal W.S)
    (b : Modification Y X) (hb : AlgebraicGeometry.IsFinite b.f) :
    ∃ c : Modification W Y, c.f ≫ b.f = a.f := by
  obtain ⟨T,r,s,he,hcl⟩ := Resolution.graph a b
  have hr : AlgebraicGeometry.IsFinite r.f := by
    rw [← pullback.lift_fst r.f s.f he]
    infer_instance
  have hri := isIso_of_isIntegralHom_of_isBirational_of_isNormal r.f r.birational
  let q := inv r.f ≫ s.f
  have hq : r.f ≫ q = s.f := IsIso.hom_inv_id_assoc _ _
  have hp : ProjectiveOver q := by
    refine ⟨IsProjectiveMorphism.of_iso (asIso r.f) (Iso.refl Y.S) (by simpa using hq)
      s.projective.1,?_⟩
    rw [← cancel_epi r.f,← Category.assoc,hq,s.projective.2,r.projective.2]
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational q hp
    (Resolution.birational_of_section r.f q (by rw [hq]; exact s.birational))
  exact ⟨c,by rw [hc,← cancel_epi r.f,← Category.assoc,hq,he]⟩

open Scheme.IdealSheafData in
theorem normalized_square (hx : IsNormal X.S) {E : Prime Y} (he : a.f E.val = S.val)
    (M : PrimeNormalization E) (N : PrimeNormalization S) :
    ∃ b : Modification M.T N.T, M.ν ≫ a.f = b.f ≫ N.ν := by
  have := N.closed
  have := M.closed
  let f := M.ν ≫ a.f
  have hf : f (genericPoint M.T.S) = S.val := by
    rw [show f = _ ≫ a.f from rfl,Scheme.Hom.comp_apply,(generic_prime M).1,he]
  have hf' : Function.Surjective (f.stalkMap (genericPoint M.T.S)) := by
    have hi : IsIso (a.f.stalkMap (M.ν (genericPoint M.T.S))) := by
      rw [(generic_prime M).1]; exact a.stalkIsoOverPrime hx E S he
    rw [show f = _ ≫ a.f from rfl,Scheme.Hom.stalkMap_comp]
    exact (generic_prime M).2.comp
      (ConcreteCategory.bijective_of_isIso (a.f.stalkMap (M.ν (genericPoint M.T.S)))).2
  have him : Set.range f ⊆ Set.range N.i := by
    rw [N.image,Prime.locus,← hf]
    rintro _ ⟨x,rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map f.continuous)
  have hker : N.i.ker ≤ f.ker := by
    rw [← map_bot f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact him.trans N.i.range_subset_ker_support
  let g := IsClosedImmersion.lift N.i f hker
  have hg : g ≫ N.i = f := IsClosedImmersion.lift_fac N.i f hker
  have gen : g (genericPoint M.T.S) = genericPoint N.S.S := by
    apply N.i.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hg,hf,← (generic_prime N).1,PrimeNormalization.ν,
      Scheme.Hom.comp_apply,Adjunction.mapGeneric]
  have hiso : IsIso (g.stalkMap (genericPoint M.T.S)) := by
    rw [← hg,Scheme.Hom.stalkMap_comp] at hf'
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_,?_⟩
    · have h : IsField (N.S.S.presheaf.stalk (g (genericPoint M.T.S))) := by
        rw [gen]; exact Field.toIsField N.S.S.functionField
      let _ := h.toField
      exact RingHom.injective (g.stalkMap (genericPoint M.T.S)).hom
    · intro z
      obtain ⟨u,hu⟩ := hf' z
      exact ⟨N.i.stalkMap _ u,hu⟩
  have hp : ProjectiveOver g := by
    refine ⟨IsProjectiveMorphism.of_comp g N.i ?_,?_⟩
    · rw [hg]
      unfold f PrimeNormalization.ν
      rw [Category.assoc]
      exact IsProjectiveMorphism.comp M.n.projective.1
        (IsHProjective.comp_isClosedImmersion M.i a.projective.1)
    · rw [← N.overK,← Category.assoc,hg]
      simp only [f,Category.assoc,a.projective.2,M.overK,M.n.projective.2]
  obtain ⟨d,hd⟩ := Resolution.modification_of_birational g hp (Resolution.generic_birational g gen hiso)
  obtain ⟨b,hb⟩ := normalized_lift d M.normal N.n N.finite
  exact ⟨b,by rw [PrimeNormalization.ν,PrimeNormalization.ν,← Category.assoc,hb,hd,hg]⟩

attribute [local instance] Variety.scalars

theorem residue_frames [IsAlgClosed k] {E : Prime Y}
    (M : PrimeNormalization E) (b : Modification M.T N.T) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hE : a.f E.val = S.val) (hsq : M.ν ≫ a.f = b.f ≫ N.ν)
    {L : Divisor N.T} {K' : Divisor Y} (hr : ResiduePair N K L)
    (hc : IsCanonical K') (hk : PushesTo a K' K) :
    ∃ L' : Divisor M.T, IsCanonical L' ∧ PushesTo b L' L ∧ ResiduePair M K' L' := by
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Comparison.Frame X (d+1) :=
    ⟨hX,(u/e) • Adjunction.wedge X (Fin.cons e t),hw,K,hK⟩
  let G : Comparison.Frame N.T d := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  obtain ⟨F',hK',hform⟩ := Adjunction.liftForm a hx hy F (Fin.cons e t) (u/e) rfl
  obtain ⟨G',hL',hres⟩ := Adjunction.liftForm b N.normal M.normal G s v rfl
  have hKM : K' = F'.K := (canonicalLift a hx hy K ⟨_,F.dim,F.ω,F.nz,F.coeff⟩).unique
    ⟨hc,hk⟩ ⟨⟨_,F'.dim,F'.ω,F'.nz,F'.coeff⟩,hK'⟩
  rw [map_div₀,show a.pull ∘ (Fin.cons (α := fun _ => X.F) e t) =
      Fin.cons (α := fun _ => Y.F) (a.pull e) (a.pull ∘ t) by
        funext i; cases i using Fin.cases <;> simp] at hform
  refine ⟨G'.K,⟨_,G'.dim,G'.ω,G'.nz,G'.coeff⟩,hL',d,a.pull e,a.pull u,b.pull v,
    a.pull ∘ t,b.pull ∘ s,(a.ord_pull hx hy E S hE e).trans he,
    Adjunction.restrictionSquare b a hsq hu,(map_ne_zero b.pull).mpr hv,
    fun i => Adjunction.restrictionSquare b a hsq (ht i),?_,?_⟩
  · rw [hKM]
    refine ⟨F'.dim,?_,?_⟩
    · rw [← hform]; exact F'.nz
    · rw [← hform]; exact F'.coeff
  · refine ⟨G'.dim,?_,?_⟩
    · rw [← hres]; exact G'.nz
    · rw [← hres]; exact G'.coeff

theorem adjoint_zero [IsAlgClosed k] (hx : IsNormal X.S)
    (N : PrimeNormalization S) {L : Divisor N.T} (hr : ResiduePair N K L)
    (hb : B S = 0) : (K+S.divisor+B) S = 0 := by
  have ho : N.ν ≫ X.toSpec = N.T.toSpec := by
    rw [PrimeNormalization.ν, Category.assoc, N.overK, N.n.projective.2]
  obtain ⟨hP,hf⟩ := generic_prime N
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨_,hw,hK⟩,⟨hd',hs,_⟩⟩ := hr
  have hs' : Adjunction.wedge N.T s ≠ 0 := fun hz => hs
    (by change v • Adjunction.wedge N.T s = 0; rw [hz,smul_zero])
  obtain ⟨_,_,hmin⟩ := Adjunction.residueFrameOrder N.ν ho hf S hP hx s hd' hs' e he t ht
  obtain ⟨m,hm,hleast⟩ := hK S
  have hu' := Adjunction.orderOfRestriction hx hP hu hv
  have hu0 : u ≠ 0 := fun he' => hw (by simp [he'])
  have he0 : e ≠ 0 := fun he' => hw (by simp [he'])
  have h_eq := hleast.unique (frameLeast_smul S _ (u/e) (div_ne_zero hu0 he0) hmin)
  unfold ord at h_eq hu' he
  rw [Scheme.ord_div _ hu0 he0,hu',he] at h_eq
  simp [hm,show m = -1 by omega,Prime.divisor,hb]

theorem proper_frames (hx : IsNormal X.S) {D : Divisor X} {G : Divisor N.T}
    (hd : RCartier D) (hz : D S = 0) (hg : ProperRestriction N.ν D G) :
    ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X) (H : Fin r → Divisor N.T),
      D = ∑ i, c i • A i ∧ G = ∑ i, c i • H i ∧
      ∀ (y : N.T.S) (i : Fin r), ∃ (a : X.F) (b : N.T.F),
        LocalEquation (A i) (N.ν y) a ∧ RestrictsFunction N.ν a b ∧ LocalEquation (H i) y b := by
  obtain ⟨r,c,A,H,hA,ha,hH⟩ :=
    Adjunction.properFrames hx (generic_prime N).1 _ hd hz
  refine ⟨r,c,A,H,ha,?_,hH⟩
  refine proper_unique hx hg ⟨r,c,A,hA,ha,fun Q => ?_⟩
  choose t s ht hs hu using hH Q.val
  choose V hv heq using hu
  refine ⟨t,s,fun i => ⟨ht i,hs i,(heq i).1⟩,?_⟩
  rw [Finset.sum_apply']
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.smul_apply,smul_eq_mul,(heq i).2 Q (hv i)]

/-- At the strict transform of the floor, the discrepancy estimate on
the normalized prime compares to the different of the dlt model. -/
private theorem compare_restrictions [IsAlgClosed k] {E : Prime Y}
    (M : PrimeNormalization E) (b : Modification M.T N.T)
    (hsq : M.ν ≫ a.f = b.f ≫ N.ν)
    {D : Divisor X} {H : Divisor N.T} {A D' : Divisor Y} {G : Divisor M.T}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hd : RCartier D) (hz : D S = 0)
    (hres : ProperRestriction N.ν D H) (hp : PullsTo a D D') (hle : A ≤ D')
    (hr : ProperRestriction M.ν A G) (Q : Prime M.T) :
    ∃ v, PullbackCoeff b H Q v ∧ G Q ≤ v := by
  obtain ⟨r,c,F,J,hf,hj,hh⟩ := proper_frames hx hd hz hres
  rw [hf] at hp
  obtain ⟨u,v,hv,hD,hpb⟩ := Adjunction.pullSquare b a hx hsq Q c F J hh hp
  rw [← hj] at hpb
  obtain ⟨n,d,U,_,hU,h'⟩ := hr
  obtain ⟨w,z,hw,hG⟩ := h' Q
  have ham (i) : w i ≠ 0 := by obtain ⟨_,_,hi,_⟩ := (hw i).1; exact hi
  have hcmp := nonnegative_restriction hy (f := M.ν) (Fin.append c (fun i => -d i)) Q
    (Fin.append u w) (Fin.append v z) (by
      intro i
      cases i using Fin.addCases
      · simpa using hv _
      · rename_i i
        simpa using And.intro (ham i) (hw i).2)
    (D'-A) (sub_nonneg.mpr hle) (by
      intro P hP
      rw [Finsupp.sub_apply,hD P hP,hU]
      simp only [Finset.sum_apply',Finsupp.smul_apply,
        smul_eq_mul,Fin.sum_univ_add,Fin.append_left,Fin.append_right,neg_mul,
        Finset.sum_neg_distrib,sub_eq_add_neg]
      apply congrArg (fun z => (∑ i, c i * (ord P (u i) : ℝ)) + -z)
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨V,hV,h⟩ := (hw i).1
      rw [h.2 P (hP.mem_open V.isOpen hV)])
  refine ⟨_,hpb,?_⟩
  rw [hG]
  simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,neg_mul,
    Finset.sum_neg_distrib,← sub_eq_add_neg,sub_nonneg] using hcmp

variable [IsAlgClosed k] [CharP k p]

theorem separates_exceptional (hp : p.Prime) (hd : InRange p X)
    (h : SubPair K (S.divisor+B)) (hs : B S = 0)
    {L Θ : Divisor N.T} (hres : ResiduePair N K L)
    (hr : ProperRestriction N.ν (K+S.divisor+B) (L+Θ)) (hk : KltPair L Θ)
    (R : FullFloor a K (S.divisor+B)) (hne : Nef a.f (R.L+R.G))
    {E : Prime Y} (he : a.f E.val = S.val) (P : Prime Y) (hex : Exceptional a P) :
    Disjoint E.locus P.locus := by
  have hy := R.dlt.1.2.1.1
  have hd' : InRange p Y := ⟨hd.1,by rw [dimensionOfModification a]; exact hd.2⟩
  have hEP : E ≠ P := by rintro rfl; exact hex (by rw [he]; exact S.property)
  have hq : QCartier P.divisor := by
    apply R.fac
    intro F
    by_cases g : P = F
    · exact ⟨1,by simp [Prime.divisor,g]⟩
    · exact ⟨0,by simp [Prime.divisor,g]⟩
  obtain ⟨M,_,him,_⟩ := normalizeFloor E
  obtain ⟨b,hsq⟩ := normalized_square h.1 he M N
  obtain ⟨L',hL',hlift,hm⟩ := residue_frames M b h.1 hy he hsq hres
    R.dlt.1.2.1.2.1 R.canonical
  let C := R.G-E.divisor
  have hC : E.divisor+C = R.G := by simp [C]
  have hE : R.G E = 1 := by rw [R.boundary S E he]; simp [Prime.divisor,hs]
  have hz : C E = 0 := by simp [C,Prime.divisor,hE]
  have hD : Dlt R.L (E.divisor+C) := hC.symm ▸ R.dlt
  have hlin : LinEq R.L R.L := ⟨1,one_ne_zero,by simp [ord]⟩
  obtain ⟨Θ',hrr⟩ := restrictAdjoint hp hd' R.L C hD.1 hz M R.L L' hlin hm
  have hfloor := (dltAdjunction hp hd' R.L C hD hz R.fac M L' Θ'
    ⟨hz,R.L,hlin,hm,hrr⟩).2.2.2
  rw [add_assoc,hC] at hrr
  rw [add_assoc] at hr
  have hle : R.L + R.G ≤ R.D := sub_nonpos.mp (nefSign h R hne)
  apply Set.disjoint_iff_inter_eq_empty.mpr
  by_contra hn
  obtain ⟨Q,hQ⟩ := Adjunction.branchMeetsPrime hy M.normal E P hEP hq M.ν him.ge
    (Set.nonempty_iff_ne_empty.mpr hn)
  have hcP : C P = 1 := by simp [C,R.floor P hex,Prime.divisor,hEP]
  have hmem : Q.val ∈ FloorLocus Θ' := by
    rw [hfloor]
    exact Set.mem_iUnion₂.mpr ⟨P,hcP,hQ⟩
  obtain ⟨Q',hQ',hsp⟩ := Set.mem_iUnion₂.mp hmem
  obtain ⟨v,hv,hcmp⟩ := compare_restrictions M b hsq h.1 hy h.2.2
    (by rw [← add_assoc]; exact adjoint_zero h.1 N hres hs) hr R.pull hle hrr Q'
  obtain ⟨J,hJ,hpush,hlog⟩ := hk.2.2 M.T M.normal b
  have hj : J = L' := (canonicalLift b N.normal M.normal L hk.1.2.1).unique
    ⟨hJ,hpush⟩ ⟨hL',hlift⟩
  obtain ⟨δ,hδ,hlt⟩ := hlog Q'
  rw [hv.unique hδ N.normal,Finsupp.add_apply,hQ',← hj,add_comm] at hcmp
  exact hlt.not_ge hcmp

theorem along_principal {K K' A : Divisor X}
    (hl : LinEq K' K) (h : Along K A S.locus false) : Along K' A S.locus false := by
  obtain ⟨f,hf⟩ := hl
  obtain ⟨h,U,hU,hp⟩ := h
  have hK : IsCanonical K' := by simpa only [add_sub_cancel] using h.2.1.changeFrame hf
  have hc := Session1.realAdd (Session1.realCartier (Adjunction.principalCartier hf)) h.2.2
  rw [← add_assoc,sub_add_cancel] at hc
  refine ⟨⟨h.1,hK,hc⟩,U,hU,fun T ht a E hE => ?_⟩
  obtain ⟨δ,⟨L,hL,hpush,he⟩,hδ,hstrict⟩ := hp T ht a E hE
  obtain ⟨D,hD,_⟩ := principalExists (a.pull f) ((map_ne_zero a.pull).mpr hf.1)
  have hh : EquationOn (K'-K) ⊤ f := ⟨hf.1,fun Q _ => hf.2 Q⟩
  have hm := he.add_smul (hh.pullCoeff a E (Opens.mem_top _)) 1
  rw [one_smul,one_mul,show K+A+(K'-K) = K'+A by abel] at hm
  refine ⟨δ,⟨L+D,hL.changeFrame hD,?_,?_⟩,hδ,hstrict⟩
  · intro P Q hQ
    rw [Finsupp.add_apply,hpush P Q hQ,hD.2,a.ord_pull h.1 ht Q P hQ,← hf.2,
      Finsupp.sub_apply,add_sub_cancel]
  · rw [Finsupp.add_apply,hD.2,show 1 + (L E + (ord E (a.pull f) : ℝ)) - δ =
        1 + L E - δ + (ord E (a.pull f) : ℝ) by abel]
    exact hm

theorem lcNear_of_nef_model (hp : p.Prime) (hd : InRange p X)
    (hx : QFactorial X) (h : Plt K S.divisor) (he : 0 ≤ B) (hr : RationalDiv B)
    (hs : B S = 0) {L Θ : Divisor N.T} (ha : IsDifferent N K B L Θ) (hk : KltPair L Θ)
    (endpoint : ∀ K A : Divisor X, SubPair K A → IsBoundary A → QCartier (K+A) →
      RationalDiv A → ∃ (Y : Variety k) (a : Modification Y X) (R : FullFloor a K A),
        Nef a.f (R.L+R.G))
    (sat : ∀ {Y : Variety k} (a : Modification Y X), Contraction a.f → IsNormal Y.S →
      ∀ D : Divisor Y, 0 ≤ D → Nef a.f (-D) → ∀ x : X.S, IsClosed ({x} : Set X.S) →
      x ∈ a.f '' support D → a.f ⁻¹' {x} ⊆ support D) :
    Along K (S.divisor+B) S.locus false := by
  refine of_boundary hp hd hx h he hr hs ha hk ?_
  intro C hC hS hb hres
  obtain ⟨_,K',⟨t,ht⟩,hres,hpr⟩ := hres
  have hK := h.1.2.1.2.1
  have hK' : IsCanonical K' := by simpa only [add_sub_cancel] using hK.changeFrame ht
  apply along_principal (canonicalRatio K K' hK hK')
  have hn := h.1.2.1.1
  have hsub : SubPair K' (S.divisor+C) := ⟨hn,hK',realCartierOfFactorial hx _⟩
  have hrat : RationalDiv (S.divisor+C) := by
    intro P
    obtain ⟨q,hq⟩ := hC P
    by_cases g : S = P
    · exact ⟨1+q,by simp [Prime.divisor,g,hq]⟩
    · exact ⟨q,by simp [Prime.divisor,g,hq]⟩
  obtain ⟨Y,a,R,hnef⟩ := endpoint _ _ hsub hb
    (rationalCartierOfReal hsub.2.2 (rationalAdjoint hK' hrat)) hrat
  obtain ⟨E,he,-⟩ := a.primeOver hn S
  exact along_of_separated hsub R hnef he
    (separates_exceptional hp hd hsub hS hres hpr hk R hnef he)
    (sat a (Session3.Models.contractionOfModification a hn) R.dlt.1.2.1.1)

end BCHM.Graphs.Inversion
end
