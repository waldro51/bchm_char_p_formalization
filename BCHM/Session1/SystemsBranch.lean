module

public import BCHM.Session1.SystemsPlace
public import BCHM.Session1.SystemsMeeting
public import BCHM.Session1.SystemsFraction
import BCHM.Session1.SystemsMissing
import BCHM.Session4.AdjointPush
import BCHM.Session4.DirRepresentative
import BCHM.Session4.FibreDimensions
import BCHM.Session4.StageRestrict
import BCHM.Session2.AdjunctionRelation
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session5.MovContractions
import BCHM.Numerical
import BCHM.Session1.Linear
import BCHM.Adjunction
import BCHM.Cone
import BCHM.Session3.GStepsSupport
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restriction to the normalized exceptional prime and its Stein contraction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Computing
open Session1
variable {k : Type u} [Field k] {X Y U T Z : Variety k} {K B D : Divisor X}
  {f : Modification Y U} {g : Modification U X} {Q : Prime Y} {N : PrimeNormalization Q}
  {π : N.T.S ⟶ Z.S} {ρ : Z.S ⟶ U.S}
  {L G H J : Divisor Y} {A F : Divisor N.T} {p m n r : ℕ} {δ v : ℚ}


private theorem lowerDimension [IsAlgClosed k] (hy : IsNormal Y.S)
    (he : Exceptional f Q) (hρ : ProjectiveOver ρ) [AlgebraicGeometry.IsFinite ρ]
    (hπ : Contraction π) (hcomm : π ≫ ρ = N.ν ≫ f.f)
    (hd : topologicalKrullDim Y.S = topologicalKrullDim N.T.S + 1)
    (hη : N.ν (genericPoint N.T.S) = Q.val) :
    topologicalKrullDim Z.S < topologicalKrullDim N.T.S := by
  have : Surjective π := ⟨hπ.2.2.1⟩
  have hz : ρ (genericPoint Z.S) = f.f Q.val := by
    rw [← map_genericPoint_of_isDominant π,← Scheme.Hom.comp_apply,hcomm,
      Scheme.Hom.comp_apply,hη]
  have hlt : f.f Q.val < genericPoint U.S := by
    refine ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h => ?_⟩
    exact notGeneric f hy Q ((Scheme.le_iff_specializes.mp h).antisymm
      (genericPoint_specializes _)).eq
  have hgt : 1 < Order.coheight (f.f Q.val) :=
    lt_of_le_of_ne (le_trans le_add_self (Order.coheight_add_one_le hlt)) (Ne.symm he)
  have hbound := Session4.dimClosure hρ 0
    (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (ρ.fiber y))
    (genericPoint Z.S)
  rw [hz,Nat.cast_zero,zero_add,show closure {genericPoint Z.S} = Set.univ from
    genericPoint_spec _,(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq] at hbound
  rw [Meeting.modificationDim f,Session4.dimensionAt U (f.f Q.val)] at hd
  obtain ⟨d,hd'⟩ := Session4.dimensionNatural N.T
  obtain ⟨z,hz'⟩ := Session4.dimensionNatural Z
  rw [hz'] at hbound ⊢
  rw [hd'] at hd ⊢
  have hle : (z : WithBot ℕ∞) + 2 ≤ (d : WithBot ℕ∞) + 1 := by
    rw [← hd]
    refine add_le_add hbound ?_
    exact WithBot.coe_le_coe.mpr (show (2 : ℕ∞) ≤ Order.coheight (f.f Q.val) from
      Order.succ_le_of_lt hgt)
  have hle' : z+2 ≤ d+1 := by exact_mod_cast hle
  exact_mod_cast (show z < d by omega)

theorem stein [IsAlgClosed k] (hy : IsNormal Y.S) (he : Exceptional f Q) :
    ∃ (N : PrimeNormalization Q) (Z : Variety k) (π : N.T.S ⟶ Z.S) (ρ : Z.S ⟶ U.S),
      Contraction π ∧ π ≫ ρ = N.ν ≫ f.f ∧ ProjectiveOver N.ν ∧
      N.ν (genericPoint N.T.S) = Q.val ∧
      topologicalKrullDim Y.S = topologicalKrullDim N.T.S + 1 ∧
      topologicalKrullDim Z.S < topologicalKrullDim N.T.S := by
  obtain ⟨N,hν,_,hd⟩ := Meeting.normalizePrime Q
  have hη := (Branch.normalData N).2.1
  have hproj : ProjectiveOver (N.ν ≫ f.f) := ⟨IsProjectiveMorphism.comp hν.1 f.projective.1,
    by rw [Category.assoc,f.projective.2,hν.2]⟩
  obtain ⟨Z,π,ρ,hπ,hρ,hfin,hcomm⟩ := Applications.projectiveStein _ hproj N.normal
  exact ⟨N,Z,π,ρ,hπ,hcomm,hν,hη,hd,lowerDimension hy he hρ hπ hcomm hd hη⟩


private theorem relPull (hx : IsNormal X.S) (hu : IsNormal U.S) (hy : IsNormal Y.S)
    (hq : QCartier D) (hp : PullsTo (Resolution.compose g f) D H) :
    H ∈ rationalTwists f.f := by
  obtain ⟨m,hm,hD⟩ := hq
  refine ⟨m,hm,?_⟩
  apply Meeting.twistOfLocal (NV.contractionOfModification f hu) hy
  intro z
  obtain ⟨V,t,hz,ht⟩ := hD (g.f z)
  let b := Resolution.compose g f
  refine ⟨g.f ⁻¹ᵁ V,b.pull t,hz,(map_ne_zero_iff _ b.pull.injective).mpr ht.1,fun R hR => ?_⟩
  have h := coeffSmul (hp R) (m : ℝ)
  rw [Nat.cast_smul_eq_nsmul] at h
  rw [Finsupp.smul_apply,nsmul_eq_mul]
  exact h.unique (EquationOn.pullCoeff ht b R hR) hx

theorem relPrincipal {τ : Y.S ⟶ U.S} (hτ : Contraction τ) (hy : IsNormal Y.S)
    (h : LinEq L J) : L-J ∈ rationalTwists τ := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨1,one_pos,?_⟩
  rw [one_smul]
  exact Meeting.twistOfLocal hτ hy
    fun x => ⟨⊤,t,trivial,ht,fun R _ => he R⟩

theorem restrictTwist {τ : Y.S ⟶ U.S} (hy : IsNormal Y.S) (hη : N.ν (genericPoint N.T.S) = Q.val)
    (hπ : Contraction π) (hcomm : π ≫ ρ = N.ν ≫ τ)
    (h : H ∈ rationalTwists τ) (hr : ProperRestriction N.ν H A) :
    A ∈ rationalTwists π := by
  rcases isEmpty_or_nonempty (Prime N.T) with hP|hP
  · rw [show A = 0 from Finsupp.ext fun R => isEmptyElim R]
    exact (rationalTwists π).zero_mem
  obtain ⟨P⟩ := hP
  obtain ⟨m,hm,_,ι,V,t,hcov,he,_⟩ := h
  refine ⟨m,hm,?_⟩
  apply Meeting.twistOfLocal hπ N.normal
  intro z
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show ρ z ∈ iSup V by rw [hcov]; trivial)
  have : Surjective π := ⟨hπ.2.2.1⟩
  have hQ : Q.val ∈ τ ⁻¹ᵁ V i := by
    rw [← hη]
    change (N.ν ≫ τ) (genericPoint N.T.S) ∈ V i
    rw [← hcomm,Scheme.Hom.comp_apply,map_genericPoint_of_isDominant]
    exact (genericPoint_specializes z).mem_open (ρ ⁻¹ᵁ V i).isOpen hi
  obtain ⟨u,hu⟩ := Meeting.restrictEquation hy hη hr hQ P (he i)
  refine ⟨ρ ⁻¹ᵁ V i,u,hi,?_⟩
  change EquationOn _ ((π ≫ ρ) ⁻¹ᵁ V i) _
  rw [hcomm]
  exact hu

private theorem adjointClass (hx : IsNormal X.S) (hu : IsNormal U.S) (hy : IsNormal Y.S)
    (hq : QCartier (K+B)) (hl : LinEq J L)
    (hp : PullsTo (Resolution.compose g f) (K+B) (L+G-(δ : ℝ) • Q.divisor)) :
    J+G-(δ : ℝ) • Q.divisor ∈ rationalTwists f.f := by
  have h := (rationalTwists f.f).add_mem (relPrincipal (NV.contractionOfModification f hu) hy hl) (relPull hx hu hy hq hp)
  rwa [← add_sub_assoc,← add_assoc,sub_add_cancel] at h

theorem negNef [IsAlgClosed k] {τ : Y.S ⟶ U.S} (hτ : ProjectiveOver τ)
    (hy : IsNormal Y.S) (h : H ∈ rationalTwists τ) :
    Nef τ (-H) := by
  obtain ⟨m,hm,hb⟩ := h
  have hn := numericalOfLinear τ hτ hy (-H) 0 (by
    refine ⟨1,fun _ => -(m : ℝ)⁻¹,fun _ => m • H,fun _ => hb,?_⟩
    rw [sub_zero,Finset.univ_unique,Finset.sum_singleton,← Nat.cast_smul_eq_nsmul ℝ,
      neg_smul,inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)])
  apply (nefCurveCriterion τ hτ hy _ (by simpa using hn.1)).mpr
  intro C hv
  exact (show degree C (-H) = 0 by simpa using hn.2 C hv).ge


theorem properLinear {D E : Divisor Y} {R S : Divisor N.T}
    (hd : ProperRestriction N.ν D R)
    (he : ProperRestriction N.ν E S) (t : ℝ) :
    ProperRestriction N.ν (D + t • E) (R + t • S) := by
  obtain ⟨m,c,A,ha,rfl,h⟩ := hd
  obtain ⟨n,b,B,hb,rfl,g⟩ := he
  refine ⟨m+n,Fin.append c (fun i => t*b i),Fin.append A B,?_,?_,fun Q => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hb]
  · simp [Fin.sum_univ_add, Finset.smul_sum,mul_smul]
  obtain ⟨a,s,hs,hG⟩ := h Q
  obtain ⟨a',s',hs',hH⟩ := g Q
  refine ⟨Fin.append a a',Fin.append s s',?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hs _
    · simpa using hs' _
  · rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hG,hH,Fin.sum_univ_add,Finset.mul_sum]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]

private theorem properZero (N : PrimeNormalization Q) :
    ProperRestriction N.ν 0 0 :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,
    fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩⟩

theorem properSmul (h : ProperRestriction N.ν H A) (t : ℝ) :
    ProperRestriction N.ν (t • H) (t • A) := by
  simpa using properLinear (properZero N) h t

private theorem properAdd (h : ProperRestriction N.ν H A) (h' : ProperRestriction N.ν G F) :
    ProperRestriction N.ν (H+G) (A+F) := by
  simpa using properLinear h h' 1

private theorem properSum {ι : Type*} {D : ι → Divisor Y} {E : ι → Divisor N.T}
    (h : ∀ i, ProperRestriction N.ν (D i) (E i)) (s : Finset ι) :
    ProperRestriction N.ν (∑ i ∈ s, D i) (∑ i ∈ s, E i) := by
  induction s using Finset.induction_on with
  | empty => simpa using properZero N
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact properAdd (h i) ih

private theorem properAverage {D : Fin n → Fin r → Divisor Y} {E : Fin n → Fin r → Divisor N.T}
    (h : ∀ i j, ProperRestriction N.ν (D i j) (E i j)) (w : Fin n → ℚ) :
    ProperRestriction N.ν (average w D) (average w E) :=
  properSum (fun i => properSmul (properSum (h i) _) _) _


theorem ampleRestrict [IsAlgClosed k] {τ : Y.S ⟶ U.S} (hτ : ProjectiveOver τ)
    (hy : IsNormal Y.S)
    (hν : ProjectiveOver N.ν) (hπ : Contraction π) (hcomm : π ≫ ρ = N.ν ≫ τ)
    (h : Ample τ H) (hr : ProperRestriction N.ν H A) (hc : RCartier A) :
    Ample π A := by
  have := N.finite
  have := N.closed
  have : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  obtain ⟨D,hD,hamp⟩ := Directed.ample_finite hy N.normal N.ν h
  have hproj : ProjectiveOver (N.ν ≫ τ) := ⟨IsProjectiveMorphism.comp hν.1 hτ.1,
    by rw [Category.assoc,hτ.2,hν.2]⟩
  apply (ampleConeCriterion π hπ.1 N.normal _ hc).mpr
  intro β hβ hne
  have hβ' : β ∈ Cone (N.ν ≫ τ) := by
    rw [← hcomm]
    refine closure_mono ?_ hβ
    rintro _ ⟨n,C,c,h,rfl⟩
    exact ⟨n,C,c,fun i => ⟨fun x y => congrArg ρ ((h i).1 x y),(h i).2⟩,rfl⟩
  obtain ⟨α,hα,hpush⟩ := push_exists hy N.normal hν hβ'
  rw [hpush _ _ (Session4.restrictProper hy hr),← hpush _ _ hD]
  exact (ampleConeCriterion _ hproj N.normal _ (ampleReal hamp)).mp hamp β hβ' hne

private theorem adjointAmple [IsAlgClosed k] (hy : IsNormal Y.S)
    (hν : ProjectiveOver N.ν) (hπ : Contraction π) (hcomm : π ≫ ρ = N.ν ≫ f.f)
    (hd : 0 < δ) (h : Ample f.f (-Q.divisor)) (ht : H - (δ : ℝ) • Q.divisor ∈ rationalTwists f.f)
    (hr : ProperRestriction N.ν H A) (hc : RCartier A) :
    Ample π (-A) := by
  have ham := ampleAddNef _ f.projective hy _ _
    (ampleScale h (Rat.cast_pos.mpr hd)) (negNef f.projective hy ht)
  rw [smul_neg,neg_sub,sub_eq_add_neg,neg_add_cancel_left] at ham
  exact ampleRestrict f.projective hy hν hπ hcomm ham
    (by simpa using properSmul hr (-1)) (by simpa using realSmul hc (-1))


private theorem qTwist (h : H ∈ rationalTwists f.f) : QCartier H := by
  obtain ⟨m,hm,hc,_⟩ := h
  exact ⟨m,hm,hc⟩

private theorem qAdjoint (hf : QFactorial Y) (ht : H - (δ : ℝ) • Q.divisor ∈ rationalTwists f.f) :
    QCartier H := by
  have h := Branch.addQ (qTwist ht) (rationalCartierScale (hf _ (integralPrime Q)) δ)
  rwa [sub_add_cancel] at h

private theorem qStrict (hf : QFactorial Y) (ht : H + (v : ℝ) • Q.divisor ∈ rationalTwists f.f) :
    QCartier H := by
  have h := Branch.addQ (qTwist ht) (rationalCartierScale (hf _ (integralPrime Q)) (-v))
  rwa [Rat.cast_neg,neg_smul,add_neg_cancel_right] at h

theorem restrictQ (hy : IsNormal Y.S) (hη : N.ν (genericPoint N.T.S) = Q.val)
    (hr : ProperRestriction N.ν H A) (hq : QCartier H) :
    QCartier A := by
  rcases isEmpty_or_nonempty (Prime N.T) with hP|hP
  · rw [show A = 0 from Finsupp.ext fun R => isEmptyElim R]
    exact ⟨1,one_pos,by rw [one_smul]; exact fun _ =>
      ⟨⊤,1,trivial,one_ne_zero,fun R _ => isEmptyElim R⟩⟩
  obtain ⟨P⟩ := hP
  obtain ⟨m,hm,hd⟩ := hq
  refine ⟨m,hm,fun z => ?_⟩
  obtain ⟨V,t,hz,ht⟩ := hd (N.ν z)
  have hQ : Q.val ∈ V := by
    rw [← hη]
    exact (genericPoint_specializes z).mem_open (N.ν ⁻¹ᵁ V).isOpen hz
  obtain ⟨u,hu⟩ := Meeting.restrictEquation hy hη hr hQ P ht
  exact ⟨_,u,hz,hu⟩

theorem effective (hy : IsNormal Y.S) (hη : N.ν (genericPoint N.T.S) = Q.val)
    (hq : QCartier H) (hn : 0 ≤ H) (hz : H Q = 0) :
    ∃ A : Divisor N.T, 0 ≤ A ∧ ProperRestriction N.ν H A ∧ support A = N.ν ⁻¹' support H := by
  obtain ⟨m,hm,hc⟩ := hq
  have hne : N.ν (genericPoint N.T.S) ∉ support (m • H) := by
    rw [hη]
    intro h
    obtain ⟨P,hP,hQ⟩ := Set.mem_iUnion₂.mp h
    obtain rfl := Meeting.primeEq (P := Q) (Q := P) hQ
    exact Finsupp.mem_support_iff.mp hP (by simp [hz])
  obtain ⟨A,_,hr,hpos,himage⟩ := BPF.properEffectiveCartier N.normal hy hc (nsmul_nonneg hn m) hne
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨(m : ℝ)⁻¹ • A, smul_nonneg (inv_pos.mpr hm').le hpos,?_,?_⟩
  · have h := properSmul hr (m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne'] at h
  simpa [support,Finsupp.mem_support_iff,hm.ne',hm'.ne',nsmul_eq_mul] using himage

private theorem relClass (hy : IsNormal Y.S) (hη : N.ν (genericPoint N.T.S) = Q.val)
    (hπ : Contraction π) (hcomm : π ≫ ρ = N.ν ≫ f.f)
    (hd : 0 < δ)
    (ht : G - (δ : ℝ) • Q.divisor ∈ rationalTwists f.f)
    (hu : H + (v : ℝ) • Q.divisor ∈ rationalTwists f.f)
    (hr : ProperRestriction N.ν H A) (hs : ProperRestriction N.ν G F) :
    QRel π A (((v / δ : ℚ) : ℝ) • -F) := by
  have h := (rationalTwists f.f).add_mem hu (rationalScale (s := v/δ) ht)
  have hd' : (δ : ℝ) ≠ 0 := (Rat.cast_pos.mpr hd).ne'
  rw [smul_sub,smul_smul,Rat.cast_div,div_mul_cancel₀ _ hd',add_add_sub_cancel] at h
  change A - ((v / δ : ℚ) : ℝ) • -F ∈ rationalTwists π
  rw [smul_neg,sub_neg_eq_add,Rat.cast_div]
  exact restrictTwist hy hη hπ hcomm h (properLinear hr hs _)


theorem rationalBoundary {D : Divisor X} (hc : IsCanonical K) (hq : QCartier (K+D)) :
    RationalDiv D := by
  intro P
  obtain ⟨a,ha⟩ := integralCanonical hc P
  obtain ⟨b,hb⟩ := rationalOfQCartier hq P
  rw [Finsupp.add_apply,ha] at hb
  exact ⟨b-a,by rw [Rat.cast_sub,Rat.cast_intCast,← hb,add_sub_cancel_left]⟩

private theorem push {b : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hq : QCartier D) (hp : PullsTo b D H) : PushesTo b H D := by
  obtain ⟨J,hJ,_,he⟩ := pullbackExists hx hy b D (qCartierReal hq)
  exact fun P R hR => ((hp R).unique (hJ R) hx).trans (he P R hR)

theorem qMember {D : Divisor X} {M : Mark X} (h : LinEq D M.G) : QCartier D := by
  obtain ⟨s,hs⟩ := h
  have hq := Branch.addQ (show QCartier (D-M.G) from
    ⟨1,one_pos,by rw [one_smul]; exact Adjunction.principalCartier hs⟩) M.rational
  rwa [sub_add_cancel] at hq

private theorem strictFractions {b : Modification Y X} {M : Fin n → Mark X}
    {D : Fin n → Divisor X} {A : Fin n → Divisor Y} {v : Fin n → ℚ}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hq : QCartier (K+B))
    (hQ : G Q = 1) (hh : ∀ R : Prime Y, R ≠ Q → Order.coheight (b.f R.val) = 1)
    (hc : PushesTo b L K) (hp : PullsTo b (K+B) (L+G-(δ : ℝ) • Q.divisor))
    (hu : ∀ i, PullsTo b (D i) (A i + (v i : ℝ) • Q.divisor))
    (hd : ∀ i, LinEq (D i) (M i).G)
    (hf : Fractions B (K+B) (fun i => (M i).G)) : Fractions G (L+G) A := by
  intro m z R
  by_cases hr : Q = R
  · subst R
    exact (Int.fract_lt_one _).le.trans hQ.ge
  let P : Prime X := ⟨_,hh R (Ne.symm hr)⟩
  have hP : (L+G) R = (K+B) P := by
    simpa [Prime.divisor,hr] using push hx hy hq hp P R rfl
  have hB : G R = B P := by
    rw [Finsupp.add_apply,Finsupp.add_apply,hc P R rfl] at hP
    exact add_left_cancel hP
  have hA (i) : A i R = D i P := by
    simpa [Prime.divisor,hr] using push hx hy (qMember (hd i)) (hu i) P R rfl
  choose t ht using hd
  let w : ℤ := ∑ i, z i * ord P (t i)
  have e : (m • (L+G) + ∑ i, z i • A i) R =
      (m • (K+B) + ∑ i, z i • (M i).G) P + (w : ℝ) := by
    simp only [Finsupp.add_apply (m • _) _,Finsupp.smul_apply,zsmul_eq_mul,
      Finset.sum_apply',hP,hA,w,Int.cast_sum,Int.cast_mul,add_assoc]
    rw [← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      have hi := (ht i).2 P
      rw [Finsupp.sub_apply] at hi
      rw [← mul_add,← hi,add_sub_cancel]
  rw [e,Int.fract_add_intCast,hB]
  exact hf m z P


private theorem restrictPrincipal (hy : IsNormal Y.S)
    (hη : N.ν (genericPoint N.T.S) = Q.val)
    (h : LinEq G H) (hg : ProperRestriction N.ν G F) (hh : ProperRestriction N.ν H A) :
    LinEq F A := by
  rcases isEmpty_or_nonempty (Prime N.T) with hP|hP
  · exact ⟨1,one_ne_zero,fun P => isEmptyElim P⟩
  obtain ⟨P⟩ := hP
  obtain ⟨u,hu,hu'⟩ := h
  have hs : ProperRestriction N.ν (G-H) (F-A) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using properLinear hg hh (-1)
  obtain ⟨v,hv,hv'⟩ := Meeting.restrictEquation hy hη hs (U := ⊤) trivial P (m := 1)
    (u := u) (by rw [one_smul]; exact ⟨hu,fun R _ => hu' R⟩)
  rw [one_smul] at hv'
  exact ⟨v,hv,fun R => hv' R trivial⟩

private theorem linStrict {D E C : Divisor X} {b : Modification Y X}
    (hx : IsNormal X.S) (hd : LinEq D C) (he : LinEq E C)
    (hp : PullsTo b D (H + (v : ℝ) • Q.divisor))
    (hp' : PullsTo b E (G + (v : ℝ) • Q.divisor)) : LinEq H G := by
  obtain ⟨s,hs,hs'⟩ := hd
  obtain ⟨t,ht,ht'⟩ := he
  have h : Principal (D-E) (s/t) := by
    refine ⟨div_ne_zero hs ht,fun P => ?_⟩
    unfold ord at *
    rw [Scheme.ord_div _ hs ht,Int.cast_sub,← hs',← ht',
      ← Finsupp.sub_apply,sub_sub_sub_cancel_right]
  refine ⟨b.pull (s/t),(map_ne_zero_iff _ b.pull.injective).mpr h.1,fun R => ?_⟩
  have h' := coeffLinear (hp R) (hp' R) (-1)
  rw [neg_one_smul,← sub_eq_add_neg,neg_one_mul,← sub_eq_add_neg,
    ← Finsupp.sub_apply,add_sub_add_right_eq_sub] at h'
  exact h'.unique (coeffPrincipal h) hx


attribute [local instance] Variety.scalars

private theorem spanMark {D : Fin r → Divisor X} (hx : IsNormal X.S) (j : Fin r)
    (hq : QCartier (D j)) (he : ∀ i, 0 ≤ D i) (hl : ∀ i, LinEq (D i) (D j)) :
    ∃ M : Mark X, M.G = D j ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y),
        ∃ (x : Fin r → ℝ) (d : ℝ), (∀ i, PullbackCoeff a (D i) E (x i)) ∧
          MarkOrder a E M d ∧ ∀ i, d ≤ x i := by
  choose t ht using hl
  let S := Set.range t
  have hn : Submodule.span k S ≠ ⊥ := by
    intro h
    have hm : t j ∈ Submodule.span k S := Submodule.subset_span ⟨j,rfl⟩
    exact (ht j).1 (by simpa [h] using hm)
  have hpos (s : X.F) (hs : s ∈ Submodule.span k S) (h : s ≠ 0)
      (P : Prime X) : 0 ≤ D j P + (ord P s : ℝ) := by
    apply neg_le_iff_add_nonneg'.mp
    refine orderOnSpan hx hx (Modification.identity X) P ?_ s hs h
    rintro _ ⟨i,rfl⟩ _
    change -D j P ≤ (ord P (t i) : ℝ)
    rw [← (ht i).2,Finsupp.sub_apply]
    exact neg_le_sub_iff_le_add.mpr (by simpa using he i P)
  refine ⟨⟨D j, Submodule.span k S, Module.Finite.span_of_finite k (Set.finite_range t),
    hn,hq,hpos⟩,rfl,fun Y hy a E => ?_⟩
  obtain ⟨b,hb⟩ := (pullbackCoeffUnique hx hy a E _ (qCartierReal hq)).exists
  let x := fun i => b + (ord E (a.pull (t i)) : ℝ)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x ⟨j,Finset.mem_univ _⟩
  refine ⟨x,x i,fun l => ?_,⟨b,hb,⟨t i,Submodule.subset_span ⟨i,rfl⟩,(ht i).1,rfl⟩,?_⟩,
    fun l => hi l (Finset.mem_univ _)⟩
  · have h := coeffAdd hb (coeffPrincipal (ht l))
    rw [add_sub_cancel] at h
    exact h
  rintro _ ⟨s,hs,hs',rfl⟩
  rw [add_comm b (ord E (a.pull s) : ℝ),← sub_le_iff_le_add]
  refine orderOnSpan hx hy a E (S := S) ?_ s hs hs'
  rintro _ ⟨l,rfl⟩ _
  rw [sub_le_iff_le_add,add_comm _ b]
  exact hi l (Finset.mem_univ _)


private theorem testRow [IsAlgClosed k] {D : Fin n → Fin r → Divisor X} {M : Fin n → Mark X}
    (h : LC K B) {u : Fin n → ℚ} (hu : ∀ i, 0 ≤ u i) (hr : 0 < r)
    (hl : LC K (B + average u D))
    (hm : ∀ i, ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y),
        ∃ (x : Fin r → ℝ) (d : ℝ), (∀ j, PullbackCoeff a (D i j) E (x j)) ∧
          MarkOrder a E (M i) d ∧ ∀ j, d ≤ x j) :
    TestSystems K B M (fun i => (u i : ℝ)) false := by
  intro Y hy a E
  obtain ⟨e,he,_⟩ := h.2.2 Y hy a E
  obtain ⟨d,hd,hd'⟩ := hl.2.2 Y hy a E
  choose x v hx hv hle using fun i => hm i Y hy a E
  have hp := coeffSum Finset.univ fun i =>
    coeffSmul (coeffSum Finset.univ (hx i)) ((u i : ℝ)/r)
  have hd'' := discUnique hl.2.1 hy hd (discSub he hp)
  rw [hd''] at hd'
  refine ⟨e,v,he,hv,?_⟩
  simp only [Bool.false_eq_true,ite_false]
  refine le_trans ?_ (sub_nonneg.mp hd')
  refine Finset.sum_le_sum fun i _ => ?_
  have hu' := Rat.cast_nonneg (K := ℝ) |>.mpr (hu i)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  calc
    _ = (u i : ℝ)/r * ∑ _ : Fin r, v i := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hle i j)
      (div_nonneg hu' hr'.le)


theorem differentRow [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hr : InRange p Y)
    {D : Fin n → Fin r → Divisor Y} {E : Fin n → Fin r → Divisor N.T}
    {K' Θ : Divisor N.T} {u : Fin n → ℚ} (hu : ∀ i, 0 ≤ u i)
    (h : IsDifferent N L (G-Q.divisor) K' Θ)
    (he : 0 ≤ Θ) (hl : LC L (G + average u D))
    (hz : ∀ i j, D i j Q = 0) (hn : ∀ i j, 0 ≤ E i j)
    (hs : ∀ i j, ProperRestriction N.ν (D i j) (E i j)) :
    LC K' (Θ + average u E) := by
  obtain ⟨h0,J,hJ,hres,hproper⟩ := h
  refine ⟨add_nonneg he (average_nonneg hu hn), subLcDifferent hp hr L
    (G-Q.divisor + average u D) (by rwa [← add_assoc,add_sub_cancel]) N _ _
    ⟨?_,J,hJ,hres,?_⟩⟩
  · rw [Finsupp.add_apply,h0]
    simp [average,Finset.sum_apply',hz]
  rw [← add_assoc,← add_assoc]
  exact properAdd hproper (properAverage hs u)


set_option maxHeartbeats 1200000 in
/-- Restrict all members to the normalization of the exceptional prime.
The linear systems there are generated by the restricted ratios of members. -/
theorem restricted [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hr : InRange p X)
    {D : Fin n → Fin r → Divisor X} {H : Fin n → Fin r → Divisor Y}
    {M : Fin n → Mark X} {w : Fin m → Fin n → ℚ} {v : Fin n → ℚ}
    (hr' : 0 < r) (h : RationalPair K B)
    (hfrac : Fractions B (K+B) (fun i => (M i).G)) (hd : 0 < δ)
    (hu : IsNormal U.S) (hf : QFactorial Y) (hex : Exceptional f Q)
    (hh : ∀ P : Prime Y, P ≠ Q → Order.coheight ((Resolution.compose g f).f P.val) = 1)
    (ha : Ample f.f (-Q.divisor)) (hl : LC L G) (hQ : G Q = 1)
    (hc : PushesTo (Resolution.compose g f) L K)
    (hpull : PullsTo (Resolution.compose g f) (K+B) (L+G-(δ : ℝ) • Q.divisor))
    (hmem : ∀ i j, LinEq (D i j) (M i).G)
    (hH : ∀ i j, 0 ≤ H i j ∧ H i j Q = 0 ∧
      PullsTo (Resolution.compose g f) (D i j) (H i j + (v i : ℝ) • Q.divisor))
    (hw : ∀ j i, 0 ≤ w j i) (hrow : ∀ j, LC L (G + average (w j) H)) :
    ∃ (T Z : Variety k) (π : T.S ⟶ Z.S) (A Θ : Divisor T) (R : Fin n → Mark T),
      topologicalKrullDim T.S + 1 = topologicalKrullDim X.S ∧
      topologicalKrullDim Z.S < topologicalKrullDim T.S ∧
      Contraction π ∧ LC A Θ ∧ RationalDiv Θ ∧ QCartier (A+Θ) ∧ Ample π (-(A+Θ)) ∧
      Fractions Θ (A+Θ) (fun i => (R i).G) ∧
      (∀ i, QRel π (R i).G (((v i / δ : ℚ) : ℝ) • (-(A+Θ)))) ∧
      (∀ j, TestSystems A Θ R (fun i => (w j i : ℝ)) false) ∧
      (∀ i, 0 ≤ (R i).G) ∧
      (r = 1 → ∀ j, LC A (Θ + ∑ i, (w j i : ℝ) • (R i).G)) := by
  let j : Fin r := ⟨0,hr'⟩
  have hx := h.1.1.1
  have hy := hl.2.1.1
  have dy := Meeting.modificationDim (Resolution.compose g f)
  have hrY : InRange p Y := ⟨hr.1,dy ▸ hr.2⟩
  obtain ⟨N,Z,π,ρ,hπ,hcomm,hν,hη,hT,hZ⟩ := stein hy hex
  obtain ⟨A,Θ,hD,hA⟩ := lcAdjunction hp hrY L (G-Q.divisor)
    (by rwa [add_sub_cancel]) (by simp [hQ,Prime.divisor]) N
  obtain ⟨J,hJ,_,hres⟩ := hD.2
  rw [add_assoc,add_sub_cancel] at hres
  have ht := adjointClass hx hu hy h.2.2 hJ hpull
  have hq := restrictQ hy hη hres (qAdjoint hf ht)
  have ham := adjointAmple hy hν hπ hcomm hd ha ht hres (qCartierReal hq)
  have htw i t := relPull hx hu hy (qMember (hmem i t)) (hH i t).2.2
  have hqc i t := qStrict hf (htw i t)
  choose E hn hs _ using fun i t =>
    effective hy hη (hqc i t) (hH i t).1 (hH i t).2.1
  have hlin i t : LinEq (E i t) (E i j) :=
    restrictPrincipal hy hη (linStrict hx (hmem i t) (hmem i j)
      (hH i t).2.2 (hH i j).2.2) (hs i t) (hs i j)
  choose R hR htest using fun i =>
    spanMark N.normal j (restrictQ hy hη (hs i j) (hqc i j)) (hn i) (hlin i)
  refine ⟨N.T,Z,π,A,Θ,R,hT.symm.trans dy,hZ,hπ,hA,
    rationalBoundary hA.2.1.2.1 hq,hq,ham,?_,?_,?_,?_,?_⟩
  · simp only [hR]
    refine Branch.simultaneous (R := fun i => H i j) hp N hl
      (qAdjoint hf (relPull hx hu hy h.2.2 hpull)) hQ hD
      (fun i => ⟨(hH i j).1,hqc i j,(hH i j).2.1,hs i j⟩) ?_
    exact strictFractions hx hy h.2.2 hQ hh hc hpull (fun i => (hH i j).2.2)
      (fun i => hmem i j) hfrac
  · intro i
    rw [hR]
    exact relClass hy hη hπ hcomm hd ht (htw i j) (hs i j) hres
  · intro l
    exact testRow hA (hw l) hr' (differentRow hp hrY (hw l) hD hA.1 (hrow l)
      (fun i t => (hH i t).2.1) hn hs) htest
  · intro i
    rw [hR]
    exact hn i j
  intro he l
  subst r
  have ha := differentRow hp hrY (hw l) hD hA.1 (hrow l)
    (fun i t => (hH i t).2.1) hn hs
  simpa [average,hR,show j = 0 from Subsingleton.elim _ _] using ha

end BCHM.Bounded.Computing
end
