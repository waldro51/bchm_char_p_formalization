module

public import BCHM.Session3.ValTransferOpen
public import BCHM.Session3.GStepsCluster
import BCHM.Types.Comparison
import BCHM.Session3.Frames
import BCHM.Session4.StageRestrict
import BCHM.Numerical
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Linarith

/-! # Compatibility of bare charts

A bare chart has rationally principal log canonical class. On a new
chart its crepant transform has no boundary away from the distinguished
prime. The degree on a contracted curve determines the last coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u

namespace BCHM.Graphs
open Session3.Open Comparison Session1
variable {k : Type u} [Field k] {T X W M : Variety k}

private lemma bare_principal (Z : Chart T) : QPrincipal (Z.K + Z.bareBoundary) := by
  obtain ⟨_,m,hm,f,hf⟩ := Z.slope
  refine ⟨m,f,hm,?_⟩
  simpa [Chart.bareBoundary,sub_smul,add_sub_assoc] using hf

private lemma canonical_down [PerfectField k] (a : Modification X W)
    (hw : IsNormal W.S) (hx : IsNormal X.S) {K : Divisor X} (hk : IsCanonical K) :
    ∃ L : Divisor W, IsCanonical L ∧ PushesTo a K L := by
  obtain ⟨Z,hZ⟩ := canonicalExists W hw
  obtain ⟨Y,⟨hY,hp⟩,-⟩ := canonicalLift a hw hx Z hZ
  obtain ⟨u,hu⟩ := canonicalFrames hx K Y hk hY
  obtain ⟨t,rfl⟩ := a.pull.surjective u
  obtain ⟨F,hF,-⟩ := principalExists t ((map_ne_zero_iff _ a.pull.injective).mp hu.1)
  refine ⟨Z+F,hZ.changeFrame hF,fun P E he => ?_⟩
  have h := hu.2 E
  rw [Finsupp.sub_apply,hp P E he,a.ord_pull hw hx E P he] at h
  rw [Finsupp.add_apply,hF.2]
  linarith

private lemma bare_down [PerfectField k] (Z : Chart T) :
    ∃ K : Divisor Z.W, ∃ B : Divisor Z.W, SubPair K B ∧
      PushesTo Z.a Z.K K ∧ PullsTo Z.a (K+B) (Z.K+Z.bareBoundary) ∧
      QPrincipal (K+B) ∧ ∀ P, P ≠ Z.D → B P = 0 := by
  have hs := Z.barePair
  have hw := Z.data.2.2.2.2.2.2.1.2.1
  obtain ⟨K,hK,hk⟩ := canonical_down Z.a hw hs.1 hs.2.1
  obtain ⟨B,hB,_⟩ := pushforwardUnique Z.a hw hs.1 Z.bareBoundary
  obtain ⟨m,t,hm,ht⟩ := bare_principal Z
  obtain ⟨z,rfl⟩ := Z.a.pull.surjective t
  have hz : Principal (m • (K+B)) z := by
    refine ⟨(map_ne_zero_iff _ Z.a.pull.injective).mp ht.1,fun P => ?_⟩
    obtain ⟨E,he⟩ := (Z.a.primeOver hw P).exists
    have h := ht.2 E
    rwa [Finsupp.nsmul_apply,Finsupp.add_apply,hk P E he,hB P E he,
      Z.a.ord_pull hw hs.1 E P he,← Finsupp.add_apply,← Finsupp.nsmul_apply] at h
  have hc : RCartier (K+B) := by
    have hc := realSmul (principal_real_cartier hz) (m:ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at hc
  refine ⟨K,B,⟨hw,hK,hc⟩,hk,?_,⟨m,z,hm,hz⟩,?_⟩
  · intro E
    let P : Prime Z.W := ⟨_,Z.data.2.2.2.2.2.1 E⟩
    obtain ⟨H,hH,_,hpush⟩ := pullbackExists hw hs.1 Z.a _ hc
    have eq : (Z.K + Z.bareBoundary) E = H E := by
      rw [Finsupp.add_apply,hk P E rfl,hB P E rfl,hpush P E rfl,Finsupp.add_apply]
    rw [eq]
    exact hH _
  · intro P hp
    obtain ⟨E,he⟩ := (Z.a.primeOver hw P).exists
    have hne : Z.S ≠ E := by
      rintro rfl
      exact hp (Subtype.ext (he.symm.trans Z.image))
    rw [← hB P E he]
    simp [Chart.bareBoundary,Prime.divisor,hne]

private lemma pull_principal (d : Modification M W) (hw : IsNormal W.S)
    {H : Divisor W} {A : Divisor M} (hH : QPrincipal H) (hA : PullsTo d H A) :
    QPrincipal A := by
  obtain ⟨m,t,hm,ht⟩ := hH
  have hn : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ho (P : Prime W) : H P = (m:ℝ)⁻¹ * (ord P t : ℝ) := by
    rw [← ht.2,Finsupp.nsmul_apply,nsmul_eq_mul,inv_mul_cancel_left₀ hn]
  refine ⟨m,d.pull t,hm,(map_ne_zero _).mpr ht.1,fun E => ?_⟩
  have h : PullbackCoeff d H E ((m:ℝ)⁻¹ * (ord E (d.pull t) : ℝ)) :=
    ⟨⊤,1,fun _ => (m:ℝ)⁻¹,fun _ => t,trivial,fun _ => ht.1,
      fun P _ => by simpa using ho P,by simp⟩
  rw [Finsupp.nsmul_apply,nsmul_eq_mul,(hA E).unique h hw,mul_inv_cancel_left₀ hn]

private lemma restrict_principal (i : X.S ⟶ M.S) [IsOpenImmersion i] [IsDominant i]
    {H : Divisor M} (h : QPrincipal H) : QPrincipal (divisor i H) := by
  obtain ⟨m,t,hm,ht⟩ := h
  refine ⟨m,dominantFunctionFieldMap i t,hm,(map_ne_zero _).mpr ht.1,fun P => ?_⟩
  rw [Finsupp.nsmul_apply,coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  simpa only [Finsupp.nsmul_apply] using! ht.2 (prime i P)

private lemma bare_unique [IsAlgClosed k] (Y : Chart T) {L B : Divisor Y.Y}
    (hL : IsCanonical L) (h : QPrincipal (L+B)) (hB : ∀ P, P ≠ Y.S → B P = 0) :
    B = Y.bareBoundary := by
  have hn := Y.barePair.1
  have rc := realCartierOfFactorial Y.data.1
  obtain ⟨H,_,hne,_⟩ := Y.data.2.2.2.2.2.2.2.1
  have hC : ∃ C : Curve Y.Y, C.Vertical Y.a.f ∧ degree C H ≠ 0 := by
    by_contra! hc
    exact hne ⟨rc _,fun C hv => by simpa using hc C hv⟩
  obtain ⟨C,hv,hC⟩ := hC
  have hc : C.cls ≠ 0 := fun h => hC (by simpa [Curve.cls,rc] using congrFun h H)
  have hp := ample_positive Y.a.f Y.a.projective hn Y.data.2.2.2.2.2.2.2.2.1 _ (curve_mem hv) hc
  have hS : degree C Y.S.divisor ≠ 0 := by
    have he : 0 < degree C (-Y.S.divisor) := by simpa [Curve.cls,rc] using hp
    intro hz
    have hd := degree_smul hn C (rc Y.S.divisor) (-1)
    rw [hz,mul_zero,neg_one_smul] at hd
    exact he.ne' hd
  have zero {D : Divisor Y.Y} (hD : QPrincipal D) : degree C D = 0 := by
    obtain ⟨m,t,hm,ht⟩ := hD
    have ht' := BPF.degreePrincipal hn C ht
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hn C (rc _)] at ht'
    exact (mul_eq_zero.mp ht').resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  have he : B = B Y.S • Y.S.divisor := by
    ext P
    by_cases h : P = Y.S
    · subst P; simp [Prime.divisor]
    simp [Prime.divisor,Ne.symm h,hB P h]
  have h1 := zero h
  have h2 := zero (bare_principal Y)
  obtain ⟨f,hf⟩ := canonicalFrames hn L Y.K hL Y.barePair.2.1
  have h3 := BPF.degreePrincipal hn C hf
  rw [he,linearDegree hn C _ _ _ (rc _) (rc _)] at h1
  rw [Chart.bareBoundary,linearDegree hn C _ _ _ (rc _) (rc _)] at h2
  rw [sub_eq_add_neg,← neg_one_smul ℝ Y.K,linearDegree hn C _ _ _ (rc _) (rc _)] at h3
  have eq : B Y.S = 1-(Y.q:ℝ) := mul_right_cancel₀ hS (by linarith)
  exact he.trans (by rw [eq]; rfl)

private lemma pull_pair_from_bare [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (Z Y : Chart T) (d : Modification M Z.W) (hm : IsNormal M.S)
    (i : Y.Y.S ⟶ M.S) [IsOpenImmersion i] [IsDominant i] (hi : i ≫ M.toSpec = Y.Y.toSpec)
    (hid : ∀ f : T.F, Y.ι f = dominantFunctionFieldMap i (d.pull (Z.a.pull.symm (Z.ι f))))
    (ho : ∀ P : Prime Y.Y, P ≠ Y.S → Order.coheight (d.f (i P.val)) = 1)
    (hD : ∀ P : Prime Y.Y, d.f (i P.val) ≠ Z.D.val) :
    ∀ v s, Y.Q v s → Z.Q v s := by
  obtain ⟨K,B,hs,hk,hZ,hq,hB⟩ := bare_down Z
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift d hs.1 hm _ hs.2.1
  obtain ⟨A,hA,ha,hpush⟩ := pullbackExists hs.1 hm d _ hs.2.2
  let F := A-L
  have he : L+F = A := by rw [add_comm];exact sub_add_cancel _ _
  have hF : SubPair L F := ⟨hm,hL,by rwa [he]⟩
  have hL' := canonical i hi hL
  have hprin : QPrincipal (divisor i L + divisor i F) := by
    rw [show divisor i L + divisor i F = divisor i (L+F) by ext; rfl,he]
    exact restrict_principal i (pull_principal d hs.1 hq hA)
  have hEq : divisor i F = Y.bareBoundary := by
    refine bare_unique Y hL' hprin fun P hP => ?_
    let Q : Prime Z.W := ⟨_,ho P hP⟩
    have hne : Q ≠ Z.D := fun e => hD P (congrArg Subtype.val e)
    rw [coeff,show F = A-L from rfl,Finsupp.sub_apply,hpush Q (prime i P) rfl,
      hl Q (prime i P) rfl,Finsupp.add_apply,hB Q hne,add_zero,sub_self]
  intro v s h
  let w : Z.W.F → ℝ := (v ∘ Z.ι.symm) ∘ Z.a.pull
  have heq (f : M.F) : (v ∘ Y.ι.symm) (dominantFunctionFieldMap i f) =
      (w ∘ d.pull.symm) f := by
    obtain ⟨z,rfl⟩ := d.pull.surjective f
    have he' := hid (Z.ι.symm (Z.a.pull z))
    rw [Z.ι.apply_symm_apply,Z.a.pull.symm_apply_apply] at he'
    simp only [Function.comp_apply,← he',Y.ι.symm_apply_apply,d.pull.symm_apply_apply,w]
  have hY := (Y.q_iff v s).mp h
  have hY' : PairDiscrepancy (divisor i L) (divisor i F) (v ∘ Y.ι.symm) s := by
    rw [hEq]
    have ht : {t | Test (divisor i L) Y.bareBoundary (v ∘ Y.ι.symm) t} =
        {t | Test Y.K Y.bareBoundary (v ∘ Y.ι.symm) t} := by
      ext t
      exact ⟨Test.changeFrame hY.1.1 hL' hY.1.2.1,Test.changeFrame hY.1.1 hY.1.2.1 hL'⟩
    exact ⟨⟨hY.1.1,hL',realCartierOfFactorial Y.data.1 _⟩,hY.2.1,ht.symm ▸ hY.2.2⟩
  have hM := pair_from_open hp i hi hF heq hY'
  have hW := (crepantChange hp hm d K B L F hs hF hl (by rwa [he]) w s).mpr hM
  have hZ' := (crepantChange hp Z.barePair.1 Z.a K B Z.K Z.bareBoundary
    hs Z.barePair hk hZ w s).mp hW
  apply (Z.q_iff v s).mpr
  rwa [show w ∘ Z.a.pull.symm = v ∘ Z.ι.symm by ext f; simp [w]] at hZ'

private lemma prime_from_bare (Z Y : Chart T) (d : Modification M Z.W)
    (i : Y.Y.S ⟶ M.S) [IsOpenImmersion i] [IsDominant i] (hi : i ≫ M.toSpec = Y.Y.toSpec)
    (hid : ∀ f : T.F, Y.ι f = dominantFunctionFieldMap i (d.pull (Z.a.pull.symm (Z.ι f)))) :
    ∀ v, Y.PrimeOrder v → Z.PrimeOrder v := by
  rintro v ⟨U,hU,a,P,r,hr,hv⟩
  obtain ⟨W,b,j,hw,hj,he⟩ := Session3.Open.extend i hi a hU
  have := dominant j
  let c := Resolution.compose d b
  obtain ⟨V,m,n,hV,hc⟩ := commonModel Z.data.2.2.2.2.2.2.1.2.1 Z.a c
  obtain ⟨E,hE⟩ := (n.primeOver hw (prime j P)).exists
  refine ⟨V,hV,m,E,r,hr,fun t => ?_⟩
  have hv' := hv (Y.ι (Z.ι.symm t))
  rw [Function.comp_apply,Y.ι.symm_apply_apply,hid,Z.ι.apply_symm_apply,
    pull_square a b i j he,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at hv'
  have eq := Z.a.pull_comp m (Resolution.compose c n) hc (Z.a.pull.symm t)
  rw [Z.a.pull.apply_symm_apply] at eq
  rw [eq]
  change v (Z.ι.symm t) = r * (ord E (n.pull (c.pull (Z.a.pull.symm t))) : ℝ)
  rw [n.ord_pull hw hV E (prime j P) hE]
  exact hv'

/-- Orders and fixed discrepancies agree on a new bare chart over the
old base whenever its ordinary primes avoid the old distinguished floor. -/
theorem transfer_bare [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (Z Y : Chart T) (d : Modification M Z.W) (hm : IsNormal M.S)
    (i : Y.Y.S ⟶ M.S) [IsOpenImmersion i] [IsDominant i] (hi : i ≫ M.toSpec = Y.Y.toSpec)
    (hid : ∀ f : T.F, Y.ι f = dominantFunctionFieldMap i (d.pull (Z.a.pull.symm (Z.ι f))))
    (ho : ∀ P : Prime Y.Y, P ≠ Y.S → Order.coheight (d.f (i P.val)) = 1)
    (hD : ∀ P : Prime Y.Y, d.f (i P.val) ≠ Z.D.val) :
    (∀ v, Y.PrimeOrder v → Z.PrimeOrder v) ∧ (∀ v s, Y.Q v s → Z.Q v s) :=
  ⟨prime_from_bare Z Y d i hi hid,pull_pair_from_bare hp Z Y d hm i hi hid ho hD⟩

end BCHM.Graphs
end
