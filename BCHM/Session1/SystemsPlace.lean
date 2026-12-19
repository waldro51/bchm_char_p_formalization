module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsExtract
public import BCHM.Session1.SystemsResolution
public import BCHM.Session1.SystemsPrimitive
public import BCHM.Session4.ExDimension
import BCHM.Session3.GStepsCenter
import BCHM.Session1.SystemsMeeting
import BCHM.Numerical
import BCHM.Session5.MovContractions
import Mathlib.Tactic.Positivity
import BCHM.Session2.ResolutionProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous extraction of a common computing place.
A small model first makes the target rationally factorial. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Computing
open Session1 Graphs
variable {k : Type u} [Field k] {X W U T Y : Variety k} {K B C D : Divisor X}
  {p r m n : ℕ} {δ : ℝ}
theorem discrepancyMix [IsAlgClosed k] (hk : KltPair K B) (hl : LC K C)
    (hw : IsNormal W.S) (a : Modification W X) (E : Prime W) {d g : ℝ}
    (h : LogDiscrepancy a K B E d) (h' : LogDiscrepancy a K C E g) (s : ℝ) :
    LogDiscrepancy a K (s • B + (1-s) • C) E (s*d+(1-s)*g) := by
  obtain ⟨L,hL,hp,he⟩ := h
  obtain ⟨M,hM,hq,hf⟩ := h'
  obtain rfl := (canonicalLift a hk.1.1 hw K hk.1.2.1).unique ⟨hL,hp⟩ ⟨hM,hq⟩
  refine ⟨L,hL,hp,?_⟩
  have h1 := coeffAdd (coeffSmul he s) (coeffSmul hf (1-s))
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,add_sub_cancel,one_smul,
    show s*(1+L E-d)+(1-s)*(1+L E-g) = 1+L E-(s*d+(1-s)*g) by ring] at h1
  exact h1

private theorem mix [IsAlgClosed k] (hk : KltPair K B) (hl : LC K C)
    (hw : IsNormal W.S) (a : Modification W X) (E : Prime W)
    (hd : LogDiscrepancy a K B E δ) (he : LogDiscrepancy a K C E 0) :
    ∃ A : Divisor X, KltPair K A ∧ ∃ d, LogDiscrepancy a K A E d ∧ d ≤ 1 := by
  obtain ⟨e,he',he''⟩ := discPositive hk hw a E
  have eq := discUnique hk.1 hw hd he''
  rw [eq] at hd
  let s := min 1 (1/e)
  have hs : 0 < s := lt_min one_pos (one_div_pos.mpr he')
  have hs' : 0 ≤ 1-s := sub_nonneg.mpr (min_le_left _ _)
  have hle : s*e ≤ 1 := (le_div_iff₀ he').mp (min_le_right _ _)
  refine ⟨s • B + (1-s) • C,⟨⟨hk.1.1,hk.1.2.1,?_⟩,
    add_nonneg (smul_nonneg hs.le hk.2.1) (smul_nonneg hs' hl.1),?_⟩,_,
    discrepancyMix hk hl hw a E hd he s,by simpa using hle⟩
  · have h1 := realAdd (realSmul hk.1.2.2 s) (realSmul hl.2.1.2.2 (1-s))
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,add_sub_cancel,one_smul] at h1
  intro T ht b
  obtain ⟨L,⟨hL,hp⟩,_⟩ := canonicalLift b hk.1.1 ht K hk.1.2.1
  refine ⟨L,hL,hp,fun F => ?_⟩
  obtain ⟨d,hd,h⟩ := discPositive hk ht b F
  obtain ⟨g,hg,hg'⟩ := hl.2.2 T ht b F
  obtain ⟨M,hM,hq,hf⟩ := discrepancyMix hk hl ht b F h hg s
  obtain rfl := (canonicalLift b hk.1.1 ht K hk.1.2.1).unique ⟨hL,hp⟩ ⟨hM,hq⟩
  exact ⟨_,hf,sub_lt_self _ (add_pos_of_pos_of_nonneg (mul_pos hs hd) (mul_nonneg hs' hg'))⟩

theorem equalCenter {a : Modification W X} {b : Modification Y X}
    (hw : IsNormal W.S) (hy : IsNormal Y.S) (E : Prime W) (F : Prime Y)
    (h : ∀ t, ord F (b.pull t) = ord E (a.pull t)) : b.f F.val = a.f E.val := by
  have hv : Divisorial X (fun t => (ord E (a.pull t) : ℝ)) :=
    ⟨W,hw,a,E,1,one_pos,fun t => (one_mul _).symm⟩
  have he : (fun t => (ord F (b.pull t) : ℝ)) = fun t => (ord E (a.pull t) : ℝ) := by
    funext t
    rw [h]
  have hc := primeCenter b hy F
  rw [he] at hc
  exact hv.center_unique hc (primeCenter a hw E)

theorem transfer {a : Modification W X} {b : Modification Y X}
    (hw : IsNormal W.S) (hy : IsNormal Y.S) (E : Prime W) (F : Prime Y)
    (h : ∀ t, ord F (b.pull t) = ord E (a.pull t)) {d : ℝ}
    (hd : PullbackCoeff a D E d) : PullbackCoeff b D F d := by
  obtain ⟨U,m,c,f,he,hf,heq,hval⟩ := hd
  refine ⟨U,m,c,f,?_,hf,heq,?_⟩
  · rw [equalCenter hw hy E F h]
    exact he
  simpa only [h] using hval

theorem eqOfOrders {a : Modification Y X} (hy : IsNormal Y.S) (E F : Prime Y)
    (h : ∀ t, ord F (a.pull t) = ord E (a.pull t)) : F = E := by
  have hv : Divisorial Y (fun t => (ord F t : ℝ)) :=
    ⟨Y,hy,Modification.identity Y,F,1,one_pos,fun _ => (one_mul _).symm⟩
  exact Subtype.ext (hv.center_unique
    (center_of_prime_order hy F one_pos (fun _ => (one_mul _).symm))
    (center_of_prime_order hy E one_pos (fun t => by
      obtain ⟨s,rfl⟩ := a.pull.surjective t
      rw [h,one_mul])))

private theorem extractOne [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (hk : KltPair K B) (hw : IsNormal W.S) (a : Modification W X) (E : Prime W)
    (hex : Exceptional a E) (hd : LogDiscrepancy a K B E δ) (hle : δ ≤ 1) :
    ∃ (U Y : Variety k) (g : Modification U X) (f : Modification Y U) (Q : Prime Y),
      IsNormal U.S ∧ QFactorial U ∧ Small g ∧ IsNormal Y.S ∧ QFactorial Y ∧
      Exceptional f Q ∧ (∀ P, Exceptional f P → P = Q) ∧
      (∀ t, ord Q ((Resolution.compose g f).pull t) = ord E (a.pull t)) := by
  obtain ⟨U,g,J,G,hq,hg,hJ,_,hpp,hext⟩ := markedExtraction pr hd₀ K B hk ∅ (by simp)
  have hu := hg.1.1
  have hs : Small g := by
    intro P
    by_contra h
    obtain ⟨v,hv,_⟩ := hext.2 P h
    exact Finset.notMem_empty v hv
  obtain ⟨T,c,b,ht,hcomm⟩ := commonModel hk.1.1 a g
  obtain ⟨F,hF,_⟩ := c.primeOver hw E
  have he : Exceptional b F := by
    intro h
    let P : Prime U := ⟨_,h⟩
    apply hex
    rw [← hF,← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply]
    exact hs P
  have hδ := (crepantDiscrepancy g b (Resolution.compose a c) hcomm.symm ht K B J G
    hk.1 hg.1 hJ hpp F δ).mpr (onHigher hk.1 hw hd ht c F hF)
  let v : Place U := ⟨T,ht,b,F⟩
  obtain ⟨Y,f,L,A,hq',hL,_,_,_,hex'⟩ := markedExtraction pr ((Meeting.modificationDim g).le.trans hd₀) J G hg {v}
    (by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨he,δ,hδ,hle⟩)
  obtain ⟨Q,hQ⟩ := hex'.1 v (Finset.mem_singleton_self _)
  have hy := hL.1.1
  refine ⟨U,Y,g,f,Q,hu,hq,hs,hy,hq',?_,?_,?_⟩
  · have eq := equalCenter (a := b) (b := f) ht hy F Q hQ
    intro h
    exact he (eq ▸ h)
  · intro P hP
    obtain ⟨v',hv',hP'⟩ := hex'.2 P hP
    obtain rfl := Finset.mem_singleton.mp hv'
    exact eqOfOrders (a := f) hy Q P fun t => (hP' t).trans (hQ t).symm
  intro t
  rw [← g.pull_comp f (Resolution.compose g f) rfl,hQ]
  change ord F (b.pull (g.pull t)) = _
  rw [g.pull_comp b (Resolution.compose a c) hcomm.symm,← a.pull_comp c (Resolution.compose a c) rfl,
    c.ord_pull hw ht F E hF]


section Ample
private theorem negPullNef [IsAlgClosed k] {a : Modification Y X} (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {A : Divisor X} {G : Divisor Y}
    (hq : QCartier A) (hp : PullsTo a A G) : Nef a.f (-G) := by
  obtain ⟨m,hm,hc⟩ := hq
  have ht : BaseTwist a.f (m • G) := by
    apply Meeting.twistOfLocal (NV.contractionOfModification a hx) hy
    intro x
    obtain ⟨V,t,hxV,he⟩ := hc x
    refine ⟨V,a.pull t,hxV,(map_ne_zero_iff _ a.pull.injective).mpr he.1,fun F hF => ?_⟩
    have h := coeffSmul (hp F) (m : ℝ)
    rw [Nat.cast_smul_eq_nsmul] at h
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact h.unique (EquationOn.pullCoeff he _ _ hF) hx
  have hn := numericalOfLinear a.f a.projective hy (-G) 0 (by
    refine ⟨1,fun _ => -(m : ℝ)⁻¹,fun _ => m • G,fun _ => ht,?_⟩
    rw [sub_zero,Finset.univ_unique,Finset.sum_singleton,← Nat.cast_smul_eq_nsmul ℝ,
      neg_smul,inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)])
  apply (nefCurveCriterion a.f a.projective hy _ (by simpa using hn.1)).mpr
  intro C hv
  exact (show degree C (-G) = 0 by simpa using hn.2 C hv).ge

private theorem ampleNef [IsAlgClosed k] {a : Modification Y X} (hy : IsNormal Y.S)
    {D : Divisor Y} (h : Ample a.f D) : Nef a.f D := by
  have hc := ampleReal h
  apply (nefCurveCriterion _ a.projective hy _ hc).mpr
  intro C hv
  by_cases he : C.cls = 0
  · have hz := congrFun he D
    simpa [Curve.cls,hc] using hz.ge
  simpa [Curve.cls,hc] using
    ((ampleConeCriterion _ a.projective hy _ hc).mp h C.cls (curve_mem hv) he).le

theorem ampleScale {π : Y.S ⟶ X.S} {D : Divisor Y} (h : Ample π D)
    {c : ℝ} (hc : 0 < c) : Ample π (c • D) := by
  obtain ⟨r,b,A,hA,rfl⟩ := h
  exact ⟨r,fun i => c*b i,A,fun i => ⟨mul_pos hc (hA i).1,(hA i).2⟩,
    by simp only [Finset.smul_sum,mul_smul]⟩

/-- The unique exceptional prime over a rationally factorial target is anti-ample.
Perturbing the relative polarization ensures strictness in negativity. -/
theorem antiAmple [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hf : QFactorial X) (hg : QFactorial Y)
    (Q : Prime Y) (he : Exceptional a Q) (hu : ∀ P, Exceptional a P → P = Q) :
    Ample a.f (-Q.divisor) := by
  obtain ⟨A,hA,_⟩ := Session1.effectiveAmple hy a.projective
  obtain ⟨D,hD,_⟩ := pushforwardUnique a hx hy A
  obtain ⟨G,hG,_,hpush⟩ := pullbackExists hx hy a D (realCartierOfFactorial hf D)
  have hq : QCartier D := by
    apply hf
    intro P
    obtain ⟨F,hF,_⟩ := a.primeOver hx P
    rw [← hD P F hF]
    exact coeff_integer hA.1 F
  have h := ampleAddNef _ a.projective hy _ _ (ampleOfCartier hA) (negPullNef hx hy hq hG)
  let c := A Q - G Q
  have eq : A + -G = c • Q.divisor := by
    ext F
    by_cases e : Q = F
    · subst F
      simp [Prime.divisor,c,sub_eq_add_neg]
    have hF : Order.coheight (a.f F.val) = 1 := by
      by_contra hn
      exact e (hu F hn).symm
    let P : Prime X := ⟨_,hF⟩
    simp [Prime.divisor,e,hD P F rfl,hpush P F rfl]
  rw [eq] at h
  obtain ⟨ε,hε,hopen⟩ := ampleOpen _ a.projective hy _ _ h (realCartierOfFactorial hg Q.divisor)
  have h' := hopen (ε/2) (by rw [abs_of_pos (by positivity : 0 < ε/2)]; linarith)
  rw [← add_smul] at h'
  have hneg : 0 ≤ -((c+ε/2) • Q.divisor) := by
    apply negativity a hx hy _ 0 _ _ le_rfl
    · rw [neg_neg]
      exact ampleNef hy h'
    intro P F hF
    have hne : Q ≠ F := by rintro rfl; exact he (by rw [hF,P.property])
    simp [Prime.divisor,hne]
  have hc : 0 < -c := by
    have hp := hneg Q
    simp [Prime.divisor] at hp
    linarith
  have hi := ampleScale h (inv_pos.mpr hc)
  rwa [inv_neg,neg_smul,inv_smul_smul₀ (show c ≠ 0 by linarith)] at hi
end Ample

section Crepant
variable {a : Modification W X} {b : Modification Y X} {E : Prime W} {Q : Prime Y}

/-- The unique exceptional place appears with coefficient one after adding
its discrepancy to the crepant transform. -/
private theorem adjusted [IsAlgClosed k] (hk : KltPair K B) (hw : IsNormal W.S)
    (hd : LogDiscrepancy a K B E δ) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (hu : ∀ P : Prime Y, P ≠ Q → Order.coheight (b.f P.val) = 1)
    (ho : ∀ t, ord Q (b.pull t) = ord E (a.pull t)) :
    ∃ L G : Divisor Y, IsCanonical L ∧ PushesTo b L K ∧
      0 ≤ G ∧ G Q = 1 ∧ PullsTo b (K+B) (L + G - δ • Q.divisor) := by
  obtain ⟨L,⟨hL,hp⟩,_⟩ := canonicalLift b hk.1.1 hy K hk.1.2.1
  obtain ⟨H,hH,hc,hpush⟩ := pullbackExists hk.1.1 hy b _ hk.1.2.2
  have hq : SubPair L (H-L) := ⟨hy,hL,by rw [add_sub_cancel]; exact hc⟩
  have hpr : PullsTo b (K+B) (L+(H-L)) := by rw [add_sub_cancel]; exact hH
  have he := onExtraction hk.1 hw hd hq hp hpr Q ho
  let G := H-L+δ • Q.divisor
  have hg : G Q = 1 := by
    rw [Finsupp.sub_apply] at he
    simp [G,he,Prime.divisor]
  refine ⟨L,G,hL,hp,?_,hg,by rw [add_sub_assoc, show G-δ • Q.divisor = H-L by simp [G]];exact hpr⟩
  intro F
  by_cases e : Q = F
  · rw [← e,hg]
    exact zero_le_one
  let P : Prime X := ⟨_,hu F (Ne.symm e)⟩
  simpa [G,Prime.divisor,e,hpush P F rfl,hp P F rfl] using hk.2.1 P

theorem crepantLC [IsAlgClosed k] {L G : Divisor Y} (h : LC K B) (hy : IsNormal Y.S)
    (hf : QFactorial Y) (hl : IsCanonical L) (hp : PushesTo b L K)
    (hG : 0 ≤ G) (ht : PullsTo b (K+B) (L+G)) : LC L G := by
  have hsub : SubPair L G := ⟨hy,hl,realCartierOfFactorial hf _⟩
  refine ⟨hG,hsub,fun T hn c F => ?_⟩
  obtain ⟨d,hd,hd'⟩ := h.2.2 T hn (Resolution.compose b c) F
  exact ⟨d,(crepantDiscrepancy b c (Resolution.compose b c) rfl hn K B L G h.2.1 hsub hp ht F d).mpr
    hd,hd'⟩

theorem lowerLC [IsAlgClosed k] (h : LC K B) (hf : QFactorial X)
    (hn : 0 ≤ C) (hle : C ≤ B) : LC K C := by
  have hx := h.2.1.1
  refine ⟨hn,⟨hx,h.2.1.2.1,realCartierOfFactorial hf _⟩,fun T ht c F => ?_⟩
  obtain ⟨d,hd,hd'⟩ := h.2.2 T ht c F
  obtain ⟨v,hv,_⟩ := pullbackCoeffUnique hx ht c F (B-C) (realCartierOfFactorial hf _)
  have hv' := coeffNonneg hx ht (realCartierOfFactorial hf _) (sub_nonneg.mpr hle) hv
  have e := discSub hd (coeffSmul hv (-1))
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,sub_neg_eq_add] at e
  exact ⟨_,e,add_nonneg hd' hv'⟩

theorem strictTransform (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (ho : ∀ t, ord Q (b.pull t) = ord E (a.pull t))
    (hD : 0 ≤ D) (hc : RCartier D) {v : ℝ} (hv : PullbackCoeff a D E v) :
    ∃ H : Divisor Y, 0 ≤ H ∧ H Q = 0 ∧ PullsTo b D (H+v • Q.divisor) := by
  obtain ⟨A,hA,_⟩ := pullbackExists hx hy b D hc
  have he : A Q = v := (hA Q).unique (transfer hw hy E Q ho hv) hx
  have hz : (A-v • Q.divisor) Q = 0 := by simp [he,Prime.divisor]
  refine ⟨A-v • Q.divisor,fun F => ?_,hz,by rw [sub_add_cancel]; exact hA⟩
  by_cases e : Q = F
  · subst F; exact hz.ge
  simpa [Prime.divisor,e] using coeffNonneg hx hy hc hD (hA F)

end Crepant

section Rows
variable {A : Fin n → Fin r → Divisor X} {w : Fin m → Fin n → ℚ} {v : Fin n → ℚ}
  {a : Modification W X} {E : Prime W} {b : Modification Y X}

def average {V : Type*} [AddCommMonoid V] [Module ℝ V] (u : Fin n → ℚ)
    (A : Fin n → Fin r → V) : V := ∑ i, ((u i : ℝ)/r) • ∑ j, A i j

private theorem averageOrder (hr : 0 < r) {u : Fin n → ℚ}
    (hv : ∀ i j, PullbackCoeff a (A i j) E (v i))
    (he : ∑ i, u i * v i = δ) : PullbackCoeff a (average u A) E δ := by
  have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have h := coeffSum Finset.univ fun i =>
    coeffSmul (coeffSum Finset.univ (hv i)) ((u i : ℝ)/r)
  have hterm (i : Fin n) : (u i : ℝ)/r * ∑ _j : Fin r, (v i : ℝ) = ((u i * v i : ℚ) : ℝ) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Rat.cast_mul]
    field_simp
  simp only [hterm] at h
  rw [← Rat.cast_sum,he] at h
  exact h

theorem average_nonneg {u : Fin n → ℚ} (hu : ∀ i, 0 ≤ u i) (ha : ∀ i j, 0 ≤ A i j) :
    0 ≤ average u A :=
  Finset.sum_nonneg fun i _ => smul_nonneg (div_nonneg
    (Rat.cast_nonneg.mpr (hu i)) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => ha i j)

theorem averagePull (hr : 0 < r) {u : Fin n → ℚ} {Q : Prime Y}
    {H : Fin n → Fin r → Divisor Y} (hv : ∀ i j, PullsTo b (A i j) (H i j + (v i : ℝ) • Q.divisor))
    (he : ∑ i, u i * v i = δ) :
    PullsTo b (average u A) (average u H + δ • Q.divisor) := by
  intro F
  have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have h := coeffSum Finset.univ fun i =>
    coeffSmul (coeffSum Finset.univ fun j => hv i j F) ((u i : ℝ)/r)
  have hterm (i : Fin n) :
      (u i : ℝ)/r * (∑ _j : Fin r, (v i : ℝ) * Q.divisor F) =
      ((u i * v i : ℚ) : ℝ) * Q.divisor F := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Rat.cast_mul]
    field_simp
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,mul_add,hterm] at h
  rw [← Finset.sum_mul,← Rat.cast_sum,he] at h
  simpa only [average,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finset.sum_apply'] using h

set_option maxHeartbeats 900000 in
/-- Extract the single place and simultaneously realize all the rows
as crepant transforms. The residual marks avoid the new unit prime. -/
theorem extractRows [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (hm : 0 < m) (hr' : 0 < r) (h : RationalPair K B) (hw : IsNormal W.S)
    (he : Exceptional a E) (hd : LogDiscrepancy a K B E δ)
    (hn : ∀ i j, 0 ≤ A i j) (hc : ∀ i j, RCartier (A i j))
    (hv : ∀ i j, PullbackCoeff a (A i j) E (v i))
    (hu : ∀ j i, 0 ≤ w j i) (heq : ∀ j, ∑ i, w j i * v i = δ)
    (hl : ∀ j, LC K (B+average (w j) A)) :
    ∃ (U Y : Variety k) (g : Modification U X) (f : Modification Y U)
      (Q : Prime Y) (L G : Divisor Y) (H : Fin n → Fin r → Divisor Y),
      let b := Resolution.compose g f
      IsNormal U.S ∧ Small g ∧ QFactorial Y ∧ Exceptional f Q ∧
      (∀ P : Prime Y, P ≠ Q → Order.coheight (b.f P.val) = 1) ∧
      Ample f.f (-Q.divisor) ∧ LC L G ∧ G Q = 1 ∧ PushesTo b L K ∧
      PullsTo b (K+B) (L+G-δ • Q.divisor) ∧
      (∀ i j, 0 ≤ H i j ∧ H i j Q = 0 ∧ PullsTo b (A i j) (H i j + (v i : ℝ) • Q.divisor)) ∧
      ∀ j, LC L (G + average (w j) H) := by
  let j : Fin m := ⟨0,hm⟩
  have hzero := discSub hd (averageOrder hr' hv (heq j))
  rw [sub_self] at hzero
  obtain ⟨D,hD,d,hd',hle⟩ := mix h.1 (hl j) hw a E hd hzero
  obtain ⟨U,Y,g,f,Q,ht,hq,hs,hy,hf,hex,honly,ho⟩ := extractOne hp hr pr hd₀ hD hw a E he hd' hle
  let b := Resolution.compose g f
  have hu' (P : Prime Y) (hne : P ≠ Q) : Order.coheight (b.f P.val) = 1 := by
    have hP : Order.coheight (f.f P.val) = 1 := by
      by_contra hn
      exact hne (honly P hn)
    exact hs ⟨_,hP⟩
  obtain ⟨L,G,hL,hpush,hG,hQ,hadj⟩ := adjusted h.1 hw hd hy hf hu' ho
  choose H hH hH' hpull using fun i l =>
    strictTransform h.1.1.1 hw hy ho (hn i l) (hc i l) (hv i l)
  have hrow (t : Fin m) : LC L (G+average (w t) H) := by
    apply crepantLC (hl t) hy hf hL hpush (add_nonneg hG (average_nonneg (hu t) hH))
    intro F
    rw [← add_assoc,← add_assoc]
    have hsum := coeffAdd (hadj F) (averagePull hr' hpull (heq t) F)
    rw [← Finsupp.add_apply,sub_add_add_cancel] at hsum
    exact hsum
  exact ⟨U,Y,g,f,Q,L,G,H,ht,hs,hf,hex,hu',antiAmple f ht hy hq hf Q hex honly,
    lowerLC (hrow j) hf hG (le_add_of_nonneg_right (average_nonneg (hu j) hH)),
    hQ,hpush,hadj,fun i l => ⟨hH i l,hH' i l,hpull i l⟩,hrow⟩
end Rows

end BCHM.Bounded.Computing
end
