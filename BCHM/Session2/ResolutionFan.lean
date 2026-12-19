module

public import BCHM.Types.Induction
public import BCHM.Types.Comparison
public import BCHM.Session2.Sections
public import BCHM.Session2.ResolutionStalk
import BCHM.Session5.Vertices
import BCHM.Session5.Principal
import BCHM.Session3.AmpleModels
import BCHM.GraphsSteps
import BCHM.Session3.GStepsFloor
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rank-one descent for the two-floor comparison. Generate opposite
multiples of a numerically trivial divisor using the negative floor.
Their product is a regular function on the affine base. On its unit
locus each of the two sections generates the corresponding multiple. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FanDescent
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W}

private theorem ratInt {A : Divisor X} (h : IntegralDiv A) : RationalDiv A := by
  intro P
  obtain ⟨n,hn⟩ := h P
  exact ⟨n, by simp [hn]⟩

theorem scaled {A : Divisor X} (a : Modification X W)
    (h : Ample a.f A) (r : ℝ) (hr : 0 < r) : Ample a.f (r • A) := by
  obtain ⟨n,c,H,hH,rfl⟩ := h
  exact ⟨n,fun i => r * c i,H,fun i => ⟨mul_pos hr (hH i).1,(hH i).2⟩,
    by simp only [Finset.smul_sum,smul_smul]⟩

theorem ampleTranslate [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (A F : Divisor X) (hA : Ample a.f A) (hF : QPrincipal F) : Ample a.f (A+F) := by
  obtain ⟨m,f,hm,hf⟩ := hF
  have he : RelLinEq a.f F 0 := by
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • F,fun _ => Session5.principalTwist hf a.f,?_⟩
    rw [sub_zero,Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ (by positivity : (m : ℝ) ≠ 0),one_smul]
  have hn := numericalOfLinear a.f a.projective hx _ _ he
  have hr : RCartier F := by simpa using hn.1
  apply ampleAddNef a.f a.projective hx _ _ hA
  exact (nefCurveCriterion a.f a.projective hx _ hr).mpr fun C h =>
    le_of_eq (by simpa using (hn.2 C h).symm)

theorem negativeAdjoint [IsAlgClosed k] (D : TwoFloors X W) :
    Ample D.f.f (-(D.K + (D.S.divisor + D.A.divisor + D.B))) := by
  let F := D.K + D.S.divisor + D.A.divisor + D.B - (D.κ : ℝ) • D.S.divisor
  have hF : QPrincipal (-F) := by
    obtain ⟨m,s,hm,hs,he⟩ := D.adjoint
    refine ⟨m,s⁻¹,hm,inv_ne_zero hs,fun P => ?_⟩
    rw [smul_neg,Finsupp.neg_apply,show (m • F) P = _ from he P]
    simp only [ord,Scheme.ord_inv,Int.cast_neg]
  have ha := scaled D.f D.negative (D.κ : ℝ) (by exact_mod_cast D.pos)
  convert ampleTranslate D.f D.dlt.1.2.1.1 _ _ ha hF using 1
  unfold F
  rw [smul_neg]
  abel

theorem semiOfZero [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (D : TwoFloors X W) {L : Divisor X} (hl : QCartier L)
    (hz : ∀ C : Curve X, C.Vertical D.f.f → degree C L = 0) :
    SemiampleQ D.f.f L := by
  have hx := D.dlt.1.2.1.1
  have hn := (nefCurveCriterion D.f.f D.f.projective hx L
    (realCartierOfFactorial D.factorial _)).mpr fun C h => (hz C h).ge
  have hs : (D.S.divisor + D.A.divisor + D.B) D.S = 1 := by
    simp [Prime.divisor,D.floor.2.1,D.distinct]
  refine Graphs.generateFloorOfThrough hp hd D.factorial dim prior D.f.f D.f.projective _ _ L D.dlt
    D.S hs hl hn ?_ 1 one_pos ?_
  · simpa only [sub_eq_add_neg,add_comm] using
      ampleAddNef D.f.f D.f.projective hx _ _ (negativeAdjoint D) hn
  · simpa [sub_eq_add_neg,add_comm] using
      ampleAddNef D.f.f D.f.projective hx _ _ D.negative hn

private theorem unitOpen (a : Modification X W) (hw : IsNormal W.S) (hx : IsNormal X.S)
    (s : X.F) (hs : s ≠ 0) (x : X.S) (O : W.S.Opens) (ho : a.f x ∈ O)
    (hsec : ∀ P : Prime X, a.f P.val ∈ O → 0 ≤ ord P s)
    (hgen : ∃ U : X.S.Opens, x ∈ U ∧ ∀ P : Prime X, P.val ∈ U → ord P s = 0) :
    ∃ V : W.S.Opens, a.f x ∈ V ∧ V ≤ O ∧ ∀ P : Prime W, P.val ∈ V → ord P (a.pull.symm s) = 0 := by
  have : Nonempty O := ⟨⟨a.f x,ho⟩⟩
  obtain ⟨r,hr⟩ := exists_regular_section hw O (a.pull.symm s) (by
    intro P hp
    obtain ⟨E,he,_⟩ := a.primeOver hw P
    rw [← a.ord_pull hw hx E P he,a.pull.apply_symm_apply]
    exact hsec E (by rwa [he]))
  obtain ⟨U,hu,hg⟩ := hgen
  obtain ⟨u,hu',he⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hx hu s hs hg
  have hgerm (y : W.S) (hy : y ∈ O) : algebraMap (W.S.presheaf.stalk y) W.S.functionField
      (W.S.presheaf.germ O y hy r) = a.pull.symm s :=
    (W.S.algebraMap_germ_eq_germToFunctionField hy r).trans hr
  refine ⟨W.S.basicOpen r,?_,W.S.basicOpen_le r,fun P hP => ?_⟩
  · apply (W.S.mem_basicOpen r _ ho).mpr
    apply isUnit_of_map_unit (a.f.stalkMap x).hom
    have h : a.f.stalkMap x (W.S.presheaf.germ O _ ho r) = u := by
      apply FaithfulSMul.algebraMap_injective _ X.S.functionField
      rw [← Resolution.stalk_comm,hgerm,a.pull.apply_symm_apply,he]
    exact h.symm ▸ hu'
  · rw [← hgerm P.val (W.S.basicOpen_le r hP),ord]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((W.S.mem_basicOpen r _ (W.S.basicOpen_le r hP)).mp hP)

/-- On a small model, generating opposite multiples on the original source
ensures a common Cartier multiple of the corresponding divisor. -/
theorem descentOver (a : Modification X W) (b : Modification Y W)
    (hw : IsNormal W.S) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hb : Small b) (L : Divisor X) (M : Divisor Y)
    (ht : ∀ (P : Prime X) (Q : Prime Y), a.f P.val = b.f Q.val → L P = M Q)
    (hl : SemiampleQ a.f L) (hl' : SemiampleQ a.f (-L)) : QCartier M := by
  obtain ⟨m,hm,_,h⟩ := hl
  obtain ⟨n,hn,_,h'⟩ := hl'
  refine ⟨m,hm,fun y => ?_⟩
  obtain ⟨x,hx'⟩ := Resolution.surjective a (b.f y)
  obtain ⟨O,hO,ho,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f x))
  obtain ⟨s,hs,hs0,U,hu,hg⟩ := h ⟨O,hO⟩ x ho
  obtain ⟨t,ht',ht0,V,hv,hg'⟩ := h' ⟨O,hO⟩ x ho
  let r := s^n * t^m
  have hr := mul_ne_zero (pow_ne_zero n hs0) (pow_ne_zero m ht0)
  let l (P : Prime X) := (ord P s : ℝ) + m * L P
  let l' (P : Prime X) := (ord P t : ℝ) + n * (-L P)
  have hn1 (P : Prime X) (hp : a.f P.val ∈ O) : 0 ≤ l P := by
    simpa [l,nsmul_eq_mul] using (unroundedSectionTest _ _ _ _ hs0).mp hs P hp
  have hn2 (P : Prime X) (hp : a.f P.val ∈ O) : 0 ≤ l' P := by
    simpa [l',nsmul_eq_mul] using (unroundedSectionTest _ _ _ _ ht0).mp ht' P hp
  have he (P : Prime X) : (ord P r : ℝ) = n * l P + m * l' P := by
    unfold r ord
    rw [Scheme.ord_mul (pow_ne_zero _ hs0) (pow_ne_zero _ ht0),Scheme.ord_pow,Scheme.ord_pow]
    unfold l l' ord
    push_cast
    ring
  obtain ⟨A,ha,hle,hA⟩ := unitOpen a hw hx r hr x O ho (fun P hp => by
      have hh : 0 ≤ (ord P r : ℝ) := by
        rw [he]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn1 P hp))
          (mul_nonneg (Nat.cast_nonneg _) (hn2 P hp))
      exact_mod_cast hh)
    ⟨U ⊓ V,⟨hu,hv⟩,fun P hP => by
      have h1 : l P = 0 := by simpa [l,nsmul_eq_mul] using hg P hP.1
      have h2 : l' P = 0 := by simpa [l',nsmul_eq_mul] using hg' P hP.2
      exact (Int.cast_eq_zero (α := ℝ)).mp (by rw [he,h1,h2,mul_zero,mul_zero,zero_add])⟩
  let f := b.pull (a.pull.symm s)
  have hf : f ≠ 0 := (map_ne_zero_iff _ b.pull.injective).mpr
    ((map_ne_zero_iff _ a.pull.symm.injective).mpr hs0)
  refine ⟨b.f ⁻¹ᵁ A,f⁻¹,show b.f y ∈ A by rwa [← hx'],inv_ne_zero hf,fun Q hQ => ?_⟩
  let R : Prime W := ⟨_,hb Q⟩
  obtain ⟨P,hP,_⟩ := a.primeOver hw R
  have hp : a.f P.val ∈ O := by rw [hP]; exact hle hQ
  have h0 := hA R hQ
  rw [← a.ord_pull hw hx P R hP,a.pull.apply_symm_apply] at h0
  have h1 := he P
  rw [h0,Int.cast_zero] at h1
  have hz : l P = 0 := by
    by_contra hne
    have hpos := mul_pos (by positivity : (0 : ℝ) < n) (lt_of_le_of_ne (hn1 P hp) (Ne.symm hne))
    exact (not_lt_of_ge h1.symm.le)
      (add_pos_of_pos_of_nonneg hpos (mul_nonneg (Nat.cast_nonneg _) (hn2 P hp)))
  have ho : ord Q f = ord P s := by
    unfold f
    rw [b.ord_pull hw hy Q R rfl,
      ← a.ord_pull hw hx P R hP,a.pull.apply_symm_apply]
  unfold l at hz
  rw [Finsupp.nsmul_apply,← ht P Q hP,nsmul_eq_mul,ord,Scheme.ord_inv,Int.cast_neg,
    show Y.S.ord f Q.val = _ from ho]
  linarith


theorem descent (a : Modification X W) (b : Modification Y W)
    (hw : IsNormal W.S) (hx : IsNormal X.S) (hy : IsNormal Y.S) (hW : IsAffine W.S)
    (hb : Small b) (L : Divisor X) (M : Divisor Y)
    (ht : ∀ (P : Prime X) (Q : Prime Y), a.f P.val = b.f Q.val → L P = M Q)
    (hl : SemiampleQ a.f L) (hl' : SemiampleQ a.f (-L)) : QCartier M :=
  descentOver a b hw hx hy hb L M ht hl hl'

theorem combineCartier (M G : Divisor Y) (t : ℚ)
    (h : QCartier (M - (t : ℝ) • G)) (hg : QCartier G) : QCartier M := by
  obtain ⟨r,hr,hr'⟩ := h
  obtain ⟨m,hm,hm'⟩ := hg
  refine ⟨(m * t.den) * r, Nat.mul_pos (Nat.mul_pos hm t.den_pos) hr,?_⟩
  have he := cartierAdd (cartierNat hr' (m*t.den)) (cartierNat (cartierInt hm' t.num) r)
  convert he using 1
  ext P
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,
    nsmul_eq_mul,zsmul_eq_mul,smul_eq_mul,Nat.cast_mul]
  have et : (t : ℝ) = (t.num : ℝ) / t.den := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) (Rat.num_div_den t).symm
  rw [et]
  have hden : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  field_simp
  ring

theorem proportionalOver [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (hf : QFactorial X) (S : Prime X) (hs : Ample a.f (-S.divisor))
    (hr : RankOne a.f) (L : Divisor X) (hl : IntegralDiv L) :
    ∃ q : ℚ, ∀ C : Curve X, C.Vertical a.f → degree C (L - (q : ℝ) • S.divisor) = 0 := by
  obtain ⟨H,hH,h0,h⟩ := hr
  have rc := realCartierOfFactorial hf
  obtain ⟨C,hc,hne⟩ : ∃ C : Curve X, C.Vertical a.f ∧ degree C H ≠ 0 := by
    by_contra! hh
    exact h0 ⟨by simpa using hH,fun C hv => by simpa using hh C hv⟩
  have hn : C.cls ≠ 0 := by
    intro h'
    exact hne (by simpa [Curve.cls,hH] using congrFun h' H)
  have hneg := ample_positive a.f a.projective hx hs C.cls (curve_mem hc) hn
  have hs0 : degree C S.divisor ≠ 0 := by
    intro he
    have ht := degree_smul hx C (rc S.divisor) (-1)
    have hle : 0 < degree C (-S.divisor) := by simpa [Curve.cls,rc] using hneg
    simp [he] at ht
    exact hle.ne' ht
  obtain ⟨u,hu⟩ := h L (rc _)
  obtain ⟨v,hv⟩ := h S.divisor (rc _)
  have h1 (E : Curve X) (he : E.Vertical a.f) : degree E L = u * degree E H :=
    (degree_eq hx (rc _) (rc _) hu he).trans (degree_smul hx E hH u)
  have h2 (E : Curve X) (he : E.Vertical a.f) : degree E S.divisor = v * degree E H :=
    (degree_eq hx (rc _) (rc _) hv he).trans (degree_smul hx E hH v)
  obtain ⟨l,he⟩ := Session5.ratDegree hx hf (ratInt hl) C
  obtain ⟨s,he'⟩ := Session5.ratDegree hx hf (ratInt (primeIntegral S)) C
  have hut : u = ((l / s : ℚ) : ℝ) * v := by
    apply mul_right_cancel₀ hne
    rw [mul_assoc,← h1 C hc,← h2 C hc,Rat.cast_div,← he,← he',div_mul_cancel₀ _ hs0]
  refine ⟨l / s,fun E hE => ?_⟩
  rw [sub_eq_add_neg,← neg_smul,
    linearDegree hx E L S.divisor _ (rc _) (rc _),h1 E hE,h2 E hE,hut]
  ring

private theorem proportional [IsAlgClosed k] (D : TwoFloors X W)
    (hr : RankOne D.f.f) (L : Divisor X) (hl : IntegralDiv L) :
    ∃ q : ℚ, ∀ C : Curve X, C.Vertical D.f.f → degree C (L - (q : ℝ) • D.S.divisor) = 0 :=
  proportionalOver D.f D.dlt.1.2.1.1 D.factorial D.S D.negative hr L hl

/-- A small normal model with ample transform of the chosen negative floor
is rationally factorial. -/
theorem factorial [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (D : TwoFloors X W) (hr : RankOne D.f.f)
    (b : Modification Y W) (hy : IsNormal Y.S) (hb : Small b) (G : Divisor Y)
    (hg : ∀ (P : Prime X) (Q : Prime Y), D.f.f P.val = b.f Q.val → D.S.divisor P = G Q)
    (ha : Ample b.f G) : QFactorial Y := by
  have hw := D.contr.2.1
  have hx := D.dlt.1.2.1.1
  have hG : IntegralDiv G := by
    intro Q
    obtain ⟨P,he,_⟩ := D.f.primeOver hw ⟨_,hb Q⟩
    rw [← hg P Q he]
    exact primeIntegral D.S P
  obtain ⟨d,hd',hc⟩ := Session3.Models.ampleMultiple (ratInt hG) ha
  intro M hm
  obtain ⟨F,hF,_⟩ := pushforwardUnique b hw hy M
  let j (P : Prime X) : Prime W := ⟨_,D.small P⟩
  have hj : Function.Injective j := by
    intro P P' he
    exact (D.f.primeOver hw (j P')).unique (congrArg Subtype.val he) rfl
  let L := F.comapDomain j hj.injOn
  have hl (P : Prime X) (Q : Prime Y) (h : D.f.f P.val = b.f Q.val) : L P = M Q :=
    (hF (j P) Q h.symm).symm
  have hi : IntegralDiv L := by
    intro P
    obtain ⟨Q,he,_⟩ := b.primeOver hw (j P)
    rw [hl P Q he.symm]
    exact hm Q
  obtain ⟨q,hq⟩ := proportional D hr L hi
  let U := L - (q : ℝ) • D.S.divisor
  have hrU : RationalDiv U := by
    intro P
    obtain ⟨u,hu⟩ := ratInt hi P
    obtain ⟨v,hv⟩ := ratInt (primeIntegral D.S) P
    exact ⟨u-q*v,by simp [U,hu,hv]⟩
  have hrU' : RationalDiv (-U) := by
    intro P
    obtain ⟨u,hu⟩ := hrU P
    exact ⟨-u,by simp [hu]⟩
  have hpos := semiOfZero hp dim prior hd D (Session5.qcOfRat D.factorial hrU) hq
  have hneg := semiOfZero hp dim prior hd D (Session5.qcOfRat D.factorial hrU') (by
    intro E he
    have he' : degree E U = 0 := hq E he
    simpa [he'] using degree_smul hx E (realCartierOfFactorial D.factorial U) (-1))
  apply combineCartier M G q _ ⟨d,hd',hc.1⟩
  exact descent D.f b hw hx hy D.affine hb U _ (fun P Q he => by
      simp [U,hl P Q he,hg P Q he]) hpos hneg

/-- Reconstruct the flip, including the adjoint ample class, from a
small model where the transform of the first floor is ample. -/
theorem flipOfModel [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (D : TwoFloors X W) (hr : RankOne D.f.f)
    (b : Modification Y W) (hy : IsNormal Y.S) (hb : Small b) (G : Divisor Y)
    (hg : ∀ (P : Prime X) (Q : Prime Y), D.f.f P.val = b.f Q.val → D.S.divisor P = G Q)
    (ha : Ample b.f G) : HasFlip D := by
  have hw := D.contr.2.1
  obtain ⟨Z,a,c,hz,hcomm⟩ := commonModel hw D.f b
  have hbase (z : Z.S) : D.f.f (a.f z) = b.f (c.f z) :=
    congrArg (fun q : Z.S ⟶ W.S => q z) hcomm
  have hn (E : Prime Z) (he : Order.coheight (c.f E.val) = 1) :
      Order.coheight (a.f E.val) = 1 := by
    apply Resolution.coheight_one D.f hw
    rw [hbase]
    exact hb ⟨_,he⟩
  let φ : BirationalContraction D.f.f := ⟨Y,hy,b.f,b.projective,Z,hz,a,c,hcomm,hn⟩
  obtain ⟨m,s,hm,hs⟩ := D.adjoint
  let t := b.pull (D.f.pull.symm s)
  have ht : t ≠ 0 := (map_ne_zero_iff _ b.pull.injective).mpr
    ((map_ne_zero_iff _ D.f.pull.symm.injective).mpr hs.1)
  obtain ⟨F,hF,_⟩ := principalExists t ht
  have hq : QPrincipal ((m : ℝ)⁻¹ • F) := by
    refine ⟨m,t,hm,?_⟩
    rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity : (m : ℝ) ≠ 0),
      one_smul]
  refine ⟨φ,b,(D.κ : ℝ) • G + (m : ℝ)⁻¹ • F,rfl,hb,
    Session3.Models.contractionOfModification b hw,factorial hp dim prior hd D hr b hy hb G hg ha,?_,
    ampleTranslate b hy _ _ (scaled b ha _ (by exact_mod_cast D.pos)) hq⟩
  intro E P Q hP hQ
  have he : D.f.f P.val = b.f Q.val := by
    change a.f E.val = P.val at hP
    change c.f E.val = Q.val at hQ
    rw [← hP,← hQ,hbase]
  have ho : ord Q t = ord P s := by
    let R : Prime W := ⟨_,hb Q⟩
    unfold t
    rw [b.ord_pull hw hy Q R rfl,← D.f.ord_pull hw D.dlt.1.2.1.1 P R he,
      D.f.pull.apply_symm_apply]
  change (D.κ : ℝ) * G Q + (m : ℝ)⁻¹ * F Q =
    (D.K + (D.S.divisor + D.A.divisor + D.B)) P
  rw [hF.2 Q,ho,← hs.2 P,← hg P Q he]
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end BCHM.Comparison.FanDescent
end
end

