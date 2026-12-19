module

public import BCHM.Session3.GStepsSupportRay
public import BCHM.Types.Induction
import BCHM.Session3.GStepsLengthBelow
import BCHM.Session3.GStepsFloor
import BCHM.Session3.SpreadRank
import BCHM.Session1.FrameRelations
import BCHM.Session1.BBDegree
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsOrders
import BCHM.Session2.ResolutionGraph
import BCHM.Session4.Rays
import BCHM.Session5.Twists
import BCHM.Session5.Principal
import BCHM.Session5.NoHorizontal
import BCHM.Session5.Vertices
import BCHM.Bridge
import BCHM.Numerical
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contractions using generation and length only on the fixed source.
The two required inputs follow from the program in one smaller dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}

variable [alg : IsAlgClosed k]
include alg

theorem ample_exists (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hX : QFactorial X) : ∃ H, Ample π H := by
  by_contra! h
  have rc := realCartierOfFactorial hX
  have hz (C : Curve X) (hv : C.Vertical π) (D : Divisor X) : degree C D = 0 := by
    have hn (A : Divisor X) := (nefCurveCriterion π hπ hx A (rc A)).mp
      ⟨rc _, fun B hb => (h B hb).elim⟩ C hv
    have he := Session1.degree_smul hx C (rc D) (-1)
    have ht := hn (-D)
    rw [neg_one_smul, neg_one_mul] at he
    exact le_antisymm (neg_nonneg.mp (he ▸ ht)) (hn D)
  apply h 0
  apply (ampleConeCriterion π hπ hx 0 (rc 0)).mpr
  intro α hα hne
  exfalso
  apply hne
  refine closure_minimal ?_ isClosed_singleton hα
  rintro _ ⟨n, C, c, hv, rfl⟩
  exact Finset.sum_eq_zero fun i _ => by
    have hc : (C i).cls = 0 := by
      funext D
      simp [Curve.cls, rc, hz _ (hv i).1]
    rw [hc, smul_zero]

theorem support_big (len : LengthOn X) (gen : GenerationOn X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ L : Divisor X, QCartier L ∧ Nef π L ∧ SemiampleQ π L ∧ Ample π (L-(K+B)) ∧ Big π L ∧
      ∀ β ∈ Cone π, β L = 0 ↔ OnRay α β := by
  have hx := h.1.2.1.1
  have rc := realCartierOfFactorial hX
  obtain ⟨n, hn, _⟩ := h.1.2.1.2.1
  obtain ⟨C, hv, _, ⟨t, ht, ht'⟩, hpC, -⟩ :=
    len n hn hX π hπ K B h α he hf hnD
  have evalC (D : Divisor X) : degree C D = t * α D := by
    simpa [Curve.cls, rc] using congrFun ht' D
  have ht0 : 0 < t := lt_of_le_of_ne ht (by intro e; rw [evalC, ← e, zero_mul] at hpC; linarith)
  obtain ⟨S, hs, hs'⟩ := hf
  have hsC : degree C S.divisor < 0 := by rw [evalC]; exact mul_neg_of_pos_of_neg ht0 hs'
  have hsQ : QCartier S.divisor := by
    apply hX
    intro P
    by_cases e : S = P
    · exact ⟨1, by simp [Prime.divisor, e]⟩
    · exact ⟨0, by simp [Prime.divisor, e]⟩
  obtain ⟨H, hH⟩ := ample_exists π hπ hx hX
  have heC : Extremal π C.cls := by rw [ht']; exact Session4.scaleExtremal he ht0
  have hcH : 0 < degree C H := by
    simpa [Curve.cls, rc] using
      (ampleConeCriterion π hπ hx H (rc _)).mp hH C.cls heC.1 heC.2.1
  have hnC := neg_pos.mp hpC
  have evalN (D : Divisor X) :
      ((degree C H)⁻¹ • C.cls) D = (degree C H)⁻¹ * degree C D := by
    simp [Curve.cls, rc]
  have hi := isolateFloorOf len hX π hπ K B H h hH _
    (Session4.scaleExtremal heC (inv_pos.mpr hcH))
    ⟨S, hs, by rw [evalN]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hcH) hsC⟩
    (by rw [evalN]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hcH) hnC)
    (by rw [evalN, inv_mul_cancel₀ hcH.ne'])
  obtain ⟨V, ho, hm, hi⟩ := hi
  obtain ⟨L, ε, hl, hnL, ha, hε, hfL, hL⟩ :=
    separateRayAux hx π hπ (K+B) H (rc _) hH C ⟨hv, heC⟩ hnC S hsQ hsC
      ⟨V, ho, hm, fun β hβ heβ hβH =>
        ⟨_, (inv_pos.mpr hcH).le, hi β hβ heβ hβH⟩⟩
  refine ⟨L, hl, hnL, gen hX π hπ K B L h S hs hl hnL ha ε hε hfL, ha, ?_, ?_⟩
  · refine ⟨_,hfL,sub_le_self _ (smul_nonneg (by exact_mod_cast hε.le) ?_)⟩
    intro P
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  intro β hβ
  rw [hL β hβ, ht']
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u*t, mul_nonneg hu ht, (mul_smul _ _ _).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u/t, div_nonneg hu ht, by rw [← mul_smul, div_mul_cancel₀ _ ht0.ne']⟩

omit alg in
theorem twist_before (π : X.S ⟶ Y.S) (j : Y.S ⟶ W.S)
    {D : Divisor X} (h : BaseTwist (π ≫ j) D) : BaseTwist π D := by
  obtain ⟨hd, I, V, f, hV, hf, g, hg, he⟩ := h
  refine ⟨hd, I, fun i => j ⁻¹ᵁ V i, f, j.iSup_preimage_eq_top hV, hf,
    fun i l => Units.map (j.app (V i ⊓ V l)).hom.toMonoidHom (g i l), ?_, he⟩
  intro i l x hx r hr
  have h' := congrArg (j.stalkMap x) (hg i l (j x) hx r hr)
  erw [map_mul, j.germ_stalkMap_apply, j.germ_stalkMap_apply, j.germ_stalkMap_apply] at h'
  exact h'

omit alg in
private theorem identity_twist (hx : IsNormal X.S) {D : Divisor X} (hc : Cartier D) :
    BaseTwist (𝟙 X.S) D := by
  choose V t hv ht he using (fun i => hc i)
  have hn (i j : X.S) : Nonempty (V i ⊓ V j : X.S.Opens) := by
    have hm (x : X.S) : genericPoint X.S ∈ V x :=
      ((genericPoint_spec X.S).mem_open_set_iff (V x).isOpen).mpr ⟨x,trivial,hv x⟩
    exact ⟨⟨_,hm i,hm j⟩⟩
  have hu (i j : X.S) : ∃ u : Γ(X.S, V i ⊓ V j)ˣ,
      X.S.germToFunctionField _ u.val = t i / t j := by
    have h0 (P : Prime X) (hP : P.val ∈ V i ⊓ V j) : ord P (t i / t j) = 0 := by
      rw [ord,Scheme.ord_div _ (ht i) (ht j),sub_eq_zero]
      exact Int.cast_injective (α := ℝ) ((he i P hP.1).symm.trans (he j P hP.2))
    obtain ⟨u,hu,_⟩ := regularInCodimensionOne hx (V i ⊓ V j) (t i / t j)
      (fun P hP => (h0 P hP).ge)
    obtain ⟨w,hw,_⟩ := regularInCodimensionOne hx (V i ⊓ V j) (t i / t j)⁻¹ (by
      intro P hP
      change 0 ≤ Scheme.ord _ _
      rw [Scheme.ord_inv,show Scheme.ord (t i / t j) P.val = 0 from h0 P hP,neg_zero])
    have heq : u*w = 1 := X.S.germToFunctionField_injective _ (by
      rw [map_mul,hu,hw,mul_inv_cancel₀ (div_ne_zero (ht _) (ht _)),map_one])
    exact ⟨⟨u,w,heq,(mul_comm _ _).trans heq⟩,hu⟩
  choose g hg using hu
  refine ⟨hc,X.S,V,t,top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hv x⟩,
    fun i => ⟨ht i,he i⟩,g,?_,?_⟩
  · intro i j x h l hl
    apply IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
    rw [map_mul,X.S.algebraMap_germ_eq_germToFunctionField h,
      X.S.algebraMap_germ_eq_germToFunctionField (U := V j ⊓ V l) ⟨h.2,hl⟩,
      X.S.algebraMap_germ_eq_germToFunctionField (U := V i ⊓ V l) ⟨h.1,hl⟩,
      hg,hg,hg,div_mul_div_cancel₀ (ht j)]
  · intro i j _
    exact hg i j

omit alg in
private theorem twist_of_restriction (a : Modification X Y) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {P : Divisor X} {Q : Divisor Y}
    (hG : RestrictsCartier a.f Q P) : BaseTwist a.f P := by
  obtain ⟨F,hF,hpull⟩ := Session5.upTwist a hy hx (identity_twist hy hG.1)
  rw [Category.comp_id] at hF
  have hres := restrict_basis_pull a hx hy hG.1 hpull
  have hdiff : RestrictsCartier a.f 0 (P-F) := by
    simpa [sub_eq_add_neg] using Session1.restrict_add hG (Session1.restrict_neg hres)
  obtain ⟨s,hs⟩ := Session1.restrict_principal hy hdiff
  have hg := Bounded.twistAdd (Session5.principalTwist hs a.f) hF
  simpa using hg

private theorem degree_zero_iff (a : Modification X Y) (ρ : Y.S ⟶ U.S)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {H : Divisor X} {A : Divisor Y}
    (ha : AmpleCartier ρ A) (hr : RestrictsCartier a.f A H)
    (C : Curve X) (hv : C.Vertical (a.f ≫ ρ)) :
    C.Vertical a.f ↔ degree C H = 0 := by
  have compute (E : Divisor C.T) (he : RestrictsCartier (C.f ≫ a.f) A E) :
      degree C H = E.sum (fun _ x => x) := by
    apply (degreeRestriction C H (Session1.realCartier hr.2.1) hx).2
    exact ⟨1, fun _ => 1, fun _ => H, fun _ => E,
      fun _ => Session1.restrictCartierThrough hy hr he, by simp, by simp⟩
  constructor
  · intro hc
    have hzero : RestrictsCartier (C.f ≫ a.f) A 0 := by
      obtain ⟨O, t, ho, ht, hu⟩ := ha.1 (a.f (C.f (genericPoint C.T.S)))
      refine ⟨ha.1, ?_, t, 1, ⟨O,ho,ht,hu⟩, one_ne_zero, fun P =>
        ⟨t, 1, ⟨O, ?_, ht, hu⟩, ⟨1, by rw [map_one, div_self ht], map_one _⟩,
          one_ne_zero, by simp [ord]⟩⟩
      · exact fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord]⟩
      · change a.f (C.f P.val) ∈ O
        rw [hc _ (genericPoint C.T.S)]
        exact ho
    simpa using compute 0 hzero
  · intro hz
    by_contra hc
    unfold Curve.Vertical at hc
    push Not at hc
    let D : Curve Y := ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ a.f,
      by rw [Category.assoc, a.projective.2, C.overK], hc⟩
    have hd : D.Vertical ρ := hv
    obtain ⟨E, he⟩ := Session1.restrictCartier_exists hy D.f ha.1
    have hpos : 0 < degree C H := by
      rw [compute E he]
      exact Session1.ampleCurveTotal (C := D) hy ha hd he
    exact hpos.ne' hz

private theorem contract_big (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (P : Divisor X) (hq : QCartier P)
    (hs : SemiampleQ π P) (hb : Big π P) :
    ∃ (T : Variety k) (a : Modification X T) (ρ : T.S ⟶ U.S),
      a.f ≫ ρ = π ∧ ProjectiveOver ρ ∧ Contraction a.f ∧
      (∀ C : Curve X, C.Vertical π → (C.Vertical a.f ↔ degree C P = 0)) ∧
      Descends a.f P := by
  have hsa : Semiample π P := by
    refine ⟨1,fun _ => 1,fun _ => P,fun _ => ⟨one_pos,hs⟩,?_⟩
    simpa using RelLinEq.refl π P
  obtain ⟨T,g,ρ,hg,hρ,hcomm,-,hpol⟩ := jointContraction hπ hx P hsa
  obtain ⟨m,A,hm,hA,hr⟩ := hpol hq
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let Q := (m:ℝ)⁻¹ • A
  have hres : Restricts g Q P := by
    refine ⟨1,fun _ => (m:ℝ)⁻¹,fun _ => A,fun _ => m • P,fun _ => hr,by simp [Q],?_⟩
    rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm']
  have hbir := Session5.bigRestrictionBirational hx hg ρ hres (hcomm.symm ▸ hb)
  obtain ⟨a,rfl⟩ := Resolution.modification_of_birational (T := X) (X := T) g hg.1 hbir
  refine ⟨T,a,ρ,hcomm,hρ,hg,fun C hv => ?_,⟨m,hm,twist_of_restriction a hx hg.2.1 hr⟩⟩
  · have hiff := degree_zero_iff a ρ hx hg.2.1 hA hr C (hcomm.symm ▸ hv)
    rwa [← Nat.cast_smul_eq_nsmul ℝ,Session1.degree_smul hx C (Bounded.qCartierReal hq),
      mul_eq_zero,or_iff_right hm'] at hiff

private theorem factorial_of_descent (a : Modification X Y)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hX : QFactorial X)
    (α : CurveClass X) (C : Curve X) (t : ℝ) (ht : 0 < t)
    (hc : ∀ D : Divisor X, degree C D = t * α D)
    (hv : ∀ R : Curve X, R.Vertical a.f → OnRay α R.cls)
    (hd : ∀ D : Divisor X, QCartier D → α D = 0 → Descends a.f D)
    (hsmall : ¬Small a) : QFactorial Y := by
  obtain ⟨P,hP⟩ : ∃ P : Prime X, Exceptional a P := not_forall.mp hsmall
  have rc := realCartierOfFactorial hX
  have hpush (Q : Prime Y) (R : Prime X) (hR : a.f R.val = Q.val) : P.divisor R = 0 := by
    have hne : P ≠ R := by
      rintro rfl
      exact hP (hR.symm ▸ Q.property)
    simp [Prime.divisor,hne]
  have hn : α P.divisor ≠ 0 := by
    intro heq
    have hnef : Nef a.f P.divisor := by
      apply (nefCurveCriterion a.f a.projective hx _ (rc _)).mpr
      intro R hR
      obtain ⟨u,hu,h⟩ := hv R hR
      exact le_of_eq (by simpa [Curve.cls,rc,heq] using (congrFun h P.divisor).symm)
    have hneg := negativity a hy hx (-P.divisor) 0 (by simpa using hnef)
      (fun Q R hR => by simp [hpush Q R hR]) le_rfl P
    simp [Prime.divisor] at hneg
    exact one_pos.not_ge hneg
  intro L hL
  choose s hs using fun Q => (a.primeOver hy Q).exists
  have hinj : Function.Injective s := fun Q R h => Subtype.ext
    ((hs Q).symm.trans ((congrArg (fun J : Prime X => a.f J.val) h).trans (hs R)))
  let F := L.mapDomain s
  have hF (Q : Prime Y) : F (s Q) = L Q := Finsupp.mapDomain_apply_of_injective hinj _ _
  have hFr : RationalDiv F := by
    intro R
    by_cases hR : R ∈ Set.range s
    · obtain ⟨Q,rfl⟩ := hR
      obtain ⟨m,hm⟩ := hL Q
      exact ⟨m,by rw [hF,hm,Rat.cast_intCast]⟩
    exact ⟨0,by rw [show F R = 0 from Finsupp.mapDomain_of_notMem_range _ _ hR,Rat.cast_zero]⟩
  have hPr : RationalDiv P.divisor := by
    intro Q
    by_cases h : P = Q
    · exact ⟨1,by simp [Prime.divisor,h]⟩
    exact ⟨0,by simp [Prime.divisor,h]⟩
  obtain ⟨u,hu⟩ := Session5.ratDegree hx hX hFr C
  obtain ⟨v,hv'⟩ := Session5.ratDegree hx hX hPr C
  let D := F + ((-(u/v) : ℚ):ℝ) • P.divisor
  have hD : RationalDiv D := by
    intro R
    obtain ⟨w,hw⟩ := hFr R
    obtain ⟨z,hz⟩ := hPr R
    exact ⟨w + (-(u/v))*z,by simp [D,hw,hz]⟩
  have hzero : α D = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ht.ne'
    rw [← hc]
    unfold D
    have hv0 : degree C P.divisor ≠ 0 := by rw [hc]; exact mul_ne_zero ht.ne' hn
    rw [linearDegree hx _ _ _ _ (rc _) (rc _),Rat.cast_neg,Rat.cast_div,← hu,← hv',
      neg_mul,div_mul_cancel₀ _ hv0,add_neg_cancel]
  obtain ⟨m,hm,hbase⟩ := hd D (Session5.qcOfRat hX hD) hzero
  have hb : BaseTwist (a.f ≫ 𝟙 Y.S) (m • D) := by simpa using hbase
  obtain ⟨G,hG,hpull⟩ := Session5.downTwist a hy hx hb
  have heq : m • L = G := by
    ext Q
    have hh := Bounded.coeffSource hy hx (Session1.realCartier hG.1) (hpull (s Q)) Q (hs Q)
    simpa [D,hF Q,hpush Q (s Q) (hs Q)] using hh
  exact ⟨m,hm,heq.symm ▸ hG.1⟩

theorem contractFloorOf (len : LengthOn X) (gen : GenerationOn X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ (T : Variety k) (a : Modification X T) (ρ : T.S ⟶ U.S),
      a.f ≫ ρ = π ∧ ProjectiveOver ρ ∧ Contraction a.f ∧ RankOne a.f ∧
      (∀ C : Curve X, C.Vertical π → (C.Vertical a.f ↔ OnRay α C.cls)) ∧
      (∀ P : Divisor X, QCartier P → α P = 0 → Descends a.f P) ∧
      (¬ Small a → QFactorial T) := by
  have hx := h.1.2.1.1
  have rc := realCartierOfFactorial hX
  obtain ⟨n,hn,-⟩ := h.1.2.1.2.1
  obtain ⟨C,hv,_,⟨t,ht,ht'⟩,hpos,_⟩ := len n hn hX π hπ K B h α he hf hnD
  have hdeg (D : Divisor X) : degree C D = t * α D := by
    simpa [Curve.cls,rc] using congrFun ht' D
  have ht0 : 0 < t :=
    lt_of_le_of_ne ht fun e => by rw [hdeg,← e,zero_mul] at hpos; linarith
  obtain ⟨L,hq,_,hsa,_,hbig,hsupp⟩ := support_big len gen hX π hπ K B h α he hf hnD
  obtain ⟨T,a,ρ,ha,hρ,hc,hvert,-⟩ := contract_big π hπ hx L hq hsa hbig
  have curves (D : Curve X) (hvD : D.Vertical π) :
      D.Vertical a.f ↔ OnRay α D.cls := by
    rw [hvert _ hvD,← hsupp D.cls (Session1.curve_mem hvD)]
    simp [Curve.cls,rc]
  have hcomp (D : Curve X) (hvD : D.Vertical a.f) : D.Vertical π := by
    rw [← ha]
    exact fun x y => congrArg ρ (hvD x y)
  have hray (D : Curve X) (hvD : D.Vertical a.f) : OnRay α D.cls :=
    (curves D (hcomp D hvD)).mp hvD
  have hline (D : Curve X) (hvD : D.Vertical a.f) :
      ∃ u : ℝ, ∀ P : Divisor X, degree D P = u * α P := by
    obtain ⟨u,_,hu⟩ := hray D hvD
    exact ⟨u,fun P => by simpa [Curve.cls,rc] using congrFun hu P⟩
  have hrank : RankOne a.f := by
    refine ⟨K+B,rc _,?_,fun D _ => ⟨α D / α (K+B),rc _,fun R hR => ?_⟩⟩
    · intro hzero
      have hcv := (curves C hv).mpr ⟨t,ht,ht'⟩
      have hz : degree C (K+B) = 0 := by simpa using hzero.2 C hcv
      exact (mul_neg_of_pos_of_neg ht0 hnD).ne ((hdeg _).symm.trans hz)
    · obtain ⟨u,hu⟩ := hline R hR
      rw [sub_eq_add_neg,← neg_one_smul ℝ ((α D / α (K+B)) • (K+B)),
        linearDegree hx _ _ _ _ (rc _) (rc _),Session1.degree_smul hx _ (rc _),hu,hu]
      field_simp [hnD.ne]
      <;> ring
  have hamp (P : Divisor X) (hp' : 0 < α P) : Ample a.f P := by
    refine (ampleConeCriterion a.f a.projective hx P (rc _)).mpr fun β hβ hne => ?_
    have hb : β ∈ Cone π := by
      refine closure_mono ?_ hβ
      rintro _ ⟨r,D,c,hD,rfl⟩
      exact ⟨r,D,c,fun i => ⟨hcomp _ (hD i).1,(hD i).2⟩,rfl⟩
    have hz : β L = 0 := by
      refine closure_minimal ?_ (isClosed_eq (continuous_apply L) continuous_const) hβ
      rintro _ ⟨r,D,c,hD,rfl⟩
      change (∑ i, c i • (D i).cls) L = 0
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 := (hsupp _ (Session1.curve_mem (hcomp _ (hD i).1))).mpr (hray _ (hD i).1)
      rw [Pi.smul_apply,smul_eq_mul,h0,mul_zero]
    obtain ⟨u,hu,rfl⟩ := (hsupp β hb).mp hz
    exact mul_pos (lt_of_le_of_ne hu fun e => hne (by rw [← e,zero_smul])) hp'
  have hdesc (P : Divisor X) (hP : QCartier P) (hz : α P = 0) : Descends a.f P := by
    have hzero (R : Curve X) (hR : R.Vertical a.f) : degree R P = 0 := by
      obtain ⟨u,hu⟩ := hline R hR
      rw [hu,hz,mul_zero]
    obtain ⟨S,hs,hneg⟩ := hf
    have hsub (D : Divisor X) (hD : α D < 0) : Ample a.f (P-D) := by
      apply hamp
      simpa [sub_eq_add_neg,hz] using (show 0 < α (P+(-1:ℝ) • D) by
        rw [Session1.cone_linear hx (rc _) (rc _) _ he.1,hz]
        linarith)
    have hnef := (nefCurveCriterion a.f a.projective hx P (rc _)).mpr
      fun R hR => (hzero R hR).ge
    have hgen := gen hX a.f a.projective K B P h S hs hP hnef (hsub _ hnD)
      1 one_pos (by simpa using hsub _ hneg)
    obtain ⟨Y,b,q,hb,hq,hcb,heq,m,hm,htw⟩ := contract_big a.f a.projective hx P hP hgen
      (bigOverBirational a.f a.projective hx a rfl _ (rc _))
    have hcurves (R : Curve X) : R.Vertical a.f ↔ R.Vertical b.f := by
      constructor
      · exact fun hR => (heq R hR).mpr (hzero R hR)
      · intro hR
        rw [← hb]
        exact fun x y => congrArg q (hR x y)
    obtain ⟨i,hi,-⟩ := commonSteinAux a b hc hcb (𝟙 T.S) q (Modification.identity T).projective
      hq ((Category.comp_id _).trans hb.symm) hcurves
    rw [← hi] at htw
    exact ⟨m,hm,twist_before a.f i.hom htw⟩
  exact ⟨T,a,ρ,ha,hρ,hc,hrank,curves,hdesc,
    factorial_of_descent a hx hc.2.1 hX α C t ht0 hdeg hray hdesc⟩

variable {p n : ℕ} [ch : CharP k p]
include ch

theorem lengthOn_of_through (hp : p.Prime) (hd : InRange p X) (hn : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) : LengthOn X := by
  intro U m hm
  obtain rfl : m = n := by exact_mod_cast hm.symm.trans hn
  exact floorLengthOfThrough hp hd hn ih

theorem generationOn_of_through (hp : p.Prime) (hd : InRange p X) (hn : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) : GenerationOn X := by
  intro U hX
  exact generateFloorOfThrough hp hd hX hn ih

theorem supportingDivisorOfThrough (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    (hn : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ L : Divisor X, QCartier L ∧ Nef π L ∧ SemiampleQ π L ∧ Ample π (L-(K+B)) ∧
      ∀ β ∈ Cone π, β L = 0 ↔ OnRay α β := by
  obtain ⟨L,hq,hn,hs,ha,_,hl⟩ := support_big (lengthOn_of_through hp hd hn ih)
    (generationOn_of_through hp hd hn ih) hX π hπ K B h α he hf hnD
  exact ⟨L,hq,hn,hs,ha,hl⟩

theorem contractFloorOfThrough (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    (hn : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ (T : Variety k) (a : Modification X T) (ρ : T.S ⟶ U.S),
      a.f ≫ ρ = π ∧ ProjectiveOver ρ ∧ Contraction a.f ∧ RankOne a.f ∧
      (∀ C : Curve X, C.Vertical π → (C.Vertical a.f ↔ OnRay α C.cls)) ∧
      (∀ P : Divisor X, QCartier P → α P = 0 → Descends a.f P) ∧
      (¬ Small a → QFactorial T) := by
  exact contractFloorOf (lengthOn_of_through hp hd hn ih)
    (generationOn_of_through hp hd hn ih) hX π hπ K B h α he hf hnD

end BCHM.Graphs
end
