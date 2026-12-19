module

public import BCHM.Session1.SystemsVerticalExtract
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsResolution
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsOpenRows
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.Restriction
import BCHM.Session1.Linear
import BCHM.Session1.ChartClearing
public import BCHM.Session3.OpenModel
import BCHM.Session3.FlipPositivity
import BCHM.Session3.OpenDiscrepancy
public import BCHM.Session3.FlipOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session3.GStepsSupport
import BCHM.Session4.OpenMargin
import BCHM.Session5.MovContractions
import BCHM.Numerical
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take the lc threshold over the generic point of a divisor of the
base. A computing place of discrepancy zero is allowed from the start. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Vertical
open Marked Session1
variable {k : Type u} [Field k] {U X Y W : Variety k}
    {π : X.S ⟶ U.S} {K C H : Divisor X} {p : ℕ}
    {a : Modification W X} {E : Prime W} {D : Prime U}

def Cut (D : Prime U) : Prop :=
  ∃ s : Γ(U.S,⊤), (U.S.basicOpen s : Set U.S) = D.locusᶜ

theorem outside (D : Prime U) : genericPoint U.S ∉ D.locus := by
  intro hη
  have he := ((specializes_iff_mem_closure.mpr hη).antisymm (genericPoint_specializes _)).eq
  have h := D.property
  rw [he,show Order.coheight (genericPoint U.S) = 0 from Order.coheight_top _] at h
  exact zero_ne_one h

theorem Cut.effective (hd : Cut D) (hx : IsNormal X.S) (hf : Contraction π) :
    ∃ H : Divisor X, BaseTwist π H ∧ 0 ≤ H ∧ support H = π ⁻¹' D.locus ∧
      ∀ P : Prime X, π P.val ∈ D.locus → 1 ≤ H P := by
  obtain ⟨s,hs⟩ := hd
  let r := π.app ⊤ s
  let V := π ⁻¹ᵁ (⊤ : U.S.Opens)
  have hV (x : X.S) : x ∈ V := show π x ∈ (⊤ : U.S.Opens) from trivial
  have h (x : X.S) : x ∈ X.S.basicOpen r ↔ π x ∉ D.locus := by
    unfold r
    rw [← Scheme.preimage_basicOpen]
    change π x ∈ (U.S.basicOpen s : Set U.S) ↔ _
    rw [hs]; rfl
  obtain ⟨x,hx'⟩ := hf.2.2.1 (genericPoint U.S)
  have hmem : x ∈ X.S.basicOpen r := (h x).mpr (by rw [hx']; exact outside D)
  have : Nonempty V := ⟨⟨x,hV x⟩⟩
  let z : X.F := X.S.germToFunctionField V r
  have hz : z ≠ 0 := by
    unfold z
    rw [← X.S.algebraMap_germ_eq_germToFunctionField (hV x)]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen r x (hV x)).mp hmem).ne_zero
  obtain ⟨H,hH,_⟩ := principalExists z hz
  have hpos (P : Prime X) (hp : π P.val ∈ D.locus) : 1 ≤ H P := by
    rw [hH.2]
    have := primeStalkDVR hx P
    have hn := hz
    unfold z at hn ⊢
    rw [← X.S.algebraMap_germ_eq_germToFunctionField (hV P.val)] at hn ⊢
    have hg : X.S.presheaf.germ V P.val (hV _) r ≠ 0 := fun h => hn (by rw [h,map_zero])
    have ho := (Scheme.mem_maximalIdeal_iff_one_le_ord hg).mp
      (fun hu => (h _).mp ((X.S.mem_basicOpen r P.val (hV _)).mpr hu) hp)
    exact_mod_cast ho
  have hn (P : Prime X) (hp : π P.val ∉ D.locus) : H P = 0 := by
    rw [hH.2]
    unfold z ord
    rw [← X.S.algebraMap_germ_eq_germToFunctionField (hV P.val),
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen r P.val (hV _)).mp
        ((h _).mpr hp)),Int.cast_zero]
  refine ⟨H,Meeting.twistOfLocal hf hx (fun _ => ⟨⊤,z,trivial,hz,fun P _ => hH.2 P⟩),
    fun P => ?_,?_,hpos⟩
  · by_cases hp : π P.val ∈ D.locus
    · exact zero_le_one.trans (hpos P hp)
    exact (hn P hp).ge
  ext y
  constructor
  · intro hy
    obtain ⟨P,hP,hpy⟩ := Set.mem_iUnion₂.mp hy
    exact ((specializes_iff_mem_closure.mpr hpy).map π.continuous).mem_closed isClosed_closure
      (by_contra fun hp => Finsupp.mem_support_iff.mp hP (hn P hp))
  intro hy
  by_contra hbad
  let T : X.S.Opens := ⟨(support H)ᶜ,(isClosed_biUnion_finset fun _ _ => isClosed_closure).isOpen_compl⟩
  obtain ⟨u,hu,he⟩ := germ_unit_of_order_zero hx (show y ∈ T from hbad) z hz (fun P hp => by
    have he : H P = 0 := Finsupp.notMem_support_iff.mp fun hP => hp
      (Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure (Set.mem_singleton _)⟩)
    exact Int.cast_eq_zero (α := ℝ) |>.mp ((hH.2 P).symm.trans he))
  have hu' : X.S.presheaf.germ V y (hV _) r = u :=
    FaithfulSMul.algebraMap_injective _ X.S.functionField
      ((X.S.algebraMap_germ_eq_germToFunctionField (hV y) r).trans he.symm)
  exact (h y).mp ((X.S.mem_basicOpen r y (hV _)).mpr (by rwa [hu'])) hy

theorem Cut.baseSection (hd : Cut D) : BaseSection D := by
  intro Y g hy hg
  obtain ⟨H,hH,hn,he,hpos⟩ := hd.effective hy hg
  refine ⟨H,hH,hn,fun P hP => hpos P ?_,fun P hP => ?_⟩
  · rw [hP]; exact subset_closure (Set.mem_singleton _)
  change P.val ∈ g ⁻¹' D.locus
  rw [← he]
  exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hP,subset_closure (Set.mem_singleton _)⟩

theorem firstVertical (hf : Contraction π) (hC : RationalDiv C) (hh : ∀ P, C P ≤ 1)
    (hH : RationalDiv H) (hn : 0 ≤ H) (hs : support H = π ⁻¹' D.locus) :
    ∃ (t : ℚ) (R : Prime X) (V : U.S.Opens), 0 ≤ t ∧ π R.val = D.val ∧ D.val ∈ V ∧
      (C+(t:ℝ) • H) R = 1 ∧ ∀ P : Prime X, π P.val ∈ V → (C+(t:ℝ) • H) P ≤ 1 := by
  have vertical (P : Prime X) (hP : P ∈ H.support) : D.val ⤳ π P.val := by
    apply specializes_iff_mem_closure.mpr
    change P.val ∈ π ⁻¹' D.locus
    rw [← hs]
    exact Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure (Set.mem_singleton _)⟩
  let F := H.support.filter (fun P => π P.val = D.val)
  have hF : F.Nonempty := by
    obtain ⟨x,hx⟩ := hf.2.2.1 D.val
    have hxH : x ∈ support H := by
      rw [hs,Set.mem_preimage,hx]
      exact subset_closure (Set.mem_singleton _)
    obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hxH
    refine ⟨P,Finset.mem_filter.mpr ⟨hP,?_⟩⟩
    have he := (specializes_iff_mem_closure.mpr hx').map π.continuous
    rw [hx] at he
    exact (he.antisymm (vertical _ hP)).eq
  obtain ⟨R,hR,hmin⟩ := Finset.exists_min_image F (fun P => (1-C P)/H P) hF
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hR
  have pos (P) (hP : P ∈ H.support) : 0 < H P :=
    lt_of_le_of_ne (hn P) (Finsupp.mem_support_iff.mp hP).symm
  let J := H.support.filter (fun P => π P.val ≠ D.val)
  let V : U.S.Opens := ⟨⋂ P ∈ J, (closure ({π P.val} : Set U.S))ᶜ,
    isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl⟩
  have hv : D.val ∈ V := by
    refine Set.mem_iInter₂.mpr fun P hP h => ?_
    obtain ⟨hP,hne⟩ := Finset.mem_filter.mp hP
    exact hne ((specializes_iff_mem_closure.mpr h).antisymm (vertical _ hP)).eq
  obtain ⟨a,ha⟩ := hC R
  obtain ⟨b,hb⟩ := hH R
  let t := (1-a)/b
  have ht : (t:ℝ) = (1-C R)/H R := by simp [t,ha,hb]
  refine ⟨t,R,V,Rat.cast_nonneg.mp (by rw [ht]; exact div_nonneg (sub_nonneg.mpr (hh _)) (pos R hr).le),he,hv,?_,?_⟩
  · rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,ht,
      div_mul_cancel₀ _ (pos R hr).ne',add_sub_cancel]
  intro P hP
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,ht]
  by_cases h : P ∈ H.support
  · have heP : π P.val = D.val := by
      by_contra hne
      exact Set.mem_iInter₂.mp hP P (Finset.mem_filter.mpr ⟨h,hne⟩)
        (subset_closure (Set.mem_singleton _))
    exact (le_sub_iff_add_le'.mp ((le_div_iff₀ (pos P h)).mp
      (hmin P (Finset.mem_filter.mpr ⟨h,heP⟩))))
  simpa [Finsupp.notMem_support_iff.mp h] using hh P

variable [IsAlgClosed k] [CharP k p]

def Near (π : X.S ⟶ U.S) (D : Prime U) (K C : Divisor X) : Prop :=
  ∃ (V : U.S.Opens) (B : Divisor X) (W : Variety k) (a : Modification W X)
      (L G : Divisor W) (E : Prime W),
    D.val ∈ V ∧ 0 ≤ B ∧ QRel π (K+B) 0 ∧ (∀ P, Horizontal π P → B P = C P) ∧
    IsNormal W.S ∧ IsCanonical L ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
    (∀ x, SNCAt G x) ∧ (∀ P : Prime W, π (a.f P.val) ∈ V → G P ≤ 1) ∧
    π (a.f E.val) = D.val ∧ G E = 1

set_option maxHeartbeats 1100000 in
theorem genericThreshold (hp : p.Prime) (hf : Contraction π)
    (hc : Completion π K C) (hd : Cut D) : Near π D K C := by
  have hl := hc.2.1
  have hx := hl.2.1.1
  obtain ⟨H,hH,hn,hs,_⟩ := hd.effective hx hf
  have hqH : QCartier H := ⟨1,one_pos,by simpa using hH.1⟩
  have hq : QCartier (K+C) := by
    obtain ⟨m,hm,hc,_⟩ := hc.2.2
    exact ⟨m,hm,by rwa [sub_zero] at hc⟩
  obtain ⟨W,a,L,G,J,hw,hL,hp',hG,hJ,hsnc⟩ :=
    Session3.resolvePencil hp hl.2.1 H (qCartierReal hqH)
  have hrG : RationalDiv G := by
    intro P
    obtain ⟨u,hu⟩ := rationalCoeff hx hw hq (hG P)
    obtain ⟨l,hl⟩ := integralCanonical hL P
    refine ⟨u-l,?_⟩
    rw [Finsupp.add_apply,hl] at hu
    push_cast
    linarith
  have hle (P : Prime W) : G P ≤ 1 := by
    obtain ⟨d,⟨L',hL',hp'',hd⟩,hd'⟩ := hl.2.2 W hw a P
    obtain rfl := (canonicalLift a hx hw K hl.2.1.2.1).unique ⟨hL,hp'⟩ ⟨hL',hp''⟩
    have he := (hG P).unique hd hx
    rw [Finsupp.add_apply] at he
    linarith
  have hs' : support J = (a.f ≫ π) ⁻¹' D.locus := by
    rw [Graphs.pull_support_eq hx hw hqH hn hJ,hs]
    rfl
  have hπ := NV.contractionComp (NV.contractionOfModification a hx) hf
  obtain ⟨t,R,V,ht,hR,hV,he,hall⟩ := firstVertical hπ hrG hle
    (fun P => rationalCoeff hx hw hqH (hJ P)) (effectivePullback a hx hw H J
      (qCartierReal hqH) hn hJ) hs'
  refine ⟨V,C+(t:ℝ) • H,W,a,L,G+(t:ℝ) • J,R,hV,add_nonneg hl.1
    (smul_nonneg (Rat.cast_nonneg.mpr ht) hn),?_,?_,hw,hL,hp',?_,hsnc _,hall,hR,he⟩
  · have ht' : H ∈ rationalTwists π := ⟨1,one_pos,by rwa [one_smul]⟩
    have hu : K+C-0 ∈ rationalTwists π := hc.2.2
    change _ ∈ rationalTwists π
    rw [← add_assoc,sub_zero,← sub_zero (K+C)]
    exact (rationalTwists π).add_mem hu (rationalScale ht')
  · intro P hP
    have hz : H P = 0 := by
      by_contra hne
      have h' := Graphs.support_of_coeff hne
      rw [hs,Set.mem_preimage,hP] at h'
      exact outside D h'
    simp [hz]
  · simpa only [add_assoc] using pullbackLinear a _ _ _ _ hG hJ (t:ℝ)

open Session3.Open Stacks.Chow

private theorem lcCertified {B : Divisor X} {L G : Divisor W}
    (hx : SubPair K B) (hw : IsNormal W.S) (hL : IsCanonical L)
    (hp : PushesTo a L K) (hG : PullsTo a (K+B) (L+G))
    (hs : ∀ x, SNCAt G x) (hl : ∀ P, G P ≤ 1) : SubLC K B := by
  have h' : SubPair L G := by
    obtain ⟨J,hJ,hc,_⟩ := pullbackExists hx.1 hw a _ hx.2.2
    have he : L+G = J := Finsupp.ext fun P => (hG P).unique (hJ P) hx.1
    exact ⟨hw,hL,he.symm ▸ hc⟩
  have hc := (sncSubLC L G h' hs).mpr hl
  refine ⟨hx,fun Y hy b P => ?_⟩
  obtain ⟨T,c,d,ht,he⟩ := commonModel hx.1 a b
  obtain ⟨Q,hQ⟩ := (d.primeOver hy P).exists
  obtain ⟨u,hu,hpos⟩ := hc.2 T ht c Q
  let e := Resolution.compose a c
  have hd := (crepantDiscrepancy a c e rfl ht K B L G hx h' hp hG Q u).mp hu
  exact ⟨u,discrepancyBelow hx hy ht (a := b) (b := d) he.symm hQ hd,hpos⟩

theorem liftPrime {Y X : Variety k} (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (P : Prime X) (hP : P.val ∈ Set.range i) :
    ∃ Q : Prime Y, prime i Q = P := by
  obtain ⟨y,hy⟩ := hP
  exact ⟨⟨y,by rw [← coheight_eq_of_isOpenImmersion i,hy]; exact P.property⟩,Subtype.ext hy⟩

theorem openRel {T V : Variety k} {f : T.S ⟶ V.S} {B : Divisor X}
    {i : T.S ⟶ X.S} {j : V.S ⟶ U.S} [IsOpenImmersion i]
    (ht : IsNormal T.S) (hf : Contraction f) (he : i ≫ π = f ≫ j)
    (h : QRel π (K+B) 0) : QRel f (divisor i K + divisor i B) 0 := by
  have hh : K+B-0 ∈ rationalTwists π := h
  rw [sub_zero] at hh
  change divisor i K + divisor i B - 0 ∈ rationalTwists f
  rw [sub_zero,show divisor i K + divisor i B = divisor i (K+B) by ext; rfl]
  exact openTwist ht hf he hh

set_option maxHeartbeats 900000 in
private theorem openTest {T Z : Variety k} {B : Divisor X} {L G : Divisor W}
    {i : T.S ⟶ X.S} [IsOpenImmersion i] (hi : i ≫ X.toSpec = T.toSpec)
    (j : Z.S ⟶ W.S) [IsOpenImmersion j] (b : Modification Z T) (he : j ≫ a.f = b.f ≫ i)
    (hx : SubPair (divisor i K) (divisor i B)) (hw : IsNormal W.S)
    (hL : IsCanonical L) (hp : PushesTo a L K) (hG : PullsTo a (K+B) (L+G))
    (hs : ∀ x, SNCAt G x) (hl : ∀ P, divisor j G P ≤ 1) :
    SubLC (divisor i K) (divisor i B) := by
  have hj : j ≫ W.toSpec = Z.toSpec := by
    rw [← a.projective.2,← Category.assoc,he,Category.assoc,hi,b.projective.2]
  have hz := normalOpen j hw
  have hL' := canonical j hj hL
  have hp' : PushesTo b (divisor j L) (divisor i K) := by
    intro P Q hQ
    apply hp (prime i P) (prime j Q)
    change (j ≫ a.f) Q.val = i P.val
    rw [he,Scheme.Hom.comp_apply,hQ]
  refine lcCertified hx hz hL' hp' ?_ (fun x => Session3.Open.snc j x (hs _) (fun _ h => h)) hl
  intro P
  have hd : LogDiscrepancy a K B (prime j P) (1-G (prime j P)) := by
    refine ⟨L,hL,hp,?_⟩
    convert hG (prime j P) using 1
    rw [Finsupp.add_apply]
    ring
  obtain ⟨J,hJ,hpJ,hd'⟩ := discrepancy b a i j hi he hd
  have he' := (canonicalLift b hx.1 hz _ hx.2.1).unique ⟨hJ,hpJ⟩ ⟨hL',hp'⟩
  rw [he'] at hd'
  convert hd' using 1
  simp only [Finsupp.add_apply,coeff]
  ring


set_option maxHeartbeats 1600000 in
theorem Near.shrink (h : Near π D K C) (hf : Contraction π) (hx : IsNormal X.S)
    (hK : IsCanonical K) :
    ∃ (V : U.S.Opens) (hv : (V : Set U.S).Nonempty)
      (ht : ((π ⁻¹ᵁ V) : Set X.S).Nonempty) (D' : Prime (openPart U V hv)),
      prime V.ι D' = D ∧
      Threshold (π ∣_ V) D' (divisor (Y := openPart X _ ht) (π ⁻¹ᵁ V).ι K)
        (divisor (π ⁻¹ᵁ V).ι C) := by
  obtain ⟨V,B,W,a,L,G,E,hV,hn,hq,hh,hw,hL,hp,hG,hs,hl,he,hE⟩ := h
  have hv : (V : Set U.S).Nonempty := ⟨D.val,hV⟩
  have hem : E.val ∈ a.f ⁻¹ᵁ π ⁻¹ᵁ V := show π (a.f E.val) ∈ V by rwa [he]
  have ht : ((π ⁻¹ᵁ V) : Set X.S).Nonempty := ⟨a.f E.val,hem⟩
  have hz : ((a.f ⁻¹ᵁ π ⁻¹ᵁ V) : Set W.S).Nonempty := ⟨E.val,hem⟩
  let R := openPart U V hv
  let T := openPart X _ ht
  let Z := openPart W _ hz
  let i : T.S ⟶ X.S := (π ⁻¹ᵁ V).ι
  let r : R.S ⟶ U.S := V.ι
  let j : Z.S ⟶ W.S := (a.f ⁻¹ᵁ π ⁻¹ᵁ V).ι
  let f : T.S ⟶ R.S := π ∣_ V
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (π ⁻¹ᵁ V).ι)
  have : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (a.f ⁻¹ᵁ π ⁻¹ᵁ V).ι)
  have ht' := normalOpen i hx
  have hz' := normalOpen j hw
  have he' : i ≫ π = f ≫ r := (morphismRestrict_ι π V).symm
  have hf' : Contraction f := contractionOpen hf V hv ht
  have hq' := openRel ht' hf' he' hq
  have hq'' : QCartier (divisor i K + divisor i B) := by
    obtain ⟨m,hm,hc,_⟩ := hq'
    exact ⟨m,hm,by rwa [sub_zero] at hc⟩
  obtain ⟨b,hb⟩ := openModel a _ ht hz
  have hbj : j ≫ a.f = b.f ≫ i := by rw [hb]; exact (morphismRestrict_ι a.f _).symm
  obtain ⟨D',hD'⟩ := liftPrime r D ⟨⟨_,hV⟩,rfl⟩
  obtain ⟨E',hE'⟩ := liftPrime j E ⟨⟨_,hem⟩,rfl⟩
  have hk := canonical i (by rfl) hK
  refine ⟨V,hv,ht,D',hD',divisor i B,Z,b,E',⟨Computing.rationalBoundary hk hq'',
    ⟨fun P => hn (prime i P),?_⟩,hq'⟩,?_,hz',?_,?_⟩
  · refine openTest rfl j b hbj ⟨ht',hk,qCartierReal hq''⟩ hw hL hp hG hs ?_
    intro P
    exact hl (prime j P) P.val.property
  · intro P hP
    apply hh (prime i P)
    change (i ≫ π) P.val = _
    rw [he',Scheme.Hom.comp_apply,show f P.val = _ from hP,genericPoint_eq_of_isOpenImmersion]
  · refine discrepancy b a i j rfl hbj ?_
    rw [hE']
    refine ⟨L,hL,hp,?_⟩
    convert hG E using 1
    rw [Finsupp.add_apply,hE]
    ring
  apply r.isOpenEmbedding.injective
  change (b.f ≫ f ≫ r) E'.val = (prime r D').val
  rw [← he',← Category.assoc,← hbj,Category.assoc,hD']
  change π (a.f (prime j E').val) = D.val
  rwa [hE']


end BCHM.Bounded.Vertical
end
