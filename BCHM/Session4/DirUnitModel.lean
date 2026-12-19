module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirGeneric
public import BCHM.Session4.DirAvoid
import BCHM.Session3.ValRegular
import BCHM.Session4.Perturb
import BCHM.Session4.NonLocus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BCHM.BasePointFreeStages
import BCHM.Session5.MovContractions
import BCHM.Session4.FibreDimensions
import Mathlib.Topology.JacobsonSpace
public import BCHM.Types.Effective
import BCHM.Session4.ExMarkedModification
import BCHM.Session4.Display
import BCHM.Session4.ExFloorProgram
import BCHM.Session4.ExRayWall
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirRestart
import BCHM.ExceptionalSteps
import BCHM.Session5.Ample
import BCHM.Session5.Twists
import Mathlib.Tactic.Abel
import BCHM.Session4.ExPullback
import BCHM.Session4.Negativity
import BCHM.Session2.DilutionDescent
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.ExFloorFlip
import BCHM.Session4.Lengths

/-! For an arbitrary rational Cartier total floor, a small model
saturating one more selected unit suffices at each step. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {B K : Divisor X}
    {p : ℕ} [InductionBound.{u} p] [CharP k p]

def SaturatingModel (K B : Divisor X) (P : Prime X) : Prop :=
  ∃ (T : Variety k) (a : Modification T X) (L G : Divisor T) (Q : Prime T),
    Small a ∧ QFactorial T ∧ Dlt L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
    a.f Q.val = P.val ∧ ∀ x, a.f x ∈ P.locus → x ∈ Q.locus

private theorem generic_regularity (hp : p.Prime) (hr : InScope p X) (hd : Dlt K B)
    (hsat : ∀ P, B P = 1 → SaturatingModel K B P) (J : Finset (Prime X)) :
    ∀ x : X.S, J.Nonempty → (∀ P ∈ J, B P = 1 ∧ x ∈ P.locus) →
      (∀ y : X.S, y ⤳ x → (∀ P ∈ J, y ∈ P.locus) → y = x) → SNCAt B x := by
  induction J using Finset.induction_on with
  | empty => exact fun _ he => (Finset.not_nonempty_empty he).elim
  | @insert P J hP ih =>
    intro x hj hu hm
    have h := hu _ (Finset.mem_insert_self P J)
    obtain ⟨T,a,L,G,Q,hs,hf,hG,hL,hpull,hQ,hSat⟩ := hsat P h.1
    have hx := hd.1.2.1.1
    have ht := hG.1.2.1.1
    have hr' : InScope p T := ⟨hr.1,by rw [dimensionOfModification a]; exact hr.2⟩
    have hpush : PushesTo a G B := by
      intro R E he
      have hh := NV.pullPush a hx hpull R E he
      rw [Finsupp.add_apply,Finsupp.add_apply,hL R E he] at hh
      exact add_left_cancel hh
    have := isProper_of_isProjectiveMorphism _ a.projective.1
    have hQ' : G Q = 1 := (hpush P Q hQ).trans h.1
    suffices ∃ t : T.S, a.f t = x ∧ Stratum G (closure {t}) by
      obtain ⟨t,rfl,ht'⟩ := this
      obtain ⟨V,hV,hzero⟩ := hd.2
      have hi (y : T.S) (hy : a.f y ∈ V) : IsoAt a.f (a.f y) :=
        smallIsoAt a ht hx hs _ (.inr (hV _ hy).1)
      have hv := generic_mem hp hr' hf hG t ht' (a.f ⁻¹ᵁ V)
        (fun y hy => snc_up a hx hpush y (hi y hy) (hV _ hy)) (by
          intro W hw b E he
          apply hzero W hw (composeModification b a) E
          exact (crepantDiscrepancy a b _ rfl hw K B L G hd.1.2.1 hG.1.2.1 hL hpull E 0).mp he)
      exact hV _ hv
    rcases J.eq_empty_or_nonempty with rfl|hJ
    · refine ⟨Q.val,hQ.trans (hm _ (specializes_iff_mem_closure.mpr h.2) ?_),unit_locus G Q hQ'⟩
      intro R hR
      simp only [Finset.mem_insert,Finset.notMem_empty,or_false] at hR
      subst R
      exact subset_closure rfl
    obtain ⟨z,hz,hzx,hmax⟩ := generization_in (⋂ R ∈ J,R.locus)
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure)
      (x := x) (Set.mem_iInter₂.mpr fun R hR => (hu R (Finset.mem_insert_of_mem hR)).2)
    have h1 (R) (hR : R ∈ J) : B R = 1 ∧ z ∈ R.locus :=
      ⟨(hu R (Finset.mem_insert_of_mem hR)).1,Set.mem_iInter₂.mp hz _ hR⟩
    have h2 (y : X.S) (hy : y ⤳ z) (hy' : ∀ R ∈ J, y ∈ R.locus) : y = z :=
      hmax y (Set.mem_iInter₂.mpr hy') hy
    have hrz := ih z hJ h1 h2
    obtain ⟨w,hw⟩ := Resolution.surjective a z
    have hiw : IsoAt a.f (a.f w) := by rw [hw]; exact smallIsoAt a ht hx hs z (.inr hrz.1)
    have hws : Stratum G (closure {w}) := (stratum_iso a hx hs hpush _ hiw).mpr
      (by rw [hw]; exact stratum_point.mpr ⟨J,hJ,h1,h2⟩)
    obtain ⟨u,hwu,hu'⟩ := lift_specialization _ a.f.isClosedMap w (show a.f w ⤳ x by rwa [hw])
    have huQ := hSat u (by rw [hu']; exact h.2)
    obtain ⟨t,hwt,htu,hmin⟩ := generization_in (closure {w} ∩ Q.locus)
      (isClosed_closure.inter isClosed_closure) ⟨hwu.mem_closure,huQ⟩
    have ht1 := specializes_iff_mem_closure.mpr hwt.1
    have htx : a.f t = x := by
      apply hm _ (by rw [← hu']; exact htu.map a.f.continuous)
      intro R hR
      rcases Finset.mem_insert.mp hR with rfl|hR'
      · have htQ := (specializes_iff_mem_closure.mpr hwt.2).map a.f.continuous
        rw [hQ] at htQ
        exact htQ.mem_closure
      have ht' := ht1.map a.f.continuous
      rw [hw] at ht'
      exact ht'.mem_closed isClosed_closure (h1 R hR').2
    refine ⟨t,htx,?_⟩
    by_cases hwQ : w ∈ Q.locus
    · exact hmin w ⟨subset_closure rfl,hwQ⟩ ht1 ▸ hws
    obtain ⟨n,hn⟩ := dimensionNatural T
    exact supplementary_unit hp n hn hr' hf hG Q w t hQ' hws hwQ ht1 hwt.2
      (fun y hy hy' => hmin y ⟨hy.mem_closure,hy'⟩)

theorem restore_saturated (hp : p.Prime) (hr : InScope p X)
    (hd : Dlt K B) (hq : QCartier (B-Fraction B))
    (hsat : ∀ P, B P = 1 → SaturatingModel K B P) :
    ∃ (T : Variety k) (a : Modification T X) (L G : Divisor T),
      Small a ∧ QFactorial T ∧ Dlt L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
      ∀ x : X.S, Stratum B (closure {x}) ∨ Order.coheight x ≤ 2 → IsoAt a.f x := by
  obtain ⟨T,a,L,G,hs,hf,hG,hL,hpull,hi⟩ := factorialize_floor hp hr hd hq
  refine ⟨T,a,L,G,hs,hf,hG,hL,hpull,fun x hx => hi x (hx.imp_left ?_)⟩
  intro hs'
  obtain ⟨J,hJ,hu,hm⟩ := stratum_point.mp hs'
  exact (generic_regularity hp hr hd hsat J x hJ hu hm).1

end BCHM.Directed
end

/-! Dropping a chosen unit from the strict transform of the boundary.
Every exceptional divisor has strictly positive error on a resolution
preserving the dlt locus. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K B : Divisor X}

theorem unit_display {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : Dlt K B) (P : Prime X) (hP : B P = 1) :
    ∃ (V : Variety k) (a : Modification V X) (L G H J : Divisor V),
      QFactorial V ∧ Dlt L H ∧ PushesTo a L K ∧ PushesTo a H (B-P.divisor) ∧
      PullsTo a (K+B) (L+G) ∧ (∀ Q, Exceptional a Q → G Q < H Q ∧ H Q = 1) ∧
      Cartier J ∧ 0 ≤ J ∧ Ample a.f (-J) ∧ (∀ Q, J Q ≠ 0 ↔ Exceptional a Q) := by
  let : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B,supportClosed B⟩
  have hnot : Z ≠ ⊤ := fun he => genericOutside B (show genericPoint X.S ∈ Z by rw [he]; trivial)
  let M : Markings X :=
    ⟨{Z},fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hnot,∅,by simp,∅,∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion]
  obtain ⟨U,hU,hzero⟩ := h.2
  have hX := h.1.2.1
  have hgood : M.GoodOn U := by
    refine ⟨fun x hx => ?_,by simp [M],by simp [M],by simp [M]⟩
    rw [hM]
    exact strict_of_snc hX.1 B x (hU x hx)
  obtain ⟨W,a,hi,hw,_,_,_,⟨T,hT,hlocus,hstrict⟩,J,hJ,hJe,hJa,hJs⟩ :=
    simultaneousResolution hfrob hX.1 M U hgood
  have hreg : Graphs.Regular W := fun x => (hstrict x).1
  have hf : QFactorial W := fun A hA => ⟨1,one_pos,by simpa using hreg.integralCartier A hA⟩
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift a hX.1 hw K hX.2.1
  obtain ⟨D,hD,hc,hj⟩ := pullbackExists hX.1 hw a _ hX.2.2
  let G := D-L
  have hG : PullsTo a (K+B) (L+G) := by simpa [G] using hD
  have ht (E : Prime W) (R : Prime X) (he : a.f E.val = R.val) : G E = B R := by
    simp [G,hj R E he,hl R E he]
  have he (E : Prime W) : LogDiscrepancy a K B E (1-G E) :=
    ⟨L,hL,hl,by simpa only [Finsupp.add_apply,show 1+L E-(1-G E) = L E+G E by ring] using hG E⟩
  have hle (E : Prime W) : G E ≤ 1 := by
    obtain ⟨d,hd,hd'⟩ := h.1.2.2 W hw a E
    exact sub_nonneg.mp ((discrepancyUnique hX hw (he E) hd).symm ▸ hd')
  have hlt (E : Prime W) (hE : Exceptional a E) : G E < 1 := by
    apply (hle E).lt_of_ne
    intro h1
    have hm := hzero W hw a E (by simpa [h1] using he E)
    exact hE (codim_of_iso a E ⟨U,hm,hi⟩)
  let c (Q : Prime W) := if Exceptional a Q then 1 else if a.f Q.val = P.val then 0 else G Q
  let H : Divisor W := Finsupp.onFinset (J.support ∪ G.support) c (by
    intro Q hQ
    by_cases hex : Exceptional a Q
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ((hJs Q).mpr hex))
    exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by
      intro hz
      exact hQ (by simp [c,hex,hz]))))
  have hval (Q : Prime W) : H Q = c Q := rfl
  have hH : PushesTo a H (B-P.divisor) := by
    intro R Q hR
    have hn : ¬ Exceptional a Q := by simp [Exceptional,hR,R.property]
    by_cases heq : R = P
    · subst R
      simp [hval,c,hn,hR,hP,Prime.divisor]
    simp [hval,c,hn,hR,ht Q R hR,Prime.divisor,Ne.symm heq,show R.val ≠ P.val from fun hh => heq (Subtype.ext hh)]
  have hbounds (Q : Prime W) : 0 ≤ H Q ∧ H Q ≤ 1 := by
    by_cases hex : Exceptional a Q
    · simp [hval,c,hex]
    let R : Prime X := ⟨a.f Q.val,not_not.mp hex⟩
    simp only [hval,c,if_neg hex]
    split
    · simp
    exact ⟨(ht Q R rfl).symm ▸ h.1.1 R,hle Q⟩
  have hsnc (x : W.S) : SNCAt H x := by
    apply sncAtOfStrictAt hw T _ _ x (hstrict x)
    simp only [support,Set.iUnion_subset_iff]
    intro E hE
    apply closure_minimal _ T.isClosed
    rw [Set.singleton_subset_iff]
    by_contra hout
    have hIso : IsoAt a.f (a.f E.val) := by_contra fun hn => hout (hlocus _ hn)
    have hE' := codim_of_iso a E hIso
    let R : Prime X := ⟨_,hE'⟩
    have hn : B R ≠ 0 := by
      intro hz
      exact Finsupp.mem_support_iff.mp hE (by
        simp [hval,c,Exceptional,hE',ht E R rfl,hz])
    apply hout
    apply hT
    rw [hM]
    exact Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr hn,subset_closure (Set.mem_singleton _)⟩
  have hsub : SubPair L H := ⟨hw,hL,realCartierOfFactorial hf _⟩
  have hLC : LC L H := ⟨fun Q => (hbounds Q).1,
    (sncSubLC L H hsub hsnc).mpr (fun Q => (hbounds Q).2)⟩
  refine ⟨W,a,L,G,H,J,hf,⟨hLC,⊤,fun x _ => hsnc x,by simp⟩,hl,hH,hG,?_,hJ,hJe,hJa,hJs⟩
  intro Q hQ
  simpa [hval,c,hQ] using hlt Q hQ

end BCHM.Directed
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {K B : Divisor X}

theorem saturated_by_nef (h : Dlt K B) (P : Prime X)
    (b : Modification Y X) (hs : Small b) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (Q : Prime Y) (hQ : b.f Q.val = P.val) (hn : Nef b.f (-Q.divisor)) :
    SaturatingModel K B P := by
  have hx := h.1.2.1
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift b hx.1 hy K hx.2.1
  obtain ⟨D,hD,_,_⟩ := pullbackExists hx.1 hy b _ hx.2.2
  have hpull : PullsTo b (K+B) (L+(D-L)) := by simpa using hD
  have hg := dlt_small b hy hs h hL hl hpull
  refine ⟨Y,b,L,D-L,Q,hs,hf,hg,hl,hpull,hQ,?_⟩
  have := isProper_of_isProjectiveMorphism b.f b.projective.1
  have hc := NV.contractionOfModification b hx.1
  have hsupp : support Q.divisor = Q.locus := by
    ext y
    simp [support,Prime.divisor]
  have him : P.locus ⊆ b.f '' support Q.divisor := by
    rw [hsupp]
    exact closure_minimal (Set.singleton_subset_iff.mpr ⟨Q.val,subset_closure rfl,hQ⟩)
      (b.f.isClosedMap _ isClosed_closure)
  have he : 0 ≤ Q.divisor := by
    intro F
    simp only [Finsupp.zero_apply,Prime.divisor,Finsupp.single_apply]
    split_ifs <;> norm_num
  have : LocallyOfFiniteType Y.toSpec := Session4.finiteTypeStructure Y
  have : JacobsonSpace Y.S := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  intro y hP
  by_contra hout
  have hne : ((b.f ⁻¹' P.locus) ∩ Q.locusᶜ).Nonempty := ⟨y,hP,hout⟩
  have hloc := (isClosed_closure.preimage b.f.continuous : IsClosed (b.f ⁻¹' P.locus)).isLocallyClosed.inter
    (isClosed_closure.isOpen_compl : IsOpen Q.locusᶜ).isLocallyClosed
  obtain ⟨x,⟨hx',hxQ⟩,hxc⟩ := nonempty_inter_closedPoints hne hloc
  have hb : IsClosed ({b.f x} : Set X.S) := by
    rw [← Set.image_singleton]
    exact b.f.isClosedMap _ hxc
  have hq : QCartier Q.divisor := by
    apply hf
    intro E
    by_cases h : Q = E
    · exact ⟨1,by simp [Prime.divisor,h]⟩
    exact ⟨0,by simp [Prime.divisor,h]⟩
  obtain ⟨z,hz,heq⟩ := him hx'
  have hsat := BPF.supportSaturatedOfConnectedClosedFibre hy hc _ hq he hn _ hb
    (BPF.connectedSingleton hy hc _) ⟨z,heq,hz⟩
  rw [hsupp] at hsat
  exact hxQ (hsat (show x ∈ b.f ⁻¹' {b.f x} from rfl))

end BCHM.Directed
end

/-! To saturate one specified floor prime, contract a resolution with
that prime omitted from the boundary. Adding the full pullback of the
reduced floor represents the class by an effective divisor supported
on the remaining units and exceptional divisors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K B : Divisor X}

theorem unit_model {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (h : Dlt K B) (hq : QCartier (B-Fraction B)) (R : Prime X) (hR : B R = 1) :
    SaturatingModel K B R := by
  obtain ⟨V,a,L,G,H,J,hfac,hDlt,hL,hH,hG,hExc,hJ,hJe,hJa,hJs⟩ :=
    unit_display hp h R hR
  have hx := h.1.2.1.1
  have hbase := h.1.2.1
  have hv := hDlt.1.2.1.1
  have hRan : InScope p V := ⟨hr.1,by rw [dimensionOfModification a]; exact hr.2⟩
  let N := H-G
  have hGpush : PushesTo a G B := by
    intro P Q hP
    have hh := hG.pushesTo hx hv P Q hP
    rw [Finsupp.add_apply,Finsupp.add_apply,hL P Q hP] at hh
    exact add_left_cancel hh
  have hNE (Q : Prime V) (hQ : Exceptional a Q) : 0 < N Q := sub_pos.mpr (hExc Q hQ).1
  have hFloorBase : 0 ≤ B-Fraction B := by
    intro P
    by_cases hp : B P = 1 <;> simp [Fraction,hp]
  obtain ⟨F,hF,_,hFp⟩ := pullbackExists hx hv a _ (realOfQ hq)
  let M := N+F
  have hcoeff (Q : Prime V) : 0 ≤ M Q ∧ (M Q ≠ 0 → H Q = 1) := by
    by_cases he : Exceptional a Q
    · exact ⟨add_nonneg (hNE Q he).le ((hF Q).nonneg hx hFloorBase),fun _ => (hExc Q he).2⟩
    let P : Prime X := ⟨a.f Q.val,not_not.mp he⟩
    by_cases hrp : R = P
    · subst R
      simp [M,N,hH P Q rfl,hGpush P Q rfl,hFp P Q rfl,Prime.divisor,hR,Fraction]
    by_cases hbp : B P = 1 <;>
      simp [M,N,hH P Q rfl,hGpush P Q rfl,hFp P Q rfl,Prime.divisor,hrp,hbp,Fraction]
  have hM : 0 ≤ M := fun Q => (hcoeff Q).1
  obtain ⟨C,m,v,hm,hvPos,hC,hCa,hCRel,hUpper,hDil⟩ :=
    ExceptionalSteps.dltFloorScaling hp L H hDlt hfac J hJ hJa
  let J₀ := m • J
  let I := {Q : Prime V // Q ∈ J.support}
  have hWeight (i : I) : 0 < J₀ i.val := by
    change 0 < (m • J) i.val
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hm) ((hJe i.val).lt_of_ne (Finsupp.mem_support_iff.mp i.property).symm)
  obtain ⟨ε,hε,hReserve⟩ := ExceptionalSteps.reserve (fun i : I => N i.val) (fun i => J₀ i.val) hWeight
  obtain ⟨δ,hδ,hδv⟩ := exists_between (lt_min hε (Rat.cast_pos.mpr hvPos))
  have hδ₀ := hδv.trans_le (min_le_left _ _)
  have hδv₀ := hδv.trans_le (min_le_right _ _)
  have hReserve₀ (Q : Prime V) (hex : Exceptional a Q) : δ*J₀ Q < N Q := by
    have hQ := hNE Q hex
    let i : I := ⟨Q,Finsupp.mem_support_iff.mpr ((hJs Q).mpr hex)⟩
    have hlt : ε < N i.val / J₀ i.val := hReserve {i} _ ⟨i,Set.mem_singleton _,hQ⟩ <| by
      intro j hj
      rw [Set.mem_singleton_iff] at hj
      subst j
      rw [div_mul_cancel₀ _ (hWeight i).ne',sub_self]
    exact (lt_div_iff₀ (hWeight i)).mp (hδ₀.trans hlt)
  let start : Stage X := ⟨V,a.f,a.projective,hfac,L,H+δ • C,C,(hDil δ hδ.le hδv₀.le).1⟩
  have hRaw : start.D-δ • start.C = L+H := by
    change L+(H+δ • C)-δ • C = L+H
    abel
  have hNum : NumEq a.f (start.D-δ • start.C) M := by
    rw [hRaw,NumEq,show L+H-M = L+G-F by dsimp [M,N]; abel]
    exact ⟨realCartierOfFactorial hfac _,fun D hD => degreePullConstant a hx hv D hD
      (realSub hbase.2.2 (realOfQ hq)) (pullsSub a hG hF)⟩
  have hFloor₀ (P : Prime V) (hP : M P ≠ 0) : start.B P = 1 := by
    change (H+δ • C) P = 1
    exact ((hDil δ hδ.le hδv₀.le).2 P).mpr ((hcoeff P).2 hP)
  let upper := (v:ℝ)-δ
  have hUpper₀ : 0 < upper := sub_pos.mpr hδv₀
  have hUpperEq : start.D+upper • start.C = L+H+(v:ℝ) • C := by
    change L+(H+δ • C)+upper • C = _
    rw [add_assoc,add_assoc H,← add_smul,show δ+upper = (v:ℝ) by unfold upper; ring,← add_assoc]
  have hUpperNef : Nef start.π (start.D+upper • start.C) := hUpperEq.symm ▸ Session5.nefOfAmple hUpper
  have hLimit (u : ℝ) (hu : u ∈ Set.Icc 0 upper) :
      Dlt start.K (start.B+u • start.C) ∧ AmpleFraction start.π (start.B+u • start.C) := by
    have hlow : δ ≤ δ+u := le_add_of_nonneg_right hu.1
    have hhi : δ+u ≤ (v:ℝ) := by
      have hh : u ≤ (v:ℝ)-δ := hu.2
      linarith only [hh]
    have hf' := hDil (δ+u) (hδ.le.trans hlow) hhi
    change Dlt L ((H+δ • C)+u • C) ∧ AmpleFraction a.f ((H+δ • C)+u • C)
    rw [add_assoc,← add_smul]
    exact ⟨hf'.1, ExceptionalSteps.shiftedAmpleFraction H C hDlt.1.1 hC hCa hδ hlow hf'.2⟩
  have hControl : 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ε • C ≤ Fraction start.B :=
    ⟨hC,δ,hδ,ExceptionalSteps.shiftedFraction H C hDlt.1.1 hC hδ le_rfl (hDil δ hδ.le hδv₀.le).2⟩
  obtain ⟨φ,L',B',C',_,hFac,_,htL,htB,htC,_,hNef,_,_⟩ :=
    shiftedFloorProgram hp start hRan (primeFloorFlipInput hp X) M δ hδ.le hM hNum hFloor₀ upper hUpper₀ hUpperNef hControl hLimit
  let H' := B'-δ • C'
  have hB' : B' = H'+δ • C' := by dsimp [H']; abel
  have htH : TransformsTo φ H H' := by
    intro E P Q hP hQ
    have hB₀ := htB E P Q hP hQ
    change B' Q = (H+δ • C) P at hB₀
    have hC₀ : C' Q = C P := htC E P Q hP hQ
    simp only [H',Finsupp.sub_apply,hB₀,Finsupp.add_apply,Finsupp.smul_apply,hC₀,
      add_sub_cancel_right]
  let b := factorModification (composeModification φ.a a) φ.b φ.ρ φ.projective φ.overBase.symm
  have hPushL := pushesStrictOverOriginal a φ b rfl htL hL
  have hPushH := pushesStrictOverOriginal a φ b rfl htH hH
  obtain ⟨D,hD,hDr,_⟩ := pullbackExists hx φ.normal b (K+B) hbase.2.2
  have htD := transformsOriginalPullback a φ b rfl hx hv hbase.2.2 hG hD
  have htErr : TransformsTo φ N (L'+H'-D) := by
    intro E P Q hP hQ
    have htL' := htL E P Q hP hQ
    change L' Q = L P at htL'
    rw [Finsupp.sub_apply,Finsupp.add_apply,htL',htH E P Q hP hQ,htD E P Q hP hQ]
    change L P+H P-(L P+G P) = (H-G) P
    rw [Finsupp.sub_apply]
    ring
  obtain ⟨J',hJ',_⟩ := transformUnique hv φ J₀
  have htJNeg : TransformsTo φ (-J₀) (-J') := by
    intro E P Q hP hQ
    simp only [Finsupp.neg_apply,hJ' E P Q hP hQ]
  have hJRel : RelLinEq a.f C (-J₀) := by simpa only [J₀,smul_neg] using hCRel
  have hJRel' := (Session5.transportRelation hv φ hJRel htC htJNeg).1
  have hJEx (Q : Prime φ.Y) (hQ : J' Q ≠ 0) : Exceptional b Q := by
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime V := ⟨φ.a.f E.val,φ.noExtraction E (hE.symm ▸ Q.property)⟩
    have hP : J P ≠ 0 := by
      intro he
      exact hQ (by rw [hJ' E P Q rfl hE]; simp [J₀,he])
    have hCenter := sameOriginalCentre a φ b rfl E P Q rfl hE
    change Order.coheight (b.f Q.val) ≠ 1
    rw [← hCenter]
    exact (hJs P).mp hP
  let A := L'+H'+δ • (-J')
  have hLin : RelLinEq b.f (L'+H'+δ • C') A := (RelLinEq.refl b.f (L'+H')).add (hJRel'.smul δ)
  have hn : Nef b.f (L'+H'+δ • C') := by rw [add_assoc,← hB']; exact hNef
  have hnum := numericalOfLinear b.f b.projective φ.normal _ _ hLin
  have hA := realCartierOfFactorial hFac A
  have hnef : Nef b.f (A-D) := by
    apply (nefCurveCriterion b.f b.projective φ.normal _ (realSub hA hDr)).mpr
    intro Z hZ
    rw [degreeSub φ.normal Z hA hDr,degreePullConstant b hx φ.normal Z hZ hbase.2.2 hD,
      sub_zero,← Session1.degree_eq φ.normal hn.1 hA hnum hZ]
    exact (nefCurveCriterion b.f b.projective φ.normal _ hn.1).mp hn Z hZ
  have hval (P : Prime X) (Q : Prime φ.Y) (hQ : b.f Q.val = P.val) :
      (A-D) Q = -R.divisor P := by
    have hnQ : ¬ Exceptional b Q := by simp [Exceptional,hQ,P.property]
    have hJ₀ : J' Q = 0 := not_not.mp fun hh => hnQ (hJEx Q hh)
    simp only [A,Finsupp.neg_apply,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
      hPushL P Q hQ,hPushH P Q hQ,hD.pushesTo hx φ.normal P Q hQ,hJ₀,smul_zero,neg_zero]
    ring
  have hSign : L'+H'-D-δ • J' ≤ 0 := by
    rw [show L'+H'-D-δ • J' = A-D by unfold A; rw [smul_neg]; abel]
    apply nefNonpositive b hx φ.normal hnef
    intro P Q hQ
    rw [hval P Q hQ]
    simp only [Prime.divisor,Finsupp.single_apply]
    split_ifs <;> norm_num
  have hs : Small b := by
    intro Q
    by_contra hex
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime V := ⟨φ.a.f E.val,φ.noExtraction E (hE.symm ▸ Q.property)⟩
    have he : Exceptional a P := by
      change Order.coheight (a.f P.val) ≠ 1
      rw [sameOriginalCentre a φ b rfl E P Q rfl hE]
      exact hex
    have hle := hSign Q
    rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply,
      htErr E P Q rfl hE,hJ' E P Q rfl hE] at hle
    exact (not_lt_of_ge (sub_nonpos.mp hle)) (hReserve₀ P he)
  obtain ⟨Q,hQ⟩ := (b.primeOver hx R).exists
  apply saturated_by_nef h R b hs φ.normal hFac Q hQ
  have he : A-D = -Q.divisor := by
    apply Finsupp.ext
    intro E
    let P : Prime X := ⟨_,hs E⟩
    have eq : R = P ↔ Q = E := by
      constructor
      · intro hRP
        exact (b.primeOver hx R).unique hQ (show b.f E.val = R.val by rw [hRP])
      · intro hQE
        exact Subtype.ext (hQ.symm.trans (congrArg (fun T : Prime φ.Y => b.f T.val) hQE))
    rw [hval P E rfl,Finsupp.neg_apply]
    simp [Prime.divisor,Finsupp.single_apply,eq]
  rwa [he] at hnef

end BCHM.Directed
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] {X : Variety k}

-- @supports dir:adjunction
-- @proof dir:crepant | 857 | research
/-- Lower the rational Cartier floor, take a small factorialization of the
klt pair and restore the floor. The resulting dlt pullback is crepant. -/
theorem restoreFloor [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (K B : Divisor X) (hd : Dlt K B) (hq : QCartier (B-Fraction B)) :
    ∃ (T : Variety k) (a : Modification T X) (L G : Divisor T),
      Small a ∧ QFactorial T ∧ Dlt L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
      ∀ x : X.S, Stratum B (closure {x}) ∨ Order.coheight x ≤ 2 → IsoAt a.f x := by
  exact restore_saturated hp hr hd hq (unit_model hp hr hd hq)

end BCHM.Directed
end
