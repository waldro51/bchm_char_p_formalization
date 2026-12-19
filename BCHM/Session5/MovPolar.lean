module

public import BCHM.Session1.BBApproximate
public import BCHM.Session1.BBMetric
public import BCHM.Session1.BBRegularFrame
public import BCHM.Session1.BBRestriction
public import BCHM.Session5.MovBases
public import BCHM.Session5.MovCut
public import BCHM.Session5.MovDegrees
public import BCHM.Session5.MovNefTop
public import BCHM.Session5.MovStrict
public import BCHM.Session5.MovTopLoss
public import BCHM.Types.Quotient
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension
import BCHM.Session1.BBDegree
import BCHM.Session1.BBSections
import BCHM.Session1.ChartClearing
import BCHM.Session1.FrameRelations
import BCHM.Session1.Linear
import BCHM.Session1.PrincipalDegree
import BCHM.Session1.RealDegree
import BCHM.Session4.StageRestrict
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The local multiplicities of a closed point on a parametrized curve
exist, have finite support and cannot decrease under postcomposition.
The valuation computation follows the point blowup in Session 1. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {X Y : Variety k}

theorem orderGreatest (C : Curve Y) (P : Prime C.T) (t : C.T.S.presheaf.stalk P.val)
    (ht : t ≠ 0) :
    IsGreatest {n : ℕ | t ∈ maximalIdeal _ ^ n}
      (ord P (algebraMap _ C.T.S.functionField t)).toNat := by
  have := primeStalkDVR C.normal P
  obtain ⟨z,hz⟩ := IsDiscreteValuationRing.exists_irreducible (C.T.S.presheaf.stalk P.val)
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hz
  constructor
  · change t ∈ maximalIdeal _ ^ (Scheme.ord _ P.val).toNat
    rw [Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow t u hz n hu,Int.toNat_natCast,
      hz.maximalIdeal_eq, Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact ⟨u,hu.trans (mul_comm _ _)⟩
  intro m hm
  change t ∈ maximalIdeal _ ^ m at hm
  rw [hz.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  obtain ⟨v,hv⟩ := hm
  have hv' : v ≠ 0 := by intro e; apply ht; rw [hv,e,mul_zero]
  rw [← Int.toNat_natCast m]
  apply Int.toNat_le_toNat
  rw [hv,map_mul,map_pow,ord,Scheme.ord_mul
    (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hz.ne_zero))
    (Scheme.algebraMap_functionField_ne_zero hv'),Scheme.ord_pow,
    Scheme.ord_algebraMap_irreducible hz,mul_one]
  exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hv')

private theorem nonzeroParameter (C : Curve X) {x : X.S}
    (hx : IsClosed ({x} : Set X.S)) (P : Prime C.T) (hp : C.f P.val = x)
    (hη : C.f (genericPoint C.T.S) ≠ x) :
    ∃ u ∈ maximalIdeal (X.S.presheaf.stalk (C.f P.val)), C.f.stalkMap P.val u ≠ 0 := by
  obtain ⟨U,hu,hU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show C.f P.val ∈ (⊤ : X.S.Opens) from trivial)
  let η := genericPoint C.T.S
  have hηU := (genericPoint_specializes P.val).mem_open (C.f ⁻¹ᵁ U).isOpen hU
  let O : X.S.Opens := ⟨_,hx.isOpen_compl⟩
  obtain ⟨t,ht,hg⟩ := hu.exists_basicOpen_le (V := O) ⟨C.f η,hη⟩ hηU
  refine ⟨X.S.presheaf.germ U _ hU t, fun h => ?_, ?_⟩
  · exact (show C.f P.val ≠ x from ht ((X.S.mem_basicOpen t _ hU).mpr h)) hp
  rw [C.f.germ_stalkMap_apply U P.val hU]
  intro hz
  have hh : C.T.S.presheaf.germ (C.f ⁻¹ᵁ U) η hηU (C.f.app U t) ≠ 0 := by
    rw [← C.f.germ_stalkMap_apply U η hηU]
    exact ((X.S.mem_basicOpen t _ hηU).mp hg).map (C.f.stalkMap η).hom |>.ne_zero
  apply hh
  rw [← TopCat.Presheaf.germ_stalkSpecializes_apply C.T.S.presheaf hU
    (genericPoint_specializes P.val),hz,map_zero]

private theorem localMultiplicity (C : Curve X) {x : X.S}
    (hx : IsClosed ({x} : Set X.S)) (hη : C.f (genericPoint C.T.S) ≠ x)
    (P : Prime C.T) :
    ∃ m : ℕ, (C.f P.val ≠ x → m = 0) ∧
      (C.f P.val = x → IsGreatest {i : ℕ |
        ∀ t ∈ maximalIdeal (X.S.presheaf.stalk (C.f P.val)),
        C.f.stalkMap P.val t ∈ maximalIdeal (C.T.S.presheaf.stalk P.val) ^ i} m) := by
  by_cases hp : C.f P.val = x
  · obtain ⟨t,ht,ht0⟩ := nonzeroParameter C hx P hp hη
    let A := X.S.presheaf.stalk (C.f P.val)
    let B := C.T.S.presheaf.stalk P.val
    have := primeStalkDVR C.normal P
    let I := (maximalIdeal A).map (C.f.stalkMap P.val).hom
    let u : B := Submodule.IsPrincipal.generator I
    have hu : Ideal.span {u} = I := Ideal.span_singleton_generator I
    have h0 : u ≠ 0 := by
      intro h
      have h' : C.f.stalkMap P.val t ∈ I := Ideal.mem_map_of_mem _ ht
      rw [← hu,h,Ideal.span_singleton_eq_bot.mpr rfl] at h'
      exact ht0 h'
    refine ⟨(ord P (algebraMap _ C.T.S.functionField u)).toNat,fun h => (h hp).elim,fun _ => ?_⟩
    have heq : {i : ℕ | ∀ t ∈ maximalIdeal A, C.f.stalkMap P.val t ∈ maximalIdeal B ^ i} =
        {i : ℕ | u ∈ maximalIdeal B ^ i} := by
      ext i
      change maximalIdeal A ≤ (maximalIdeal B ^ i).comap (C.f.stalkMap P.val).hom ↔ _
      rw [← Ideal.map_le_iff_le_comap]
      change I ≤ _ ↔ _
      rw [← hu,Ideal.span_singleton_le_iff_mem];rfl
    rw [heq]
    exact orderGreatest C P u h0
  exact ⟨0,fun _ => rfl,fun h => (hp h).elim⟩

theorem orderExists (C : Curve X) {x : X.S}
    (hx : IsClosed ({x} : Set X.S)) : ∃ m, pointOrder C x m := by
  have hη : C.f (genericPoint C.T.S) ≠ x := by
    intro he
    have h (y : C.T.S) : C.f y = x :=
      ((genericPoint_specializes y).map C.f.continuous).mem_closed hx he
    obtain ⟨a,b,hab⟩ := C.nonconstant
    exact hab ((h a).trans (h b).symm)
  choose m hm using localMultiplicity C hx hη
  let U : X.S.Opens := ⟨_,hx.isOpen_compl⟩
  have : Nonempty (C.f ⁻¹ᵁ U) := ⟨⟨_,hη⟩⟩
  have := C.T.compact
  have : AlgebraicGeometry.IsNoetherian C.T.S := ⟨⟩
  have hfin : (Function.support m).Finite := by
    refine ((Stacks.Chow.finite_notMem_coheight_eq_one (C.f ⁻¹ᵁ U)).preimage
      (Subtype.val_injective (p := fun p : C.T.S => Order.coheight p = 1)).injOn).subset ?_
    exact fun P hp => ⟨fun hh => hp ((hm P).1 hh),P.property⟩
  exact ⟨_,Finsupp.ofSupportFinite m hfin,rfl,hm⟩

theorem orderPos (C : Curve X) {x : X.S}
    (hx : IsClosed ({x} : Set X.S)) (h : Meets C x) {m : ℕ} (hm : pointOrder C x m) :
    0 < m := by
  obtain ⟨w,rfl,hw⟩ := hm
  have hne : C.f (genericPoint C.T.S) ≠ x := by
    intro he
    have h (y : C.T.S) : C.f y = x :=
      ((genericPoint_specializes y).map C.f.continuous).mem_closed hx he
    obtain ⟨a,b,hab⟩ := C.nonconstant
    exact hab ((h a).trans (h b).symm)
  obtain ⟨p,rfl⟩ := h
  have hlt : p < genericPoint C.T.S := by
    have h := genericPoint_specializes p
    exact ⟨Scheme.le_iff_specializes.mpr h, fun g =>
      hne (congrArg C.f (h.antisymm (Scheme.le_iff_specializes.mp g)).eq)⟩
  have hle : (Order.coheight p : WithBot ℕ∞) ≤ 1 := by
    rw [← C.dim, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  let P : Prime C.T := ⟨p, le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩
  have hpos : 1 ≤ w P := ((hw P).2 rfl).2 (by
    intro t ht
    rw [pow_one]
    exact fun hu => ht ((isUnit_map_iff (C.f.stalkMap P.val).hom t).mp hu))
  exact lt_of_lt_of_le (show 0 < w P from hpos)
    (Finset.single_le_sum (f := w) (fun Q _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr
      (show 0 < w P from hpos).ne'))

theorem orderPost (C : Curve X) (D : Curve Y) (f : X.S ⟶ Y.S)
    (hT : C.T = D.T) (hf : HEq (C.f ≫ f) D.f)
    {x : X.S} {m n : ℕ} (h : pointOrder C x m) (e : pointOrder D (f x) n) : m ≤ n := by
  obtain ⟨T,hn,hd,hp,g,hk,hg⟩ := C
  obtain ⟨T',hn',hd',hp',g',hk',hg'⟩ := D
  change T = T' at hT
  subst T'
  change HEq (g ≫ f) g' at hf
  obtain rfl := eq_of_heq hf
  obtain ⟨w,rfl,hw⟩ := h
  obtain ⟨w',rfl,hw'⟩ := e
  refine Finsupp.sum_le_sum_index ?_ (fun _ _ => monotone_id) (fun _ _ => rfl)
  intro P
  by_cases hp : g P.val = x
  · apply ((hw' P).2 (congrArg f hp)).2
    intro t ht
    change ((g ≫ f).stalkMap P.val) t ∈ maximalIdeal _ ^ w P
    rw [Scheme.Hom.stalkMap_comp]
    have hm (t : Y.S.presheaf.stalk (f (g P.val))) (ht : t ∈ maximalIdeal _) :
        f.stalkMap (g P.val) t ∈ maximalIdeal _ :=
      fun hu => ht ((isUnit_map_iff (f.stalkMap (g P.val)).hom t).mp hu)
    exact ((hw P).2 hp).1 _ (hm t ht)
  exact ((hw P).1 hp).trans_le (Nat.zero_le _)

end BCHM.NV.MovingJet
end

/-! Place the support of a real Cartier representative away from any
one specified point, while preserving every degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {X : Variety k} {D E : Divisor X} {n : ℕ}

theorem shiftOff (x : X.S) (hd : Cartier D) :
    ∃ (E : Divisor X) (s : X.F), Principal E s ∧ x ∉ support (D-E) := by
  obtain ⟨U,s,hU,hs,he⟩ := hd x
  obtain ⟨E,hE,_⟩ := principalExists s hs
  refine ⟨E,s,hE,?_⟩
  intro h
  obtain ⟨P,hp,hx⟩ := Set.mem_iUnion₂.mp h
  have hx' : P.val ⤳ x := specializes_iff_mem_closure.mpr hx
  apply Finsupp.mem_support_iff.mp hp
  rw [Finsupp.sub_apply,hE.2 P,he P (hx'.mem_open U.isOpen hU),sub_self]

theorem moveOff [IsAlgClosed k] (hx : IsNormal X.S) (x : X.S) (hd : RCartier D) :
    ∃ E : Divisor X, RCartier E ∧ x ∉ support E ∧ ∀ C : Curve X, degree C E = degree C D := by
  obtain ⟨m,c,A,ha,rfl⟩ := hd
  choose B s hB h' using fun i => shiftOff x (ha i)
  have h₁ i := realCartier (ha i)
  have h₂ i := realCartier (principalCartier (hB i))
  have h₃ i := realSmul (realSub (h₁ i) (h₂ i)) (c i)
  refine ⟨_,realSum Finset.univ _ h₃,?_,fun C => ?_⟩
  · intro h
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp h
    apply Finsupp.mem_support_iff.mp hP
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : (A i - B i) P = 0 := Classical.byContradiction fun hn =>
      h' i (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,hx⟩)
    rw [Finsupp.smul_apply,e,smul_zero]
  rw [degree_sum hx C _ _ h₃,degree_sum hx C _ _ (fun i => realSmul (h₁ i) (c i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [degree_smul hx C (realSub (h₁ i) (h₂ i)), degree_smul hx C (h₁ i)]
  have he := linearDegree hx C (A i) (B i) (-1) (h₁ i) (h₂ i)
  rw [neg_one_smul,← sub_eq_add_neg,BPF.degreePrincipal hx C (hB i),mul_zero,add_zero] at he
  rw [he]

theorem equalNefTop [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X n) (hd : AbsNef D) (he : AbsNef E)
    (h : ∀ C : Curve X, degree C E = degree C D) :
    I.value (fun _ => E) = I.value (fun _ => D) := by
  have h₁ : AbsNef (E-D) := by
    refine ⟨realSub he.1 hd.1,fun C => ?_⟩
    simpa [sub_eq_add_neg, h C] using
      (linearDegree hx C E D (-1) he.1 hd.1).ge
  have h₂ : AbsNef (D-E) := by
    refine ⟨realSub hd.1 he.1,fun C => ?_⟩
    simpa [sub_eq_add_neg, h C] using
      (linearDegree hx C D E (-1) hd.1 he.1).ge
  exact le_antisymm (MovingTop.monoTop hx hp I _ _ (fun _ => he) (fun _ => hd) (fun _ => h₂))
    (MovingTop.monoTop hx hp I _ _ (fun _ => hd) (fun _ => he) (fun _ => h₁))

end BCHM.NV.MovingJet
end

/-! Point blowups and their exceptional correction. The point-order
calculation below follows the local calculation for an ample divisor
in BBMetric, applied here to an arbitrary nef divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open Session1 Bounded.Generation BB MovingTop
variable {k : Type u} [Field k] {X Y : Variety k} {H : Divisor X}
    {F E : Divisor Y} {x : X.S}

private theorem imageAway (a : Modification Y X) (h : PointFrames a x E)
    (z : Y.S) (hz : a.f z ≠ x) : LocalEquation E z 1 := by
  obtain ⟨b,_,⟨U,hU,_,hE⟩,_,hb⟩ := h z
  apply equationOfOrder _ _ _ one_ne_zero
  intro P hp
  have hunit := (hb hz).map (Y.S.presheaf.stalkSpecializes hp).hom
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)) b
  have hv : algebraMap _ Y.S.functionField (Y.S.presheaf.stalkSpecializes hp b) =
      algebraMap _ Y.S.functionField b := he
  rw [hE P (hp.mem_open U.isOpen hU),← hv,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit hunit]
  simp [ord]

private theorem curveDegree [IsAlgClosed k] (hy : IsNormal Y.S) (C : Curve Y)
    {D : Divisor Y} {G : Divisor C.T} (h : RestrictsCartier C.f D G) :
    degree C D = G.sum (fun _ x => x) :=
  (degreeRestriction C D (realCartier h.1) hy).2 G
    ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => h,by simp,by simp⟩

set_option maxHeartbeats 1000000 in
theorem exceptionalOrder [IsAlgClosed k] (a : Modification Y X) (hy : IsNormal Y.S)
    (hcl : IsClosed ({x} : Set X.S)) (hE : Cartier E) (h : PointFrames a x E)
    (C : Curve Y) (hv : ¬ C.Vertical a.f) :
    ∃ m : ℕ, NV.pointOrder (pushCurve a C hv) x m ∧ degree C E = m ∧
      (¬ NV.Meets (pushCurve a C hv) x → m = 0) := by
  let η := genericPoint C.T.S
  let f := C.f ≫ a.f
  have hη : a.f (C.f η) ≠ x := by
    intro he
    have hh (y) : f y = x :=
      ((genericPoint_specializes y).map f.continuous).mem_closed hcl he
    exact hv (fun y z => (hh y).trans (hh z).symm)
  have h1 := imageAway a h _ hη
  choose b hb he hm hu using fun P : Prime C.T => h (C.f P.val)
  let u (P : Prime C.T) := C.f.stalkMap P.val (b P)
  let t (P : Prime C.T) := algebraMap _ Y.S.functionField (b P)
  let s (P : Prime C.T) := algebraMap _ C.T.S.functionField (u P)
  have hr (P) : RestrictsFunction C.f (t P / 1) (s P) := by
    rw [div_one]; exact restrict_germ _ _ _
  have hs (P) : s P ≠ 0 := by
    obtain ⟨V,hV,ht⟩ := he P
    have hη' := (genericPoint_specializes P.val).mem_open (C.f ⁻¹ᵁ V).isOpen hV
    obtain ⟨r,hr',hr0⟩ := restrict_ratio hy (show LocalEquation E (C.f η) (t P) from
      ⟨V,hη',ht⟩) h1
    exact (restrict_unique (hr P) hr').symm ▸ hr0
  have h0 (P) : u P ≠ 0 := fun hz => hs P (by unfold s; rw [hz,map_zero])
  let count (P : Prime C.T) := (ord P (s P)).toNat
  have hzero (P) (hp : f P.val ≠ x) : count P = 0 := by
    have hunit := (hu P hp).map (C.f.stalkMap P.val).hom
    unfold count s u ord
    rw [Scheme.ord_algebraMap_eq_zero_of_isUnit hunit];rfl
  let U : X.S.Opens := ⟨_,hcl.isOpen_compl⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨η,hη⟩⟩
  have := C.T.compact
  have : AlgebraicGeometry.IsNoetherian C.T.S := ⟨⟩
  have hfin : (Function.support count).Finite := by
    refine ((Stacks.Chow.finite_notMem_coheight_eq_one (f ⁻¹ᵁ U)).preimage
      (Subtype.val_injective (p := fun p : C.T.S => Order.coheight p = 1)).injOn).subset ?_
    exact fun P hp => ⟨fun hh => hp (hzero P hh),P.property⟩
  let w := Finsupp.ofSupportFinite count hfin
  let G : Divisor C.T := w.mapRange (Nat.cast : ℕ → ℝ) (by simp)
  have hg (P) : G P = (ord P (s P) : ℝ) := by
    have hh : 0 ≤ ord P (s P) := Scheme.ord_algebraMap_nonneg (h0 P)
    rw [← Int.toNat_of_nonneg hh,Int.cast_natCast];rfl
  have hG : Cartier G := by
    apply cartier_of_frames
    intro z
    by_cases hz : ∃ P : Prime C.T, P.val = z
    · obtain ⟨P,rfl⟩ := hz
      exact ⟨_,eqn_at_prime (hs P) (hg P)⟩
    refine ⟨1,equationOfOrder G z 1 one_ne_zero (fun P hp => False.elim (hz ⟨P,?_⟩))⟩
    exact (show z = P.val from hp.mem_closed (curve_prime_closed C P) rfl).symm
  have hres : RestrictsCartier C.f E G := by
    exact ⟨hE,hG,1,1,h1,one_ne_zero,fun P =>
      ⟨t P,s P,he P,hr P,hs P,by rw [one_mul];exact hg P⟩⟩
  refine ⟨w.sum (fun _ i => i),⟨w,rfl,fun P => ⟨hzero P,fun hp => ?_⟩⟩,?_,?_⟩
  · let A := X.S.presheaf.stalk (f P.val)
    let B := C.T.S.presheaf.stalk P.val
    have hmap : (maximalIdeal A).map (f.stalkMap P.val).hom = Ideal.span {u P} := by
      unfold f
      rw [Scheme.Hom.stalkMap_comp]
      change (maximalIdeal _).map ((C.f.stalkMap P.val).hom.comp (a.f.stalkMap (C.f P.val)).hom) = _
      rw [← Ideal.map_map,hm P hp,
        Ideal.map_span,Set.image_singleton]
    have heq : {i : ℕ | ∀ t ∈ maximalIdeal A, f.stalkMap P.val t ∈ maximalIdeal B ^ i} =
        {i : ℕ | u P ∈ maximalIdeal B ^ i} := by
      ext i
      change maximalIdeal A ≤ (maximalIdeal B ^ i).comap (f.stalkMap P.val).hom ↔ _
      rw [← Ideal.map_le_iff_le_comap,hmap,Ideal.span_singleton_le_iff_mem];rfl
    change IsGreatest {i : ℕ | ∀ t ∈ maximalIdeal A, f.stalkMap P.val t ∈ maximalIdeal B ^ i} (w P)
    rw [heq]
    exact orderGreatest C P (u P) (h0 P)
  · rw [curveDegree hy C hres]
    have hsup : G.support = w.support := by ext; simp [G]
    simp only [Finsupp.sum,hsup,Nat.cast_sum]
    rfl
  intro hm
  have hw : w = 0 := by
    ext P
    exact hzero P (fun he => hm ⟨P.val,he⟩)
  simp [hw]

theorem framesExceptional (a : Modification Y X) (h : PointFrames a x E)
    (he : 0 ≤ E) : Exceptional a x E := by
  refine ⟨he,fun P hp => ?_⟩
  obtain ⟨t,ht,⟨U,hu,_,hU⟩,hm,hv⟩ := h P.val
  have hpx : a.f P.val = x := by
    by_contra h'
    apply hp
    rw [hU P hu,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit (hv h'),Int.cast_zero]
  exact ⟨hpx,t,ht,hU P hu,(hm hpx).le⟩

theorem polar (a : Modification Y X) (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hy : IsNormal Y.S)
    (he : Cartier E) (hr : AmpleCartier a.f (-E)) (x : X.S) [IsAlgClosed k] :
    ∃ (D : Divisor X) (G : Divisor Y), AbsNef D ∧ x ∉ support D ∧ PullsTo a D G ∧
      Cartier G ∧ AbsAmple (G-E) ∧ Cartier (G-E) := by
  obtain ⟨_,T,π,hi,hπ,n,c,A,hA,_⟩ := ampleWitness hx hp
  obtain ⟨B,s,hs,hx'⟩ := shiftOff x (hA 0).2.1
  let D := A 0 - B
  have hD : AmpleCartier π D := ampleLessPrincipal (hA 0).2 hs
  have ha : AbsAmple D := ⟨T,π,hi,hπ,ampleOfCartier hD⟩
  obtain ⟨G,h,hg⟩ := hD.1.pull hx a
  have hf : PullFrames a D G := by
    intro z
    obtain ⟨V,t,hV,ht,he⟩ := hD.1 z
    exact ⟨V,t,hV,ht,he,fun P hp => (h P).unique
      (EquationOn.pullCoeff (D := D) (V := V) (f := t) ⟨ht,he⟩ a P hp) hx⟩
  obtain ⟨N,hN⟩ := absolutePolar a hx hy ha hD.1 hg hf hr
  have hN' : RCartier (N • D) := realCartier (cartier_nat hD.1 _)
  refine ⟨N • D,N • G,⟨hN',fun C => ?_⟩,?_,?_,cartier_nat hg _,hN,cartier_sub (cartier_nat hg _) he⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C (realCartier hD.1)]
    exact mul_nonneg (Nat.cast_nonneg _) (positiveAmple hx ha C).le
  · simpa only [Nat.cast_smul_eq_nsmul] using avoidsSmul (t := (N:ℝ)) hx'
  · simpa only [Nat.cast_smul_eq_nsmul] using Session4.pullsSmul a h (N:ℝ)

theorem exceptionalPositive [IsAlgClosed k] (a : Modification Y X)
    (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (hc : IsClosed ({x} : Set X.S)) (hη : genericPoint X.S ≠ x)
    (he : Cartier E) (h : PointFrames a x E) :
    ∃ C : Curve Y, 0 < degree C E := by
  have := NR.varietyFiniteType Y
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  obtain ⟨y,hy'⟩ := Resolution.surjective a x
  obtain ⟨z,hz'⟩ := Resolution.surjective a (genericPoint X.S)
  have hh := hc.preimage a.f.continuous
  obtain ⟨p,hp',hpc⟩ := nonempty_inter_closedPoints ⟨y,show y ∈ a.f ⁻¹' {x} from hy'⟩
    hh.isLocallyClosed
  obtain ⟨q,hq,hqc⟩ := nonempty_inter_closedPoints
    ⟨z,show z ∈ (a.f ⁻¹' {x})ᶜ from fun g => hη (hz'.symm.trans g)⟩
      hh.isOpen_compl.isLocallyClosed
  obtain ⟨C,⟨s,hs⟩,⟨t,ht⟩⟩ := throughPair Y hp hpc hqc (fun h => hq (h ▸ hp'))
  have hn : ¬ C.Vertical a.f := fun hv =>
    hq (((congrArg a.f ht).symm.trans (hv t s)).trans ((congrArg a.f hs).trans hp'))
  obtain ⟨m,hm,hdeg,_⟩ := exceptionalOrder a hy hc he h C hn
  exact ⟨C,hdeg.symm ▸ Nat.cast_pos.mpr (orderPos _ hc ⟨s,(congrArg a.f hs).trans hp'⟩ hm)⟩

theorem exceptionalNegative [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hy : IsNormal Y.S) (hp' : IsHProjective Y.toSpec)
    (hc : IsClosed ({x} : Set X.S)) (hη : genericPoint X.S ≠ x)
    (he : Cartier E) (he' : 0 ≤ E) (h : PointFrames a x E) (hr : AmpleCartier a.f (-E))
    {n : ℕ} (I : IntersectionForm X (n+1)) (J : IntersectionForm Y (n+1)) :
    J.value (fun _ => -E) < 0 := by
  obtain ⟨C,hC⟩ := exceptionalPositive a hy hp' hc hη he h
  obtain ⟨D,G,hd,hxD,hg,hG,ha,ha'⟩ := polar a hx hp hy he hr x
  obtain ⟨H,hH⟩ := ampleWitness hx hp
  obtain ⟨T,hT⟩ := ampleWitness hy hp'
  have hn : AbsNef (G-E) := ⟨realCartier ha',fun C => (positiveAmple hy ha C).le⟩
  have hb := boundedCorrection (Nat.zero_lt_succ _) hx hp hy hp' I J hH hT hc hxD hg
    (framesExceptional a h he') (realCartier he) hd hn
  cases n with
  | zero =>
    obtain ⟨u,v,hne⟩ := C.nonconstant
    let A : Curve Y := ⟨Y,hy,by simpa using J.dimension,hp',𝟙 _,Category.id_comp _,
      C.f u,C.f v,hne⟩
    have hnE : AbsNef E := by
      refine ⟨realCartier he,fun C => ?_⟩
      have hv : ¬ C.Vertical a.f := by
        intro hv
        have hh := (curveCoverOfNonconstant C A C.f C.overK C.nonconstant).2
        obtain ⟨p,hp⟩ := ((Resolution.surjective a).comp hh) x
        obtain ⟨q,hq⟩ := ((Resolution.surjective a).comp hh) (genericPoint X.S)
        exact hη (hq.symm.trans ((hv q p).trans hp))
      obtain ⟨m,_,hm,_⟩ := exceptionalOrder a hy hc he h C hv
      rw [hm]
      positivity
    have hn0 : 0 < J.value (fun _ => E) := by
      refine lt_of_le_of_ne (mixedNef hy hp' J _ (fun _ => hnE)) ?_
      intro hz
      have hh : Fin.cons E (fun _ : Fin 0 => T) = (fun _ : Fin (0+1) => E) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
      have hz' := nefMixedZero hy hp' J T E hT hnE (by rw [hh,hz])
      exact hC.ne (hz'.2 C).symm
    rw [← neg_one_smul ℝ E,scale J (realCartier he)]
    simpa using hn0
  | succ n =>
    refine strictCorrection hy hp' J (realCartier hG) (realCartier (cartier_neg he)) ?_ ?_ ?_ hb
    · simpa only [sub_eq_add_neg] using ha
    · simpa only [sub_eq_add_neg] using ha'
    intro h0
    have hv := h0.2 C
    rw [← neg_one_smul ℝ E,degree_smul hy C (realCartier he)] at hv
    linarith

end BCHM.NV.MovingJet
end

/-! On a further modification, the same exceptional divisor represents
the maximal ideal of the unchanged point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open BB Session1
variable {k : Type u} [Field k] {X Y T W : Variety k}
variable {x : X.S} {a : Modification Y X} {r : Modification W X}
variable {p : Modification T Y} {q : Modification T W} {E : Divisor Y} {F : Divisor T}

def pointIdeal {S R : Scheme.{u}} (f : S ⟶ R) (x : S) : Ideal (S.presheaf.stalk x) :=
  (maximalIdeal _).map (f.stalkMap x).hom

theorem pointIdealComp {S R U : Scheme.{u}} (f : S ⟶ R) (g : R ⟶ U) (x : S) :
    pointIdeal (f ≫ g) x = (pointIdeal g (f x)).map (f.stalkMap x).hom := by
  unfold pointIdeal
  rw [Scheme.Hom.stalkMap_comp,Ideal.map_map]
  rfl

theorem framePull (hy : IsNormal Y.S) (ht : IsNormal T.S)
    (h : PointFrames a x E) (he : Cartier E)
    (hpf : PullsTo p E F) (hcomp : p.f ≫ a.f = q.f ≫ r.f)
    (w : W.S) (hw : r.f w = x) (hi : IsIso (r.f.stalkMap w))
    (hu : ∀ y, r.f y = x → y = w) : PointFrames q w F := by
  intro t
  obtain ⟨b,hb,hb',hm,hv⟩ := h (p.f t)
  let d := p.f.stalkMap t b
  have hd : algebraMap _ T.S.functionField d = p.pull (algebraMap _ Y.S.functionField b) :=
    p.pull_stalk t b
  have h0 : d ≠ 0 := fun hz => (map_ne_zero_iff _ p.pull.injective).mpr
    (Scheme.algebraMap_functionField_ne_zero hb) (by rw [← hd,hz,map_zero])
  have hct : a.f (p.f t) = r.f (q.f t) := congrArg (fun f : T.S ⟶ X.S => f t) hcomp
  refine ⟨d,h0,hd.symm ▸ pullEquation hy ht he hpf hb',fun h' => ?_,fun h' =>
    (hv (fun e => h' (hu _ (hct.symm.trans e)))).map (p.f.stalkMap t).hom⟩
  have heq : pointIdeal r.f (q.f t) = maximalIdeal _ := by
    rw [h']
    exact map_maximalIdeal_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  have hh : pointIdeal a.f (p.f t) = Ideal.span {b} := hm (hct.trans ((congrArg r.f h').trans hw))
  have hc := congrArg (fun f : T.S ⟶ X.S => pointIdeal f t) hcomp
  rw [pointIdealComp,pointIdealComp,hh,heq,Ideal.map_span,Set.image_singleton] at hc
  exact hc.symm

theorem exceptionalPullTop [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hy : IsNormal Y.S) (hp' : IsHProjective Y.toSpec)
    (ht : IsNormal T.S) (hpT : IsHProjective T.toSpec)
    (hc : IsClosed ({x} : Set X.S)) (he : Cartier E) (he' : 0 ≤ E)
    (h : PointFrames a x E) (hr : AmpleCartier a.f (-E)) (hF : PullsTo p E F)
    {n : ℕ} (I : IntersectionForm X (n+1)) (J : IntersectionForm Y (n+1))
    (K : IntersectionForm T (n+1)) :
    K.value (fun _ => -F) = J.value (fun _ => -E) := by
  obtain ⟨D,G,hd,hxD,hg,hG,ha,ha'⟩ := polar a hx hp hy he hr x
  obtain ⟨H,hH⟩ := MovingTop.ampleWitness hx hp
  obtain ⟨A,hA⟩ := MovingTop.ampleWitness hy hp'
  obtain ⟨B,hB⟩ := MovingTop.ampleWitness ht hpT
  have hn : AbsNef (G-E) := ⟨realCartier ha',fun C => (positiveAmple hy ha C).le⟩
  have hu := exactCorrection (Nat.zero_lt_succ _) hx hp hy hp' I J hH hA hc hxD hg
    (framesExceptional a h he') (realCartier he) hd hn
  obtain ⟨L,hL,hL',_⟩ := pullbackExists hy ht p G (realCartier hG)
  have hf := realCartier (pullCartier hy ht he hF)
  have hn' := pullNefAll hy ht hn (realSub hL' hf) (Session4.pullsSub p hL hF)
  have heq := pullTop (Nat.zero_lt_succ _) hy hp' ht hpT J K hn hn' (Session4.pullsSub p hL hF)
  let c := chainMod p a
  have hpc : PointFrames c x F :=
    framePull (r := Modification.identity X) hy ht h he hF
      (Category.comp_id c.f).symm x rfl
      (by change IsIso ((𝟙 X.S : X.S ⟶ X.S).stalkMap x); infer_instance) (fun _ e => e)
  have hl := pullbackComposite a p c rfl hx hy ht D G L hd.1 hg hL
  have hv := exactCorrection (Nat.zero_lt_succ _) hx hp ht hpT I K hH hB hc hxD hl
    (framesExceptional c hpc (fun P => (hF P).nonneg hy he')) hf hd hn'
  linarith

theorem verticalExceptional [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hy : IsNormal Y.S) (ht : IsNormal T.S) (he : Cartier E) (hr : AmpleCartier a.f (-E))
    (hpf : PullsTo p E F) (hcomp : p.f ≫ a.f = q.f ≫ r.f) (C : Curve T)
    (hv : C.Vertical q.f) : degree C F ≤ 0 := by
  obtain ⟨D,G,hd,_,hg,hG,ha,ha'⟩ := polar a hx hp hy he hr (genericPoint X.S)
  obtain ⟨L,hL,hL',_⟩ := pullbackExists hy ht p G (realCartier hG)
  have hF := realCartier (pullCartier hy ht he hpf)
  have hn : AbsNef (L-F) := pullNefAll hy ht
    ⟨realCartier ha',fun B => (positiveAmple hy ha B).le⟩
    (realSub hL' hF) (Session4.pullsSub p hL hpf)
  have hz : degree C L = 0 := by
    change mapDeg C C.f L = _
    rw [mapDegPull ht ht hy C C.overK (realCartier hG) hL,
      mapDegPull ht hy hx C (by rw [Category.assoc,p.projective.2,C.overK]) hd.1 hg,
      Category.assoc,hcomp]
    exact mapDegVertical ht C (fun u v => congrArg r.f (hv u v)) hd.1
  have hdeg := hn.2 C
  rw [sub_eq_add_neg,← neg_one_smul ℝ F,linearDegree ht C _ _ _ hL' hF,hz] at hdeg
  linarith

theorem nefSubtract [IsAlgClosed k] (hw : IsNormal W.S) (ht : IsNormal T.S)
    {w : W.S} (hc : IsClosed ({w} : Set W.S)) (hf : Cartier F)
    (h : PointFrames q w F) (hv : ∀ C : Curve T, C.Vertical q.f → degree C F ≤ 0)
    {D : Divisor W} {G : Divisor T} (hd : AbsNef D) (hg : RCartier G) (hG : PullsTo q D G)
    (hs : ∀ C : Curve W, Meets C w → ∀ m, pointOrder C w m → (m:ℝ) ≤ degree C D) :
    AbsNef (G-F) := by
  refine ⟨realSub hg (realCartier hf),fun C => ?_⟩
  rw [sub_eq_add_neg,← neg_one_smul ℝ F,linearDegree ht C _ _ _ hg (realCartier hf)]
  by_cases hvc : C.Vertical q.f
  · linarith [(pullNefAll hw ht hd hg hG).2 C,hv C hvc]
  obtain ⟨m,hm,he,hzero⟩ := exceptionalOrder q ht hc hf h C hvc
  have he' : degree C G = degree (pushCurve q C hvc) D :=
    mapDegPull ht ht hw C C.overK hd.1 hG
  rw [he,he',neg_one_mul,← sub_eq_add_neg,sub_nonneg]
  by_cases hmem : Meets (pushCurve q C hvc) w
  · exact hs _ hmem _ hm
  rw [hzero hmem,Nat.cast_zero]
  exact hd.2 _

end BCHM.NV.MovingJet
end

/-! A local lower bound on degrees per order gives a uniform positive
lower bound for the top power of all nef classes in the family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open BB Session1 MovingTop
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y T W Z U : Variety k} {n : ℕ}

theorem modelData (a : Modification Y X) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) :
    IsHProjective Y.toSpec ∧ topologicalKrullDim Y.S = n := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  exact ⟨by rw [← a.projective.2]; exact IsProjectiveMorphism.comp a.projective.1 hp,
    (a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).trans hd⟩

theorem seshadriTop (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = ↑(n+1:ℕ))
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (hη : genericPoint X.S ≠ x) :
    ∃ v : ℝ, 0 < v ∧ ∀ (W : Variety k) (r : Modification W X) (w : W.S),
      r.f w = x → IsIso (r.f.stalkMap w) → (∀ y, r.f y = x → y = w) → IsNormal W.S →
      ∀ (D : Divisor W) (I : IntersectionForm W (n+1)), AbsNef D →
      (∀ C : Curve W, Meets C w → ∀ m, pointOrder C w m → (m:ℝ) ≤ degree C D) →
      v ≤ I.value (fun _ => D) := by
  obtain ⟨Y,a,E,hy,he,he',hr,h⟩ := pointModel x hc hη
  obtain ⟨hp',hd'⟩ := modelData a hp hd
  obtain ⟨I₀⟩ := intersectionExists hx hp (n+1) hd
  obtain ⟨J⟩ := intersectionExists hy hp' (n+1) hd'
  refine ⟨-J.value (fun _ => -E),neg_pos.mpr
    (exceptionalNegative a hx hp hy hp' hc hη he he' h hr I₀ J),?_⟩
  intro W r w hw hi hu hn D I hD hs
  have hcw : IsClosed ({w} : Set W.S) := by
    rw [show ({w} : Set W.S) = r.f ⁻¹' {x} from Set.ext fun y =>
      ⟨by rintro (rfl : y = w); exact hw,hu y⟩]
    exact hc.preimage r.f.continuous
  obtain ⟨T,p,q,ht,hcomp⟩ := commonModel hx a r
  obtain ⟨hpW,_⟩ := modelData r hp hd
  obtain ⟨hpT,hdT⟩ := modelData p hp' hd'
  obtain ⟨K⟩ := intersectionExists ht hpT (n+1) hdT
  obtain ⟨F,hF,hf⟩ := he.pull hy p
  have hfe := framesExceptional q (framePull hy ht h he hF hcomp w hw hi hu)
    (show 0 ≤ F from fun P => (hF P).nonneg hy he')
  obtain ⟨B,hb,hwB,hB⟩ := moveOff hn w hD.1
  have hnB : AbsNef B := ⟨hb,fun C => (hD.2 C).trans_eq (hB C).symm⟩
  obtain ⟨G,hG,hg,_⟩ := pullbackExists hn ht q B hb
  have hnG := nefSubtract hn ht hcw hf (framePull hy ht h he hF hcomp w hw hi hu)
    (verticalExceptional hx hp hy ht he hr hF hcomp) hnB hg hG
    (fun C hC m hm => (hs C hC m hm).trans_eq (hB C).symm)
  obtain ⟨L,hL⟩ := ampleWitness hn hpW
  obtain ⟨A,hA⟩ := ampleWitness ht hpT
  have hc' := exactCorrection (Nat.zero_lt_succ n) hn hpW ht hpT I K hL hA hcw hwB
    hG hfe (realCartier hf) hnB hnG
  rw [exceptionalPullTop hx hp hy hp' ht hpT hc he he' h hr hF I₀ J K,
    equalNefTop hn hpW I hD hnB hB] at hc'
  linarith [mixedNef ht hpT K _ (fun _ => hnG)]

theorem seshadriDegree {ζ : Z.S ⟶ U.S} (hζ : ProjectiveOver ζ) (hz : IsNormal Z.S)
    (G : Polarized ζ) (f : X.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f]
    (hf : f ≫ Z.toSpec = X.toSpec) (hcf : ∀ x y, ζ (f x) = ζ (f y))
    (hx : IsNormal X.S) (r : Modification W X) (hw : IsNormal W.S) (q : W.S ⟶ G.W.S)
    (h : q ≫ G.a.f = r.f ≫ f) {D : Divisor W} (hD : Restricts (q ≫ G.b) G.L D)
    (w : W.S) (hi : ∀ y, r.f y = r.f w → y = w)
    (hcl : IsClosed ({f (r.f w)} : Set Z.S)) (hiso : IsoAt G.a.f (f (r.f w)))
    {b : ℝ} (hb : 0 < b)
    (hs : ∀ C : Curve Z, C.Vertical ζ → Meets C (f (r.f w)) → ∀ m, pointOrder C (f (r.f w)) m →
      ∀ d, GraphDegree G C d → b * m < d) :
    ∀ C : Curve W, Meets C w → ∀ m, pointOrder C w m → (m:ℝ) ≤ degree C (b⁻¹ • D) := by
  rintro C ⟨x,hx'⟩ m hm
  have hn : ∃ u v, (C.f ≫ r.f) u ≠ (C.f ≫ r.f) v := by
    by_contra! h'
    have he (v : C.T.S) : C.f v = w := hi _ ((h' v x).trans (congrArg r.f hx'))
    obtain ⟨u,v,huv⟩ := C.nonconstant
    exact huv ((he u).trans (he v).symm)
  let B := postCurve r C hn
  let A := forwardCurve f hf B
  have hA : Meets A (f (r.f w)) := ⟨x,congrArg (fun y => f (r.f y)) hx'⟩
  have hv : A.Vertical ζ := fun _ _ => hcf _ _
  obtain ⟨i,hi'⟩ := orderExists A hcl
  have hmi : m ≤ i := orderPost C A (r.f ≫ f) rfl (by rw [← Category.assoc]) hm hi'
  obtain ⟨O,ho,hiso⟩ := hiso
  obtain ⟨d,hd,_⟩ := graphHasDegree hζ G A hv O
    ((genericPoint_specializes x).mem_open (A.f ⁻¹ᵁ O).isOpen (by
      change f (r.f (C.f x)) ∈ O
      rwa [hx']))
  have he : degree C D = d := liftedDegree hζ hz hx hw f hf r G q h hD B C.f rfl hd
  rw [degree_smul hw C (restrictionReal hD),he,le_inv_mul_iff₀ hb]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hmi) hb.le).trans
    (hs A hv hA i hi' d hd).le

end BCHM.NV.MovingJet
end
