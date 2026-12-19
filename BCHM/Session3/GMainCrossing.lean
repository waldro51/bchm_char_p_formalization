module

public import BCHM.Types.Graphs
public import BCHM.Valuations
import BCHM.Session3.ValMonomial
import BCHM.Session3.ValPrime
import BCHM.Session3.ValCanonical
import BCHM.Session3.GStepsSupport
import BCHM.Session1.SystemsOrders
import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import BCHM.Session2.ResolutionStalk
import BCHM.Resolution

/-! Primitive weighted orders at regular crossings. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y T : Variety k} {r : ℕ}

private lemma primitive_scale {w : Fin r → ℕ}
    (hw : ∀ i, 0 < w i) (hprim : ∀ m : ℕ, (∀ i, m ∣ w i) → m = 1)
    (g : Modification Y X) (hy : IsNormal Y.S) (F : Prime Y)
    {v : X.F → ℝ} {a : ℝ} (ha : 0 < a)
    (he : ∀ f, v f = a * (ord F (g.pull f):ℝ))
    (hi : ∀ f, ∃ z : ℤ, v f = 1 * (z:ℝ)) (f : Fin r → X.F)
    (hf : ∀ i, v (f i) = w i) : a = 1 := by
  have := primeStalkDVR hy F
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (Y.S.presheaf.stalk F.val)
  obtain ⟨z,hz⟩ := hi (g.pull.symm (germ Y F.val t))
  rw [he,RingEquiv.apply_symm_apply,ord,germ,Scheme.ord_algebraMap_irreducible ht,
    Int.cast_one,mul_one,one_mul] at hz
  have hz' : 0 < z := by exact_mod_cast (hz ▸ ha : (0:ℝ) < z)
  have h : a = (z.toNat:ℝ) := by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hz'.le]
  have hdiv (i : Fin r) : z.toNat ∣ w i := by
    have hpos : (0:ℝ) < w i := by exact_mod_cast hw i
    have hh := hf i
    rw [he] at hh
    have hi' := pos_of_mul_pos_right (hh.trans_gt hpos) ha.le
    have hq : (0:ℤ) < ord F (g.pull (f i)) := by exact_mod_cast hi'
    refine ⟨(ord F (g.pull (f i))).toNat,?_⟩
    rw [h,← Int.toNat_of_nonneg hq.le] at hh
    exact_mod_cast hh.symm
  rw [h,hprim _ hdiv,Nat.cast_one]

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

private lemma regular_crossing (hp : p.Prime) (hx : Regular X) (x : X.S)
    (t : Fin r → X.S.presheaf.stalk x) (hr : 0 < r)
    (hd : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (hprim : ∀ m : ℕ, (∀ i, m ∣ w i) → m = 1)
    (K : Divisor X) (hk : IsCanonical K) :
    ∃ (Y : Variety k) (a : Modification Y X) (F : Prime Y),
      IsNormal Y.S ∧ a.f F.val = x ∧
      (∀ i, (ord F (a.pull (germ X x (t i))) : ℝ) = w i) ∧
      LogDiscrepancy a K 0 F (∑ i, (w i:ℝ)) := by
  have hs : SubPair K 0 := ⟨hx.normal,hk,hx.realCartier _⟩
  obtain ⟨v,hi,hc,hv,hd'⟩ := Filtered.integral_weight_int hx hd ht hw
  obtain ⟨Y,hy,a,F,c,hc',he⟩ := discreteIsDivisorial hp hx v _ hd'
    ⟨_,(hv ⟨0,hr⟩).trans_ne ((Nat.cast_pos.mpr (hw _)).ne')⟩ ⟨1,one_pos,hi⟩
  have h1 := primitive_scale hw hprim a hy F hc' he hi (fun i => germ X x (t i)) hv
  subst c
  have hK := hd'.pair_zero hs
  have hcenter := hK.2.1.1.center_unique (center_modified_prime a hy F hc' he) hc
  have hv' : v = fun f => (ord F (a.pull f):ℝ) := by ext f; simpa using he f
  rw [hv'] at hK hv
  refine ⟨Y,a,F,hy,hcenter,hv,?_⟩
  obtain ⟨L,⟨hL,hpush⟩,_⟩ := canonicalLift a hx.normal hy K hk
  obtain ⟨A,hA,-⟩ := pullbackExists hx.normal hy a _ hs.2.2
  have hlog := pair_discrepancy_prime hp a hy K 0 hs L hL hpush F _ (hA F)
  have hsum := hK.2.2.unique hlog.2.2
  refine ⟨L,hL,hpush,?_⟩
  rw [hsum,sub_sub_cancel]
  exact hA F

private lemma stalk_iso_at {S T : Scheme.{u}} (q : T ⟶ S) (x : T) (h : IsoAt q (q x)) :
    IsIso (q.stalkMap x) := by
  obtain ⟨V,hx,hiso⟩ := h
  let j := (q ⁻¹ᵁ V).ι
  let y : (q ⁻¹ᵁ V).toScheme := ⟨x,hx⟩
  have hq : IsOpenImmersion (j ≫ q) := by
    rw [show j ≫ q = (q ∣_ V) ≫ V.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ q).stalkMap y) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (q.stalkMap (j y)) (j.stalkMap y)
    inferInstance hjq

omit [IsAlgClosed k] in
private lemma discrepancy_iso {a : Modification Y X} {b : Modification T Y}
    {K : Divisor X} {L : Divisor Y} {F : Prime T} {d : ℝ}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hk : RCartier K) (hl : PushesTo a L K)
    (hi : IsoAt a.f (a.f (b.f F.val))) (h : LogDiscrepancy b L 0 F d) :
    LogDiscrepancy (Resolution.compose a b) K 0 F d := by
  obtain ⟨V,hv,hiso⟩ := hi
  obtain ⟨M,hM,hm,hc⟩ := h
  obtain ⟨A,hA,_,hp⟩ := pullbackExists hx hy a K hk
  rw [add_zero] at hc
  obtain ⟨U,r,c,f,hu,hf,he,ht⟩ := hc
  refine ⟨M,hM,PushesTo.compose rfl hx hy hl hm,?_⟩
  rw [add_zero]
  refine (pullCoeffComposite (b := b) (c := Resolution.compose a b) rfl hx hy hk hA F _).mp ?_
  refine ⟨U ⊓ a.f ⁻¹ᵁ V,r,c,f,⟨hu,hv⟩,hf,fun P hP => ?_,ht⟩
  have := stalk_iso_at a.f P.val ⟨V,hP.2,hiso⟩
  let e := (asIso (a.f.stalkMap P.val)).commRingCatIsoToRingEquiv
  have hdim := ringKrullDim_eq_of_ringEquiv e
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,P.property] at hdim
  let Q : Prime X := ⟨a.f P.val,WithBot.coe_inj.mp hdim⟩
  rw [hp Q P rfl,← hl Q P rfl]
  exact he P hP.1

private lemma regular_parameters (hp : p.Prime) (hx : IsNormal X.S)
    (K : Divisor X) (hk : IsCanonical K) (hc : RCartier K) (x : X.S)
    (hr : 0 < r) (hreg : IsRegularLocalRing (X.S.presheaf.stalk x))
    (t : Fin r → X.S.presheaf.stalk x) (hd : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (hprim : ∀ m : ℕ, (∀ i, m ∣ w i) → m = 1) :
    ∃ (Y : Variety k) (a : Modification Y X) (F : Prime Y),
      IsNormal Y.S ∧ a.f F.val = x ∧
      (∀ i, (ord F (a.pull (germ X x (t i))) : ℝ) = w i) ∧
      LogDiscrepancy a K 0 F (∑ i, (w i:ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Y,a,_,hY,hiso,-⟩ := initialResolution hfrob hx
  have hy : Regular Y := hY
  obtain ⟨y,rfl⟩ := Resolution.surjective a x
  have hi := hiso _ hreg
  have := stalk_iso_at a.f y hi
  let e := (asIso (a.f.stalkMap y)).commRingCatIsoToRingEquiv
  have hdim := (ringKrullDim_eq_of_ringEquiv e).symm.trans hd
  have hgen : Ideal.span (Set.range (e ∘ t)) = IsLocalRing.maximalIdeal _ := by
    rw [Set.range_comp,← Ideal.map_span,ht,IsLocalRing.map_ringEquiv_maximalIdeal]
  obtain ⟨L,⟨hL,hpush⟩,-⟩ := canonicalLift a hx hy.normal K hk
  obtain ⟨T,b,F,hT,hf,hord,hlog⟩ :=
    regular_crossing hp hy y (e ∘ t) hr hdim hgen w hw hprim L hL
  refine ⟨T,Resolution.compose a b,F,hT,congrArg a.f hf,fun i => ?_,
    discrepancy_iso hx hy.normal hc hpush (by rw [hf]; exact hi) hlog⟩
  have he : germ Y y ((e ∘ t) i) = a.pull (germ X _ (t i)) := a.pull_stalk y _
  rw [← hord i,he]
  rfl

omit [IsAlgClosed k] in
private lemma local_weights (B : Divisor X) (S : Fin r → Prime X)
    (hi : Function.Injective S) (x : X.S) (hc : Order.coheight x = r) (hx : SNCAt B x)
    (hf : ∀ i, B (S i) = 1 ∧ x ∈ (S i).locus) :
    ∃ t : Fin r → X.S.presheaf.stalk x, ringKrullDim (X.S.presheaf.stalk x) = r ∧
      Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _ ∧
      (∀ i, LocalEquation (S i).divisor x (germ X x (t i))) ∧
      x ∉ support (B - ∑ i, (S i).divisor) := by
  obtain ⟨_,n,u,hd,hu,j,hj,h⟩ := hx
  have he : n = r := by
    rw [ringKrullDim_stalk_eq_coheight,hc] at hd
    exact_mod_cast hd.symm
  subst n
  let e (i : Fin r) : {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} :=
    ⟨S i,(hf i).1.trans_ne one_ne_zero,(hf i).2⟩
  have he : Function.Injective (j ∘ e) := fun i l h => hi (congrArg Subtype.val (hj h))
  have hs := Finite.surjective_of_injective he
  refine ⟨u ∘ (j ∘ e),hd,?_,fun i => h (e i),?_⟩
  · rw [Set.range_comp,Set.range_eq_univ.mpr hs,Set.image_univ,hu]
  intro hmem
  obtain ⟨P,hP,hp⟩ := Set.mem_iUnion₂.mp hmem
  apply Finsupp.mem_support_iff.mp hP
  rw [Finsupp.sub_apply,Finsupp.finsetSum_apply,sub_eq_zero]
  by_cases hz : B P = 0
  · have hne (i : Fin r) : S i ≠ P := fun h => zero_ne_one (hz.symm.trans (h ▸ (hf i).1))
    simp [Prime.divisor,hne,hz]
  obtain ⟨i,hij⟩ := hs (j ⟨P,hz,hp⟩)
  have hP : S i = P := congrArg Subtype.val (hj hij)
  subst P
  rw [(hf i).1,Finset.sum_eq_single i]
  · simp [Prime.divisor]
  · intro l _ hne
    simp [Prime.divisor,hi.ne hne]
  · simp

omit [IsAlgClosed k] in
private lemma away_coeff (a : Modification Y X) (F : Prime Y)
    {D : Divisor X} (h : a.f F.val ∉ support D) : PullbackCoeff a D F 0 := by
  refine ⟨⟨(support D)ᶜ,(support_closed D).isOpen_compl⟩,0,Fin.elim0,Fin.elim0,h,
    fun i => Fin.elim0 i,fun P hp => ?_,by simp⟩
  have hz : D P = 0 := by_contra (fun e => hp (support_of_coeff e))
  simp [hz]

/-- A primitive tuple of positive weights determines an unscaled divisorial
order. Components missing the stratum contribute zero to this order. -/
theorem weighted_crossing_prime (hp : p.Prime)
    (hX : QFactorial X) (K B : Divisor X) (h : Dlt K B)
    {r : ℕ} (S : Fin r → Prime X) (hi : Function.Injective S)
    (x : X.S) (hc : Order.coheight x = r) (hr : 0 < r) (hx : SNCAt B x)
    (hf : ∀ i, B (S i) = 1 ∧ x ∈ (S i).locus)
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (hprim : ∀ m : ℕ, (∀ i, m ∣ w i) → m = 1) :
    ∃ (Y : Variety k) (a : Modification Y X) (F : Prime Y),
      IsNormal Y.S ∧ a.f F.val = x ∧
      (∀ i, PullbackCoeff a (S i).divisor F (w i)) ∧
      (∀ q : Fin r → ℝ, LogDiscrepancy a K
        (B - ∑ i, q i • (S i).divisor) F (∑ i, (w i : ℝ) * q i)) ∧
      ∀ (t : X.F) (d : Fin r → ℤ) (M : Divisor X),
        Principal (M + ∑ i, (d i : ℝ) • (S i).divisor) t → x ∉ support M →
        ord F (a.pull t) = ∑ i, (w i : ℤ) * d i := by
  have hXn := h.1.2.1.1
  obtain ⟨t,hdim,hgen,he,hs⟩ := local_weights B S hi x hc hx hf
  obtain ⟨Y,a,F,hy,ha,hval,hlog⟩ :=
    regular_parameters hp hXn K h.1.2.1.2.1 (realCartierOfFactorial hX K) x hr hx.1
      t hdim hgen w hw hprim
  have hord (i : Fin r) : PullbackCoeff a (S i).divisor F (w i) := by
    obtain ⟨U,hu,heq⟩ := he i
    rw [← hval i]
    exact heq.pullCoeff a F (ha.symm ▸ hu)
  have hsum (b : Fin r → ℝ) :
      PullbackCoeff a (∑ i, b i • (S i).divisor) F (∑ i, (w i:ℝ) * b i) := by
    refine Bounded.coeffSum Finset.univ (fun i => ?_)
    rw [mul_comm]
    exact Bounded.coeffSmul (hord i) _
  refine ⟨Y,a,F,hy,ha,hord,fun q => ?_,fun u d M hu hM => ?_⟩
  · have hb : PullbackCoeff a B F (∑ i, (w i:ℝ)) := by
      have hz := away_coeff a F (show a.f F.val ∉ support (B - ∑ i, (S i).divisor) by rwa [ha])
      simpa using Bounded.coeffAdd hz (Bounded.coeffSum Finset.univ hord)
    obtain ⟨L,hL,hl,hK⟩ := hlog
    rw [add_zero] at hK
    have heq := Bounded.coeffAdd hK (hb.add_smul (hsum q) (-1))
    simp only [neg_one_smul,neg_one_mul,← sub_eq_add_neg] at heq
    refine ⟨L,hL,hl,?_⟩
    convert heq using 1
    ring
  have hz := away_coeff a F (show a.f F.val ∉ support M by rwa [ha])
  have hpull := Bounded.coeffAdd hz (hsum (fun i => (d i:ℝ)))
  rw [zero_add] at hpull
  have hh := (Bounded.coeffPrincipal hu).unique hpull hXn
  exact_mod_cast hh

end BCHM.Graphs
end
