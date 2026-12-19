module
public import BCHM.Types.Graphs
public import BCHM.Divisors
import BCHM.Session2.ResolutionChart
import BCHM.Session3.GStepsSupport
import BCHM.Session2.ResolutionProduct
import BCHM.Session5.DesIdeal
import BCHM.Session2.ResolutionPolar
import BCHM.Session3.GStepsPolarization
import BCHM.Session1.SystemsOrders
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session1.BaseEquations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import BCHM.Session2.ResolutionStalk

/-! The normalized blowup of the common ideal of sections of a Cartier multiple.
The affine charts also provide relative ampleness of the moving part. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Graphs
open Resolution
open Resolution.Chart
variable {k : Type u} [Field k] {X Y T : Variety k}

/-- A section of a principal ideal generates if and only if its image does.
In the reverse implication the given generator must stay nonzero. -/
private theorem mapped_generator {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain S] (φ : R →+* S) [IsLocalHom φ] (J : Ideal R)
    {a t : R} (ha : J = Ideal.span {a}) (ht : t ∈ J) (hne : φ a ≠ 0) :
    J.map φ = Ideal.span {φ t} ↔ J = Ideal.span {t} := by
  constructor
  · intro h
    rw [ha] at ht
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ht
    have hm : φ a ∈ Ideal.span {φ t} := by
      rw [← h]
      exact Ideal.mem_map_of_mem _ (ha.symm ▸ Ideal.mem_span_singleton_self a)
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (show φ a ∈ Ideal.span {φ t} from hm)
    rw [hb,map_mul,mul_assoc] at hc
    have hu := IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hne ((mul_one _).trans hc)).symm
    rw [hb,Ideal.span_singleton_mul_right_unit ((isUnit_map_iff φ b).mp hu),ha]
  · intro h
    rw [h,Ideal.map_span,Set.image_singleton]

private theorem chart_stalk (I : X.S.IdealSheafData) (g : Modification T X)
    (U : X.S.affineOpens) (x : T.S) (hx : g.f x ∈ U.val) :
    (I.ideal U).map (atPoint g.f U x hx).hom =
      IdealSheafData.stalk (I.comap g.f) x := by
  rw [stalk_comap,IdealSheafData.stalk_eq_map_germ _ _ U hx,Ideal.map_map]
  rfl

private theorem chart_germ (g : Modification T X)
    (U : X.S.affineOpens) [Nonempty U.val] (x : T.S) (hx : g.f x ∈ U.val) (t : Γ(X.S,U.val)) :
    algebraMap (T.S.presheaf.stalk x) T.S.functionField (atPoint g.f U x hx t) =
      g.pull (X.S.germToFunctionField U.val t) := by
  change algebraMap _ _ (g.f.stalkMap x (X.S.presheaf.germ _ _ hx t)) = _
  rw [g.pull_stalk,X.S.algebraMap_germ_eq_germToFunctionField]

private theorem chart_ne (g : Modification T X) (U : X.S.affineOpens)
    (x : T.S) (hx : g.f x ∈ U.val) {t : Γ(X.S,U.val)} (ht : t ≠ 0) :
    atPoint g.f U x hx t ≠ 0 := by
  have : Nonempty U.val := ⟨⟨_,hx⟩⟩
  have hn := (map_ne_zero g.pull).mpr
    ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
  intro e
  rw [← chart_germ g U x hx,e,map_zero] at hn
  exact hn rfl

/-- On the normalized blowup, the points where a given section generates
the pulled-back ideal form an affine open. These opens cover the model. -/
private def IdealCharts (g : Modification Y X) (I : X.S.IdealSheafData) : Prop :=
  ∀ (U : X.S.affineOpens) (y : Y.S), g.f y ∈ U.val →
    ∃ (A : Y.S.Opens) (s : Y.F), s ≠ 0 ∧ y ∈ A ∧ IsAffineOpen A ∧ A ≤ g.f ⁻¹ᵁ U.val ∧
      ∀ z : Y.S, g.f z ∈ U.val → ∃ b : Y.S.presheaf.stalk z,
        algebraMap (Y.S.presheaf.stalk z) Y.S.functionField b = s ∧
        b ∈ IdealSheafData.stalk (I.comap g.f) z ∧
        (z ∈ A ↔ IdealSheafData.stalk (I.comap g.f) z = Ideal.span {b})

private theorem normalized_charts (I : X.S.IdealSheafData) (f : Modification T X)
    (e : T.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = f.f)
    (g : Modification Y T) [AlgebraicGeometry.IsFinite g.f] :
    IdealCharts (compose f g) I := by
  intro U y hy
  have : Nonempty U.val := ⟨⟨_,hy⟩⟩
  obtain ⟨t,A,ht,ha,hA,hle,heq⟩ := opens I f.f e he U (g.f y) hy
  let s := f.pull (X.S.germToFunctionField U.val t.val)
  have hs : s ≠ 0 := (map_ne_zero f.pull).mpr
    ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
  refine ⟨g.f ⁻¹ᵁ A,g.pull s,(map_ne_zero g.pull).mpr hs,ha,hA.preimage _,fun _ h => hle h,?_⟩
  intro z hz
  let x := g.f z
  let J := IdealSheafData.stalk (I.comap f.f) x
  let b := atPoint f.f U x hz t.val
  have hb : b ∈ J := by
    rw [show J = _ from (chart_stalk I f U x hz).symm]
    exact Ideal.mem_map_of_mem _ t.property
  have hJ : IdealSheafData.stalk (I.comap (compose f g).f) z = J.map (g.f.stalkMap z).hom := by
    change IdealSheafData.stalk (I.comap (g.f ≫ f.f)) z = _
    rw [Scheme.IdealSheafData.comap_comp,stalk_comap]
  refine ⟨g.f.stalkMap z b,by rw [g.pull_stalk]; exact congrArg g.pull (chart_germ f U x hz t.val),by rw [hJ]; exact Ideal.mem_map_of_mem _ hb,?_⟩
  obtain ⟨u,V,hu,hv,_,_,hV⟩ := opens I f.f e he U x hz
  have hne := chart_ne f U x hz hu
  have hgen : J = Ideal.span {atPoint f.f U x hz u.val} :=
    (chart_stalk I f U x hz).symm.trans ((hV x hz hne).mp hv)
  have hn : g.f.stalkMap z (atPoint f.f U x hz u.val) ≠ 0 := by
    intro h
    have h' := g.pull_stalk z (atPoint f.f U x hz u.val)
    rw [h,map_zero] at h'
    exact (map_ne_zero g.pull).mpr (Scheme.algebraMap_functionField_ne_zero hne) h'.symm
  rw [hJ,mapped_generator (g.f.stalkMap z).hom J hgen hb hn]
  exact (heq x hz (chart_ne f U x hz ht)).trans
    (by rw [chart_stalk I f U x hz])

private theorem graph_charts_exist (I : X.S.IdealSheafData) (hne : I ≠ ⊥) :
    ∃ (Y : Variety k) (g : Modification Y X), IsNormal Y.S ∧ IdealCharts g I := by
  have := isIntegral_blowUp I hne
  have hp := projective_blowUp (X := X) I
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  let T : Variety k := ⟨blowUp I,blowUpToBase I ≫ X.toSpec,quasiProjective_comp (X := X) _ hp⟩
  obtain ⟨f,hf⟩ := modification_of_birational (T := T) (X := X) (blowUpToBase I)
    ⟨hp,rfl⟩ (isBirational_blowUpToBase I hne)
  obtain ⟨Y,g,hy,hfin⟩ := normalization T
  exact ⟨Y,compose f g,hy,normalized_charts I f (Iso.refl _)
    ((Category.id_comp _).trans hf.symm) g⟩

namespace IdealCharts

private def equation (J : Y.S.IdealSheafData) (s : Y.F) (x : Y.S) : Prop :=
  ∃ b : Y.S.presheaf.stalk x, algebraMap (Y.S.presheaf.stalk x) Y.S.functionField b = s ∧
    IdealSheafData.stalk J x = Ideal.span {b}

private def FramedIdeal (J : Y.S.IdealSheafData) : Prop :=
  ∀ x : Y.S, ∃ (V : Y.S.Opens) (s : Y.F), x ∈ V ∧ s ≠ 0 ∧
    ∀ y ∈ V, equation (Y := Y) J s y

private theorem frames {I : X.S.IdealSheafData} {g : Modification Y X}
    (h : IdealCharts g I) : FramedIdeal (Y := Y) (I.comap g.f) := by
  intro x
  obtain ⟨U,hU,hm,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (g.f x))
  obtain ⟨A,t,ht,ha,_,hle,he⟩ := h ⟨U,hU⟩ x hm
  refine ⟨A,t,ha,ht,fun z hz => ?_⟩
  obtain ⟨b,hb,_,hg⟩ := he z (hle hz)
  exact ⟨b,hb,hg.mp hz⟩

private theorem ord_le {J : Y.S.IdealSheafData} (P : Prime Y) (s : Y.F) (hs : s ≠ 0)
    (he : equation (Y := Y) J s P.val) (b : Y.S.presheaf.stalk P.val) (hb : b ≠ 0)
    (hm : b ∈ IdealSheafData.stalk J P.val) :
    ord P s ≤ ord P (algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField b) := by
  obtain ⟨t, ht, h⟩ := he
  rw [h] at hm
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hm
  have hn : u ≠ 0 := fun h => hb (hu.trans (by rw [h, mul_zero]))
  rw [hu, map_mul, ht, ord, ord, Scheme.ord_mul hs (Scheme.algebraMap_functionField_ne_zero hn)]
  exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hn)

private theorem ord_eq {J : Y.S.IdealSheafData} (P : Prime Y) (s t : Y.F) (hs : s ≠ 0) (ht : t ≠ 0)
    (he : equation (Y := Y) J s P.val) (he' : equation (Y := Y) J t P.val) :
    ord P s = ord P t := by
  have aux {s t : Y.F} (hs : s ≠ 0) (ht : t ≠ 0) (he : equation (Y := Y) J s P.val)
      (he' : equation (Y := Y) J t P.val) : ord P s ≤ ord P t := by
    obtain ⟨b, hb, hgen⟩ := he'
    have hn : b ≠ 0 := fun h => ht (hb.symm.trans (by rw [h, map_zero]))
    rw [← hb]
    exact ord_le P s hs he b hn (by rw [hgen]; exact Ideal.mem_span_singleton_self _)
  exact le_antisymm (aux hs ht he he') (aux ht hs he' he)

private theorem divisor (J : Y.S.IdealSheafData) (hJ : FramedIdeal (Y := Y) J) :
    ∃ G : Divisor Y, Cartier G ∧ 0 ≤ G ∧ 
      ∀ (P : Prime Y) (s : Y.F), s ≠ 0 → equation (Y := Y) J s P.val → G P = (ord P s : ℝ) := by
  choose V s hv hs he using hJ
  let g (P : Prime Y) := (ord P (s P.val) : ℝ)
  have hg (P : Prime Y) (t : Y.F) (ht : t ≠ 0) (h : equation (Y := Y) J t P.val) :
      g P = (ord P t : ℝ) :=
    congrArg Int.cast (ord_eq P _ _ (hs P.val) ht (he _ _ (hv _)) h)
  have := Y.compact
  obtain ⟨a, ha⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set Y.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  have hfin : (Function.support g).Finite := by
    apply (a.finite_toSet.biUnion (fun x _ => finiteOrderSupport (s x))).subset
    intro P hp
    obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.mp (ha (Set.mem_univ P.val))
    exact Set.mem_iUnion₂.mpr ⟨x, hx, fun h0 =>
      hp ((hg P _ (hs x) (he x _ hm)).trans (by simp [h0]))⟩
  refine ⟨Finsupp.ofSupportFinite g hfin, fun x =>
    ⟨V x, s x, hv x, hs x, fun P hp => hg P _ (hs x) (he x _ hp)⟩, ?_, hg⟩
  · intro P
    obtain ⟨b,hb,_⟩ := he P.val P.val (hv P.val)
    have hn : b ≠ 0 := fun h => hs _ (hb.symm.trans (by rw [h,map_zero]))
    change 0 ≤ (ord P (s P.val) : ℝ)
    rw [← hb]
    exact Int.cast_nonneg (Scheme.ord_algebraMap_nonneg hn)

private theorem generates_iff (hy : IsNormal Y.S) (J : Y.S.IdealSheafData)
    (hJ : FramedIdeal (Y := Y) J)
    (G : Divisor Y) (hg : ∀ (P : Prime Y) (s : Y.F), s ≠ 0 →
      equation (Y := Y) J s P.val → G P = (ord P s : ℝ))
    (s : Y.F) (hs : s ≠ 0) (x : Y.S) :
    GeneratesAt (-G) 1 s x → equation (Y := Y) J s x := by
  rintro ⟨_, A, hA, h⟩
  obtain ⟨V, t, hv, ht, he⟩ := hJ x
  obtain ⟨u, hu, hu'⟩ := Session1.germ_unit_of_order_zero hy
    (show x ∈ A ⊓ V from ⟨hA, hv⟩) (s/t) (div_ne_zero hs ht) (by
      intro P hp
      have heq := h P hp.1
      rw [Finsupp.neg_apply, Nat.cast_one, one_mul, ← sub_eq_add_neg, hg P _ ht (he _ hp.2)] at heq
      rw [ord, Scheme.ord_div _ hs ht]
      exact sub_eq_zero.mpr (Int.cast_injective (α := ℝ) (sub_eq_zero.mp heq)))
  obtain ⟨b, hb, hgen⟩ := he x hv
  refine ⟨b*u, ?_, ?_⟩
  · rw [map_mul, hb, hu', mul_div_cancel₀ _ ht]
  · rw [Ideal.span_singleton_mul_right_unit hu]
    exact hgen

private theorem negative_ample (g : Modification Y X) (hy : IsNormal Y.S) (I : X.S.IdealSheafData)
    (h : IdealCharts g I) (G : Divisor Y) (hc : Cartier G)
    (hg : ∀ (P : Prime Y) (s : Y.F), s ≠ 0 →
      equation (Y := Y) (I.comap g.f) s P.val → G P = (ord P s : ℝ)) :
    AmpleCartier g.f (-G) := by
  refine ⟨Session1.cartier_neg hc,fun U x hx => ?_⟩
  obtain ⟨A,t,ht,ha,hA,hle,he⟩ := h U x hx
  refine ⟨1,t,A,one_pos,(unroundedSectionTest _ _ _ _ ht).mpr ?_,ha,hA,fun y => ?_⟩
  · intro P hp
    obtain ⟨V,s,hv,hs,hgen⟩ := frames h P.val
    obtain ⟨b,hb,hb',_⟩ := he P.val hp
    have hn : b ≠ 0 := fun e => ht (hb.symm.trans (by rw [e,map_zero]))
    have hle := ord_le P s hs (hgen _ hv) b hn hb'
    rw [hb] at hle
    rw [Finsupp.neg_apply,Nat.cast_one,one_mul,← sub_eq_add_neg,hg P _ hs (hgen _ hv)]
    exact sub_nonneg.mpr (Int.cast_le.mpr hle)
  constructor
  · intro hm
    refine ⟨hle hm,ht,A,hm,fun P hp => ?_⟩
    obtain ⟨b,hb,_,heq⟩ := he P.val (hle hp)
    rw [Finsupp.neg_apply,Nat.cast_one,one_mul,hg P _ ht ⟨b,hb,heq.mp hp⟩,add_neg_cancel]
  · rintro ⟨hu,hh⟩
    obtain ⟨b,hb,hgen⟩ := generates_iff hy _ (frames h) G hg t ht y hh
    obtain ⟨c,hc,_,heq⟩ := he y hu
    have hcb := FaithfulSMul.algebraMap_injective (Y.S.presheaf.stalk y)
      Y.S.functionField (hc.trans hb.symm)
    exact heq.mpr (by rw [hcb]; exact hgen)

end IdealCharts

/-- A projective model where the given ideal has a Cartier equation,
with the whole inverse image of its zero set as support. -/
theorem ideal_polarization (I : X.S.IdealSheafData) (hne : I ≠ ⊥) :
    ∃ (Y : Variety k) (g : Modification Y X) (H : Divisor Y),
      IsNormal Y.S ∧ Cartier H ∧ 0 ≤ H ∧ AmpleCartier g.f (-H) ∧
      support H = g.f ⁻¹' (I.support : Set X.S) := by
  obtain ⟨Y,g,hy,hg⟩ := graph_charts_exist (X := X) I hne
  have hf := IdealCharts.frames hg
  let J := I.comap g.f
  obtain ⟨H,hc,hH,hord⟩ := IdealCharts.divisor J hf
  refine ⟨Y,g,H,hy,hc,hH,IdealCharts.negative_ample g hy I hg H hc hord,?_⟩
  have hs : (J.support : Set Y.S) = g.f ⁻¹' (I.support : Set X.S) := by
    unfold J
    rw [Scheme.IdealSheafData.support_comap] <;> rfl
  rw [← hs]
  refine Set.Subset.antisymm ?_ ?_
  · intro y h
    obtain ⟨P,hP,hp⟩ := Set.mem_iUnion₂.mp h
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) J.support.isClosed hp
    by_contra hn
    obtain ⟨V,s,hv,hs,hgen⟩ := hf P.val
    obtain ⟨b,hb,hb'⟩ := hgen P.val hv
    have ht := (IdealSheafData.stalk_eq_top_iff_notMem_support J _).mpr hn
    have hu := Ideal.span_singleton_eq_top.mp (hb'.symm.trans ht)
    apply Finsupp.mem_support_iff.mp hP
    rw [hord P s hs (hgen _ hv),← hb,ord,
      Scheme.ord_algebraMap_eq_zero_of_isUnit hu,Int.cast_zero]
  · intro y hyJ
    by_contra hn
    let U : Y.S.Opens := ⟨(support H)ᶜ,(support_closed H).isOpen_compl⟩
    have he : GeneratesAt (-H) 1 1 y := by
      refine ⟨one_ne_zero,U,hn,fun P hp => ?_⟩
      have hz : H P = 0 := by_contra fun h => hp (support_of_coeff h)
      simp [hz,ord,Scheme.ord_one]
    obtain ⟨b,hb,hb'⟩ := IdealCharts.generates_iff hy J hf H hord 1 one_ne_zero y he
    have hb1 : b = 1 := IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField
      (hb.trans (map_one _).symm)
    exact (IdealSheafData.stalk_eq_top_iff_notMem_support J y).mp
      (by rw [hb',hb1,Ideal.span_singleton_one]) hyJ

open Session1

private theorem member_power {G H : Divisor X} {m : ℕ} {f t : X.F} {x : X.S}
    (h : Member G f H) (ht : LocalEquation (m • G) x t) :
    LocalEquation (m • H) x (t * f^m) := by
  have hp : Principal (m • (H-G)) (f^m) := by
    refine ⟨pow_ne_zero _ h.1.1,fun P => ?_⟩
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,h.1.2,ord,ord,Scheme.ord_pow,Int.cast_mul,
      Int.cast_natCast]
  have hh : LocalEquation (m • (H-G)) x (f^m) := ⟨⊤,trivial,hp.1,fun P _ => hp.2 P⟩
  simpa [← smul_add,add_comm G] using frame_mul ht hh

private theorem member_cartier {G H : Divisor X} {m : ℕ} {f : X.F}
    (h : Member G f H) (hc : Cartier (m • G)) : Cartier (m • H) := by
  apply cartier_of_frames
  intro x
  obtain ⟨t,ht⟩ := frames_of_cartier hc x
  exact ⟨_,member_power h ht⟩

variable {ι : Type u} {G : Divisor X} {f : ι → X.F} {D : ι → Divisor X} {m : ℕ}

/-- Use all nonzero sections of the given system. No choice of a basis is needed. -/
private theorem member_ideal [Nonempty ι] (hx : IsNormal X.S)
    (hm : ∀ i, Member G (f i) (D i)) (hc : Cartier (m • G)) :
    ∃ I : X.S.IdealSheafData, I ≠ ⊥ ∧ ∀ x t, LocalEquation (m • G) x t →
      ∃ z : ι → X.S.presheaf.stalk x,
        (∀ i, algebraMap (X.S.presheaf.stalk x) X.S.functionField (z i) = t * f i^m) ∧
        IdealSheafData.stalk I x = Ideal.span (Set.range z) := by
  let I := ⨆ i, NV.vanishingSheaf hx (m • D i)
  have hi (x : X.S) (t : X.F) (ht : LocalEquation (m • G) x t) :
      ∃ z : ι → X.S.presheaf.stalk x,
        (∀ i, algebraMap (X.S.presheaf.stalk x) X.S.functionField (z i) = t * f i^m) ∧
        IdealSheafData.stalk I x = Ideal.span (Set.range z) := by
    choose z hz he using fun i =>
      NV.vanishingStalk hx (nsmul_nonneg (hm i).2 m) (member_power (hm i) ht)
    refine ⟨z,hz,?_⟩
    unfold I
    rw [NV.stalkSup (X := X),iSup_congr he]
    refine le_antisymm (iSup_le fun i => (Ideal.span_singleton_le_iff_mem _).mpr ?_)
      (Ideal.span_le.mpr ?_)
    · exact Ideal.subset_span ⟨i,rfl⟩
    · rintro _ ⟨i,rfl⟩
      exact le_iSup (fun i => Ideal.span {z i}) i (Ideal.mem_span_singleton_self _)
  refine ⟨I,?_,hi⟩
  intro hb
  let i : ι := Classical.arbitrary _
  obtain ⟨x⟩ := (inferInstance : Nonempty X.S)
  obtain ⟨t,ht⟩ := frames_of_cartier hc x
  obtain ⟨z,hz,he⟩ := hi x t ht
  obtain ⟨_,_,ht0,_⟩ := ht
  have hmem : z i ∈ IdealSheafData.stalk I x := by
    rw [he]; exact Ideal.subset_span ⟨i,rfl⟩
  obtain ⟨U,hU,hx',_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx',hb] at hmem
  change z i ∈ Ideal.map _ ⊥ at hmem
  rw [Ideal.map_bot,Ideal.mem_bot] at hmem
  exact mul_ne_zero ht0 (pow_ne_zero _ (hm i).1.1) ((hz i).symm.trans (by rw [hmem,map_zero]))

private theorem specialized_ord {y : Y.S} (P : Prime Y) (hp : P.val ⤳ y)
    (b : Y.S.presheaf.stalk y) (hb : b ≠ 0) :
    0 ≤ ord P (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField b) := by
  have eq : algebraMap _ Y.S.functionField (Y.S.presheaf.stalkSpecializes hp b) =
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField b := by
    have he := Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) b
  have hn : Y.S.presheaf.stalkSpecializes hp b ≠ 0 := by
    intro h
    exact Scheme.algebraMap_functionField_ne_zero hb (eq.symm.trans (by rw [h,map_zero]))
  rw [← eq]
  exact Scheme.ord_algebraMap_nonneg hn

private theorem ord_at_generator {y : Y.S} {J : Y.S.IdealSheafData} {s : Y.F}
    (hs : s ≠ 0) (he : IdealCharts.equation (Y := Y) J s y)
    (P : Prime Y) (hp : P.val ⤳ y) (b : Y.S.presheaf.stalk y) (hb : b ≠ 0)
    (hm : b ∈ IdealSheafData.stalk J y) :
    ord P s ≤ ord P (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField b) := by
  obtain ⟨t,ht,h⟩ := he
  rw [h] at hm
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hm
  have hn : u ≠ 0 := fun h => hb (hu.trans (by rw [h,mul_zero]))
  rw [hu,map_mul,ht,ord,ord,Scheme.ord_mul hs (Scheme.algebraMap_functionField_ne_zero hn)]
  exact le_add_of_nonneg_right (specialized_ord P hp u hn)

/-- In a local ring one of the prescribed generators of an invertible ideal
generates it by itself. Thus one pulled-back member has zero moving part
through the given point. -/
private theorem member_local_attains (g : Modification Y X)
    (hx : IsNormal X.S) (I : X.S.IdealSheafData)
    (hi : ∀ x t, LocalEquation (m • G) x t →
      ∃ z : ι → X.S.presheaf.stalk x,
        (∀ i, algebraMap (X.S.presheaf.stalk x) X.S.functionField (z i) = t * f i^m) ∧
        IdealSheafData.stalk I x = Ideal.span (Set.range z))
    (hm : ∀ i, Member G (f i) (D i)) (hc : Cartier (m • G))
    (H : ι → Divisor Y) (hH : ∀ i, PullsTo g (m • D i) (H i))
    (F : Divisor Y) (hf : IdealCharts.FramedIdeal (Y := Y) (I.comap g.f))
    (hF : ∀ (P : Prime Y) (s : Y.F), s ≠ 0 →
      IdealCharts.equation (Y := Y) (I.comap g.f) s P.val → F P = (ord P s : ℝ)) :
    (∀ i, F ≤ H i) ∧ ∀ y : Y.S, ∃ i, y ∉ support (H i - F) := by
  constructor
  · intro i P
    obtain ⟨t,ht⟩ := frames_of_cartier hc (g.f P.val)
    obtain ⟨z,hz,he⟩ := hi _ t ht
    let b := g.f.stalkMap P.val (z i)
    have hb : b ∈ IdealSheafData.stalk (I.comap g.f) P.val := by
      rw [stalk_comap,he]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i,rfl⟩)
    have hval : algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField b =
        g.pull (t * f i^m) := by
      unfold b
      rw [g.pull_stalk,hz]
    obtain ⟨V,hv,ht'⟩ := member_power (hm i) ht
    have hb0 : b ≠ 0 := by
      intro e
      exact (map_ne_zero g.pull).mpr ht'.1 (hval.symm.trans (by rw [e,map_zero]))
    obtain ⟨A,s,ha,hs,hgen⟩ := hf P.val
    have hl := IdealCharts.ord_le P s hs (hgen _ ha) b hb0 hb
    rw [hval] at hl
    rw [hF P s hs (hgen _ ha),(hH i P).unique (ht'.pullCoeff g P hv) hx]
    exact Int.cast_le.mpr hl
  intro y
  obtain ⟨t,ht⟩ := frames_of_cartier hc (g.f y)
  obtain ⟨z,hz,he⟩ := hi _ t ht
  obtain ⟨A,s,ha,hs,hgen⟩ := hf y
  obtain ⟨b,hb,heq⟩ := hgen y ha
  have hb0 : b ≠ 0 := fun e => hs (hb.symm.trans (by rw [e,map_zero]))
  let u (i : ι) := g.f.stalkMap y (z i)
  have hu : Ideal.span (Set.range u) = Ideal.span {b} := by
    rw [stalk_comap,he,Ideal.map_span,← Set.range_comp] at heq
    exact heq
  obtain ⟨i,hi',hd⟩ := graph_local_member u hb0 hu
  have hui : IdealSheafData.stalk (I.comap g.f) y = Ideal.span {u i} := by
    rw [heq,← hu]
    exact le_antisymm (Ideal.span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact Ideal.mem_span_singleton.mpr (hd j))) ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.subset_span ⟨i,rfl⟩))
  have hval : algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (u i) =
      g.pull (t * f i^m) := by
    unfold u
    rw [g.pull_stalk,hz]
  obtain ⟨V,hv,ht'⟩ := member_power (hm i) ht
  have hs' : g.pull (t * f i^m) ≠ 0 := (map_ne_zero _).mpr ht'.1
  have hgi : IdealCharts.equation (Y := Y) (I.comap g.f) (g.pull (t * f i^m)) y :=
    ⟨_,hval,hui⟩
  refine ⟨i,fun h => ?_⟩
  obtain ⟨P,hP,hpy⟩ := Set.mem_iUnion₂.mp h
  have hp : P.val ⤳ y := specializes_iff_mem_closure.mpr hpy
  have le₁ := ord_at_generator hs' hgi P hp b hb0 (by rw [heq]; exact Ideal.mem_span_singleton_self _)
  have le₂ := ord_at_generator hs (hgen y ha) P hp (u i) hi'
    (by rw [hui]; exact Ideal.mem_span_singleton_self _)
  rw [hb] at le₁
  rw [hval] at le₂
  have hva : P.val ∈ A := hp.mem_open A.isOpen ha
  have hv' : g.f P.val ∈ V := hp.mem_open (g.f ⁻¹ᵁ V).isOpen hv
  apply Finsupp.mem_support_iff.mp hP
  rw [Finsupp.sub_apply,hF P s hs (hgen P.val hva),(hH i P).unique
    (ht'.pullCoeff g P hv') hx,le_antisymm le₁ le₂,sub_self]

private theorem multiple_ample {π : Y.S ⟶ X.S} {D : Divisor Y}
    (hd : Cartier D) (hm : 0 < m) (ha : AmpleCartier π (m • D)) : AmpleCartier π D := by
  refine ⟨hd,fun V y hy => ?_⟩
  obtain ⟨n,t,A,hn,hs,hy',ha,hb⟩ := ha.2 V y hy
  refine ⟨n*m,t,A,Nat.mul_pos hn hm,?_,hy',ha,fun z => ?_⟩
  · simpa only [IsSection,Finsupp.nsmul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc] using hs
  · simpa only [GeneratesAt,Finsupp.nsmul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc] using hb z

private theorem residual_ample (hx : IsNormal X.S) (hy : IsNormal Y.S) (g : Modification Y X)
    {M F H : Divisor Y} {D : Divisor X} (hc : Cartier M) (hm : 0 < m)
    (he : m • M = H - F) (ha : AmpleCartier g.f (-F))
    (hD : Cartier D) (hH : Cartier H) (hpull : PullsTo g D H) : AmpleCartier g.f M := by
  apply multiple_ample hc hm
  rw [he,show H-F = -F-(-H) by abel]
  apply Resolution.ample_twist hy g _ _ ha (cartier_neg hH)
  intro x
  obtain ⟨U,t,hx',heq⟩ := hD x
  have ht : g.pull t ≠ 0 := (map_ne_zero g.pull).mpr heq.1
  refine ⟨U,(g.pull t)⁻¹,hx',inv_ne_zero ht,fun P hP => ?_⟩
  rw [Finsupp.neg_apply,(hpull P).unique ((show EquationOn D U t from heq).pullCoeff g P hP) hx,
    ord,ord,Scheme.ord_inv,Int.cast_neg]

/-- Where the j-th member attains the minimum, the rational function
fᵢ/fⱼ is an equation of the i-th moving divisor. This removes the common
Cartier multiple without extracting a root in the function field. -/
private theorem residual_cartier (hx : IsNormal X.S) (g : Modification Y X)
    (hc : Cartier (m • G)) (hm : 0 < m)
    (hD : ∀ i, Member G (f i) (D i)) (H : ι → Divisor Y)
    (hH : ∀ i, PullsTo g (m • D i) (H i)) (F : Divisor Y)
    (hs : ∀ y : Y.S, ∃ i, y ∉ support (H i - F))
    (i : ι) : Cartier ((m:ℝ)⁻¹ • (H i - F)) := by
  intro y
  obtain ⟨j,hj⟩ := hs y
  let U : Y.S.Opens := ⟨(support (H j - F))ᶜ,(support_closed _).isOpen_compl⟩
  let a (i : ι) := g.pull (f i)
  have ha (i : ι) : a i ≠ 0 := (map_ne_zero g.pull).mpr (hD i).1.1
  refine ⟨U,a i / a j,hj,div_ne_zero (ha i) (ha j),fun P hp => ?_⟩
  have hz : H j P = F P := sub_eq_zero.mp (show H j P - F P = 0 from by
    by_contra hn
    exact hp (support_of_coeff (D := H j - F) hn))
  obtain ⟨t,ht⟩ := frames_of_cartier hc (g.f P.val)
  have hv (i : ι) : H i P = (ord P (g.pull t):ℝ) + m * (ord P (a i):ℝ) := by
    obtain ⟨V,hv,he⟩ := member_power (hD i) ht
    have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
    have ht' := (map_ne_zero g.pull).mpr ht0
    rw [(hH i P).unique (he.pullCoeff g P hv) hx,map_mul,map_pow]
    change (ord P (g.pull t * a i ^ m):ℝ) = _
    rw [ord,Scheme.ord_mul ht' (pow_ne_zero _ (ha _)),Scheme.ord_pow,Int.cast_add,
      Int.cast_mul,Int.cast_natCast]
    rfl
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.sub_apply,← hz,hv,hv]
  rw [show ord P (a i / a j) = ord P (a i) - ord P (a j) from
    Scheme.ord_div _ (ha i) (ha j),Int.cast_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_assoc,inv_mul_cancel₀ hm',one_mul]

theorem normalized_members [Nonempty ι] (hx : IsNormal X.S)
    (hD : ∀ i, Member G (f i) (D i)) (hm : 0 < m) (hc : Cartier (m • G)) :
    ∃ (Y : Variety k) (g : Modification Y X) (B : Divisor Y) (M : ι → Divisor Y),
      IsNormal Y.S ∧ QCartier B ∧ 0 ≤ B ∧
      (∀ i, 0 ≤ M i ∧ AmpleCartier g.f (M i) ∧ PullsTo g (D i) (B + M i)) ∧
      ∀ y : Y.S, ∃ i, y ∉ support (M i) := by
  obtain ⟨I,hne,hi⟩ := member_ideal hx hD hc
  obtain ⟨Y,g,hy,hg⟩ := graph_charts_exist (X := X) I hne
  obtain ⟨F,hcF,hF,hord⟩ := IdealCharts.divisor _ (IdealCharts.frames hg)
  have ha := IdealCharts.negative_ample g hy I hg F hcF hord
  choose H hH hcH using fun i => (member_cartier (hD i) hc).pull hx g
  obtain ⟨hle,hs⟩ := member_local_attains g hx I hi hD hc H hH F (IdealCharts.frames hg) hord
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let B := (m:ℝ)⁻¹ • F
  let M := fun i => (m:ℝ)⁻¹ • (H i - F)
  have he (A : Divisor Y) : m • ((m:ℝ)⁻¹ • A) = A := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hm'.ne',one_smul]
  refine ⟨Y,g,B,M,hy,⟨m,hm,by rw [show m • B = F from he F]; exact hcF⟩,
    smul_nonneg (inv_pos.mpr hm').le hF,fun i => ?_,fun y => ?_⟩
  · have hcar : Cartier (M i) := residual_cartier hx g hc hm hD H hH F hs i
    refine ⟨smul_nonneg (inv_pos.mpr hm').le (sub_nonneg.mpr (hle i)),
      residual_ample hx hy g hcar hm (he _) ha (member_cartier (hD i) hc) (hcH i) (hH i),fun P => ?_⟩
    have hp := Bounded.coeffSmul (hH i P) (m:ℝ)⁻¹
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hm'.ne',one_smul] at hp
    have hBM : B + M i = (m:ℝ)⁻¹ • H i := by
      unfold B M
      rw [← smul_add,add_comm F,sub_add_cancel]
    rw [hBM,Finsupp.smul_apply,smul_eq_mul]
    exact hp
  · obtain ⟨i,hi⟩ := hs y
    refine ⟨i,fun h => ?_⟩
    obtain ⟨P,hP,hpy⟩ := Set.mem_iUnion₂.mp h
    refine hi (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (fun hz =>
      Finsupp.mem_support_iff.mp hP ?_),hpy⟩)
    simp only [M,Finsupp.smul_apply,hz,smul_zero]

private theorem graph_properties {B : Divisor Y} {V : Set X.F} (hx : IsNormal X.S)
    (hs : LinearSystem G V) (g : Modification Y X) (hg : GraphModel G V g B) :
    support B = g.f ⁻¹' BaseSet G V ∧ ∀ P : Prime Y, SystemOrder G V g P (B P) := by
  obtain ⟨hy,_,hb,M,hM,hs'⟩ := hg
  constructor
  · ext y
    constructor
    · intro h t ht A ha
      obtain ⟨P,hP,hpy⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨hn,-,hp⟩ := hM t ht A ha
      have hpos : 0 < B P := lt_of_le_of_ne (hb P) (Ne.symm (Finsupp.mem_support_iff.mp hP))
      have hpos' : 0 < (B + M t) P := add_pos_of_pos_of_nonneg hpos (hn P)
      exact pull_support_subset hx hp (Set.mem_iUnion₂.mpr
        ⟨P,Finsupp.mem_support_iff.mpr hpos'.ne',hpy⟩)
    · intro hy'
      obtain ⟨t,ht,ht0,hfree⟩ := hs' y
      obtain ⟨A,ha⟩ := hs.2.2 t ht ht0
      obtain ⟨m,hm,hc⟩ := hs.1
      have hq : QCartier A := ⟨m,hm,member_cartier ha hc⟩
      have hmem : y ∈ support (B + M t) := by
        rw [pull_support_eq hx hy hq ha.2 (hM _ ht _ ha).2.2]
        exact hy' t ht A ha
      obtain ⟨P,hP,hpy⟩ := Set.mem_iUnion₂.mp hmem
      have hz : M t P = 0 := by
        by_contra hn
        exact hfree (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,hpy⟩)
      exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr
        (fun h0 => Finsupp.mem_support_iff.mp hP (by simp [hz,h0])),hpy⟩
  intro P
  obtain ⟨t,ht,ht0,hfree⟩ := hs' P.val
  obtain ⟨A,ha⟩ := hs.2.2 t ht ht0
  have hz : M t P = 0 := by_contra fun hn => hfree (support_of_coeff hn)
  refine ⟨⟨t,ht,A,ha,by simpa [hz] using (hM t ht A ha).2.2 P⟩,?_⟩
  rintro d ⟨u,hu,L,hl,hp⟩
  obtain ⟨hn,-,hL⟩ := hM _ hu _ hl
  rw [hp.unique (hL P) hx,Finsupp.add_apply]
  exact le_add_of_nonneg_right (hn P)

/-- Separate the fixed and moving parts on a normalized blowup. The fixed
divisor has the prescribed support and the minimal order on every prime. -/
theorem normalized_system_graph (hx : IsNormal X.S) (G : Divisor X)
    (V : Set X.F) (h : LinearSystem G V) :
    ∃ (T : Variety k) (g : Modification T X) (D : Divisor T),
      GraphModel G V g D ∧ support D = g.f ⁻¹' BaseSet G V ∧
      ∀ E : Prime T, SystemOrder G V g E (D E) := by
  let L := {t : X.F // t ∈ V ∧ t ≠ 0}
  obtain ⟨t,ht,ht0⟩ := h.2.1.1
  have : Nonempty L := ⟨⟨t,ht,ht0⟩⟩
  choose A hA using fun i : L => h.2.2 _ i.property.1 i.property.2
  obtain ⟨m,hm,hc⟩ := h.1
  obtain ⟨Y,g,B,M,hy,hq,hb,hM,hfree⟩ := normalized_members hx hA hm hc
  let N (u : X.F) := if hu : u ∈ V ∧ u ≠ 0 then M ⟨u,hu⟩ else 0
  have hN (i : L) : N i.val = M i := dite_eq_left i.property
  have hg : GraphModel G V g B := by
    refine ⟨hy,hq,hb,N,fun u hu H hh => ?_,fun y => ?_⟩
    · let i : L := ⟨u,hu,hh.1.1⟩
      have he : H = A i := by
        ext P
        have e : (H - G) P = (A i - G) P := (hh.1.2 P).trans ((hA i).1.2 P).symm
        rw [Finsupp.sub_apply,Finsupp.sub_apply] at e
        linarith
      rw [he,show N u = M i from hN i]
      exact hM i
    obtain ⟨i,hi⟩ := hfree y
    exact ⟨i.val,i.property.1,i.property.2,by rwa [hN]⟩
  exact ⟨Y,g,B,hg,graph_properties hx h g hg⟩

end BCHM.Graphs
end
