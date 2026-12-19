module

public import BCHM.Types.Directed
import BCHM.Session5.DesModels
import BCHM.Session1.Linear
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.Rational
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strictness of the effective difference on a scaling graph

Choose relatively ample sections generating at the two centres of a given
prime of the graph. Their real principal divisors descend to the common base.
Their sum upstairs is the graph difference plus two effective divisors of
sections. If the graph difference has zero coefficient, all three summands
vanish over a neighbourhood of the image. Each contraction is then locally
affine by the chosen sections and hence an isomorphism.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed

variable {k : Type u} [Field k] {X Z W : Variety k}

set_option backward.isDefEq.respectTransparency false in
private theorem iso_restrict {S T : Scheme.{u}} {f : S ⟶ T} {V : T.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen (f ⁻¹ᵁ V)) :
    IsIso (f ∣_ V) ↔ IsIso (f.app V) := by
  have : IsAffine V := hV
  refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans <|
    (and_iff_right hU).trans ?_
  rw [Scheme.Hom.app_eq_appLE]
  simp only [morphismRestrict_app', TopologicalSpace.Opens.map_top]
  congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]

private theorem isomorphism_near {f : X.S ⟶ Z.S} (hf : Contraction f)
    (V : Z.S.affineOpens) (U : Z.S.Opens) (z : Z.S) (hz : z ∈ V.1) (hz' : z ∈ U)
    (O : X.S.Opens) (ho : IsAffineOpen O) (h₁ : f ⁻¹ᵁ U ≤ O) (h₂ : O ≤ f ⁻¹ᵁ V.1) :
    IsoAt f z := by
  obtain ⟨s, hs, hm⟩ := V.property.exists_basicOpen_le (V := U) ⟨z, hz'⟩ hz
  refine ⟨Z.S.basicOpen s, hm, (iso_restrict (V.property.basicOpen s) ?_).mpr (hf.2.2.2 _)⟩
  have h := ho.basicOpen (X.S.presheaf.map (homOfLE h₂).op (f.app V.1 s))
  rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen,
      inf_eq_right.mpr ((f.preimage_mono hs).trans h₁)] at h
  exact h

private theorem coeff_local_nonneg {a : Modification W X} (hx : IsNormal X.S)
    (V : X.S.Opens) {D : Divisor X} {E : Prime W} (hv : a.f E.val ∈ V)
    {d : ℝ} (hd : PullbackCoeff a D E d)
    (he : ∀ P : Prime X, P.val ∈ V → 0 ≤ D P) : 0 ≤ d := by
  let D' := D.filter (fun P => P.val ∈ V)
  have he' : 0 ≤ D' := by
    intro P
    by_cases h : P.val ∈ V
    · simpa [D',h] using he P h
    · simp [D',h]
  apply PullbackCoeff.nonneg _ hx he' (a := a) (E := E)
  obtain ⟨U,n,c,f,hu,hf,h,hd⟩ := hd
  exact ⟨U ⊓ V, n, c, f, ⟨hu,hv⟩, hf, fun P hp =>
    by
      change (if P.val ∈ V then D P else 0) = _
      rw [ite_eq_left (show P.val ∈ V from hp.2), h P hp.1], hd⟩

private theorem mappedOrder {r : ℕ} (c : Fin r → ℝ) (φ : ℝ →ₗ[ℚ] ℚ) (n : Fin r → ℤ)
    (hn : ∀ i, φ (c i) = n i) (f : Fin r → X.F) (hf : ∀ i, f i ≠ 0) (P : Prime X) :
    φ (∑ i, c i * (ord P (f i) : ℝ)) = (ord P (∏ i, f i ^ n i) : ℚ) := by
  unfold ord
  rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (hf i)), Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, hn, zsmul_eq_mul,
    Int.cast_mul, mul_comm]

/-- An effective local divisor with vanishing order above the centre
vanishes on a neighbourhood of the centre. -/
theorem zero_near {a : Modification W X} (hx : IsNormal X.S) (hw : IsNormal W.S)
    (V : X.S.Opens) {D : Divisor X} {E : Prime W} (hv : a.f E.val ∈ V)
    (hd : PullbackCoeff a D E 0) (he : ∀ P : Prime X, P.val ∈ V → 0 ≤ D P) :
    ∃ O : X.S.Opens, a.f E.val ∈ O ∧ O ≤ V ∧ ∀ P : Prime X, P.val ∈ O → D P = 0 := by
  obtain ⟨U,r,c,f,hu,hf,hD,h₀⟩ := hd
  let S := D.support.filter (fun P => P.val ∈ V) |>.image D
  have hs : ∀ x ∈ S, 0 < x := by
    intro x h
    obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
    exact lt_of_le_of_ne (he P hv) (Finsupp.mem_support_iff.mp hp).symm
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional c S hs
  let t := ∏ i, f i ^ n i
  have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hf i)
  have hp (P : Prime X) (hy : P.val ∈ V) (h : D P ≠ 0) : 0 < φ (D P) :=
    hφ _ (Finset.mem_image_of_mem D (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,hy⟩))
  have ht (P : Prime X) (hy : P.val ∈ U ⊓ V) : 0 ≤ ord P t := by
    have h : 0 ≤ φ (D P) := by
      by_cases hm : D P = 0
      · simp [hm]
      · exact (hp P hy.2 hm).le
    rw [hD P hy.1, mappedOrder c φ n hn f hf P] at h
    exact_mod_cast h
  have hz : ord E (a.pull t) = 0 := by
    have h := congrArg φ h₀.symm
    rw [mappedOrder c φ n hn (fun i => a.pull (f i))
      (fun i => (map_ne_zero_iff _ a.pull.injective).mpr (hf i)) E, map_zero] at h
    simp only [t,map_prod,map_zpow₀]
    exact_mod_cast h
  have hu' : a.f E.val ∈ U ⊓ V := ⟨hu,hv⟩
  have : Nonempty (U ⊓ V : X.S.Opens) := ⟨⟨_,hu'⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx (U ⊓ V) t ht
  refine ⟨X.S.basicOpen s, ?_, (X.S.basicOpen_le s).trans inf_le_right, ?_⟩
  · apply (X.S.mem_basicOpen s _ hu').mpr
    apply (isUnit_map_iff (a.f.stalkMap E.val).hom _).mp
    let b := a.f.stalkMap E.val (X.S.presheaf.germ _ _ hu' s)
    have hb : algebraMap (W.S.presheaf.stalk E.val) W.S.functionField b = a.pull t := by
      unfold b; rw [a.pull_stalk, X.S.algebraMap_germ_eq_germToFunctionField hu', hs]
    have hb0 : b ≠ 0 := fun h => (map_ne_zero_iff _ a.pull.injective).mpr ht0
      (hb.symm.trans (by rw [h, map_zero]))
    have := primeStalkDVR hw E
    by_contra h
    have h' := (Scheme.mem_maximalIdeal_iff_one_le_ord hb0).mp h
    rw [hb] at h'
    exact (not_le_of_gt (show ord E (a.pull t) < 1 by rw [hz]; decide)) h'
  · intro P hP
    have hy := X.S.basicOpen_le s hP
    by_contra h
    have h' := hp P hy.2 h
    rw [hD P hy.1, mappedOrder c φ n hn f hf P] at h'
    have ht : ord P t = 0 := by
      rw [ord, ← hs, ← X.S.algebraMap_germ_eq_germToFunctionField hy]
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen s P.val hy).mp hP)
    exact h'.ne (by exact_mod_cast ht.symm)


theorem coeff_local_zero {a : Modification W X} (hx : IsNormal X.S)
    (V : X.S.Opens) {D : Divisor X} {E : Prime W} (hv : a.f E.val ∈ V)
    {d : ℝ} (hd : PullbackCoeff a D E d)
    (he : ∀ P : Prime X, P.val ∈ V → D P = 0) : d = 0 := by
  apply hd.unique _ hx
  exact ⟨V,0,Fin.elim0,Fin.elim0,hv,fun i => Fin.elim0 i,by simpa using he,by simp⟩

theorem principal_pull (a : Modification W X) {u : X.F} {D : Divisor X} {T : Divisor W}
    (hd : Principal D u) (ht : Principal T (a.pull u)) : PullsTo a D T := by
  intro E
  exact ⟨⊤,1,fun _ => 1,fun _ => u,trivial,fun _ => hd.1,
    fun P _ => by simpa using hd.2 P, by simpa using ht.2 E⟩

private theorem positive_section (a : Modification W X) (f : Modification X Z)
    (c : Modification W Z) (hc : a.f ≫ f.f = c.f)
    (hx : IsNormal X.S) (hf : Contraction f.f) (V : Z.S.affineOpens)
    (E : Prime W) (hv : c.f E.val ∈ V.1) {A : Divisor X} (ha : AmpleCartier f.f A)
    {L : Divisor W} (hl : PullsTo a A L) :
    ∃ R T, PullsTo c R T ∧
      (∀ F : Prime W, c.f F.val ∈ V.1 → 0 ≤ T F + L F) ∧ T E + L E = 0 ∧
      ∀ O : Z.S.Opens, c.f E.val ∈ O → O ≤ V.1 →
        (∀ F : Prime W, c.f F.val ∈ O → T F + L F = 0) → IsoAt f.f (c.f E.val) := by
  have he (x : W.S) : f.f (a.f x) = c.f x := by rw [← Scheme.Hom.comp_apply,hc]
  obtain ⟨m,u,U,hm,hs,hu,hU,hg⟩ := ha.2 V (a.f E.val) ((he E.val).symm ▸ hv)
  obtain ⟨hu',O,ho,h₀⟩ := ((hg _).mp hu).2
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨J,hj,_⟩ := principalExists u hu'
  obtain ⟨R,hr,_⟩ := principalExists (f.pull.symm u) ((map_ne_zero _).mpr hu')
  obtain ⟨T,ht,_⟩ := principalExists (a.pull u) ((map_ne_zero _).mpr hu')
  have hct : PullsTo c R T := by
    apply principal_pull c hr
    rw [← Resolution.pull_comp f a c hc, RingEquiv.apply_symm_apply]
    exact ht
  let d := (m : ℝ)⁻¹
  have hat : PullsTo a (A + d • J) (L + d • T) :=
    pullbackLinear _ _ _ _ _ hl (principal_pull a hj ht) d
  have hcoeff (P : Prime X) :
      (A + d • J) P = d * ((ord P u : ℝ) + m * A P) := by
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hj.2,mul_add,← mul_assoc,
      show d * (m : ℝ) = 1 from inv_mul_cancel₀ hm'.ne',one_mul,add_comm]
  refine ⟨d • R,d • T, ?_, ?_, ?_, ?_⟩
  · simpa only [zero_add] using pullbackLinear c 0 R 0 T (NV.pullsZero c) hct d
  · intro F hF
    rw [add_comm, ← Finsupp.add_apply]
    apply coeff_local_nonneg hx (f.f ⁻¹ᵁ V.1) (show f.f (a.f F.val) ∈ V.1 by rw [he]; exact hF)
      (hat F)
    intro P hp
    rw [hcoeff]
    exact mul_nonneg (inv_nonneg.mpr hm'.le) ((unroundedSectionTest _ _ _ _ hu').mp hs P hp)
  · rw [add_comm, ← Finsupp.add_apply]
    apply coeff_local_zero hx O ho (hat E)
    intro P hp
    rw [hcoeff,h₀ _ hp,mul_zero]
  · intro B hb hle h
    apply isomorphism_near hf V B _ hv hb U hU _ (fun x hx => ((hg x).mp hx).1)
    intro y hy
    refine (hg y).mpr ⟨hle hy,hu', f.f ⁻¹ᵁ B,hy,?_⟩
    intro P hp
    obtain ⟨F,hh⟩ := NV.liftPrime a hx P
    have hF := h F (by rw [← he,hh]; exact hp)
    rw [add_comm, ← Finsupp.add_apply, NV.pullPush a hx hat P F hh, hcoeff] at hF
    exact (mul_eq_zero.mp hF).resolve_left (inv_ne_zero hm'.ne')


theorem positive_sum (a : Modification W X) (f : Modification X Z)
    (c : Modification W Z) (hc : a.f ≫ f.f = c.f)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hf : Contraction f.f) (V : Z.S.affineOpens)
    (E : Prime W) (hv : c.f E.val ∈ V.1) {A : Divisor X} (ha : Ample f.f A)
    {L : Divisor W} (hl : PullsTo a A L) :
    ∃ R T, PullsTo c R T ∧
      (∀ F : Prime W, c.f F.val ∈ V.1 → 0 ≤ T F + L F) ∧ T E + L E = 0 ∧
      ∀ O : Z.S.Opens, c.f E.val ∈ O → O ≤ V.1 →
        (∀ F : Prime W, c.f F.val ∈ O → T F + L F = 0) → IsoAt f.f (c.f E.val) := by
  obtain ⟨n,u,B,h,rfl⟩ := ha
  choose M hm _ using fun i => pullbackExists hx hw a _ (NV.realOfCartier (h i).2.1)
  choose R T ht hp he hi using fun i =>
    positive_section a f c hc hx hf V E hv (h i).2 (hm i)
  have hL := NV.equalPulls hx hw (Session1.ampleReal ⟨n,u,B,h,rfl⟩) hl
    (NV.pullsSum a hm u Finset.univ)
  subst L
  refine ⟨_,_,NV.pullsSum c ht u Finset.univ,?_,?_,?_⟩
  · intro F hF
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      ← Finset.sum_add_distrib,← mul_add]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h i).1.le (hp i F hF)
  · simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      ← Finset.sum_add_distrib,← mul_add,he,mul_zero,Finset.sum_const_zero]
  · intro O ho hle hz
    apply hi 0 O ho hle
    intro F hF
    have e := hz F hF
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      ← Finset.sum_add_distrib,← mul_add] at e
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (h i).1.le (hp i F (hle hF)))).mp e 0 (Finset.mem_univ _)
    exact (mul_eq_zero.mp h0).resolve_left (h 0).1.ne'

/-- If a coefficient of the effective graph difference vanishes, both
contractions are isomorphisms near the corresponding point of the base. -/
theorem isoOfZeroOnGraph {Y : Variety k} (a : Modification W X) (b : Modification W Y)
    (f : Modification X Z) (g : Modification Y Z) (hcomm : a.f ≫ f.f = b.f ≫ g.f)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hf : Contraction f.f) (hg : Contraction g.f) {D : Divisor X} {G : Divisor Y}
    (hn : Ample f.f (-D)) (hp : Ample g.f G) {L M : Divisor W}
    (hl : PullsTo a D L) (hm : PullsTo b G M) (hle : M ≤ L)
    (E : Prime W) (he : M E = L E) : IsoAt f.f (f.f (a.f E.val)) ∧ IsoAt g.f (g.f (b.f E.val)) := by
  let c := NV.chainMod a f
  have hg' : b.f ≫ g.f = c.f := hcomm.symm
  obtain ⟨I,hI,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show c.f E.val ∈ (⊤ : Z.S.Opens) from trivial)
  let V : Z.S.affineOpens := ⟨I,hI⟩
  have hl' : PullsTo a (-D) (-L) := by
    simpa only [neg_one_smul,zero_add] using pullbackLinear a 0 _ 0 _ (NV.pullsZero a) hl (-1)
  obtain ⟨R,T,ht,hp',hE,hi⟩ := positive_sum a f c rfl hx hw hf V E hv hn hl'
  obtain ⟨S,J,hj,hq,hF,hk⟩ := positive_sum b g c hg' hy hw hg V E hv hp hm
  have hh : PullsTo c (R+S) (T+J) := by simpa using pullbackLinear c _ _ _ _ ht hj 1
  have hsup (P : Prime Z) (hP : P.val ∈ V.1) : 0 ≤ (R+S) P := by
    obtain ⟨F, hF'⟩ := NV.liftPrime c hf.2.1 P
    have hv' : c.f F.val ∈ V.1 := hF' ▸ hP
    rw [← NV.pullPush c hf.2.1 hh P F hF',Finsupp.add_apply]
    have hpF := hp' F hv'
    rw [Finsupp.neg_apply] at hpF
    linarith only [hpF, hq F hv', hle F]
  have hz : (T+J) E = 0 := by
    rw [Finsupp.neg_apply] at hE
    rw [Finsupp.add_apply]
    linarith only [hE,hF,he]
  obtain ⟨O,ho,hov,hd⟩ := zero_near hf.2.1 hw V.1 hv (hz ▸ hh E) hsup
  have hu (F : Prime W) (hF : c.f F.val ∈ O) :
      T F + (-L) F = 0 ∧ J F + M F = 0 := by
    have hz' := coeff_local_zero hf.2.1 O hF (hh F) hd
    rw [Finsupp.add_apply] at hz'
    have hpF := hp' F (hov hF)
    rw [Finsupp.neg_apply] at hpF ⊢
    constructor <;> linarith only [hpF,hq F (hov hF),hz',hle F]
  refine ⟨hi O ho hov (fun F h => (hu F h).1), ?_⟩
  rw [← Scheme.Hom.comp_apply,hg']
  exact hk O ho hov (fun F h => (hu F h).2)

variable {U : Variety k} {s t : Stage U} {v : ℝ}

/-- A vanishing coefficient at a scaling wall gives the two local isomorphisms. -/
theorem iso_of_zero (w : Wall s t v) {L M : Divisor w.W}
    (hl : PullsTo w.a s.D L) (hm : PullsTo w.b t.D M) (hle : M ≤ L)
    (E : Prime w.W) (he : M E = L E) :
    IsoAt w.f.f (w.f.f (w.a.f E.val)) ∧ IsoAt w.g.f (w.g.f (w.b.f E.val)) :=
  isoOfZeroOnGraph w.a w.b w.f w.g w.comm s.pair.1.2.1.1 t.pair.1.2.1.1 w.normal
    w.cf w.cg w.neg w.pos hl hm hle E he
end BCHM.Directed
end
