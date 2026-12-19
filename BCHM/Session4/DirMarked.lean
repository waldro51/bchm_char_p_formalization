module

public import BCHM.Types.Directed
import BCHM.Session4.DirMovable
import BCHM.Session4.DirSupport
import BCHM.Session5.MovContractions
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session5.DesNef
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import BCHM.Session1.Restriction

/-!
# Uniqueness of a marked small model

Negativity in both directions gives equality of graph pullbacks for
the common nef and ample class. Perturbing in both signs on the ample
side then gives equality for every corresponding pair of divisors.
Consequently the nonvanishing charts of ample sections on either model
contain the inverse images of open sets covering the other. Descend the
maps into those affine charts using the isomorphism on functions for a
projective birational map to a normal variety and glue.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1

section
open Limits
private theorem epi_surjective {S T : Scheme.{u}} (a : S ⟶ T) [Surjective a]
    [QuasiCompact a] [IsReduced T] : Epi a := by
  have := IsSchemeTheoreticallyDominant.of_isDominant a
  constructor
  intro Z f g he
  have hbase : f.base = g.base := by
    ext y
    obtain ⟨x,rfl⟩ := a.surjective y
    exact congrArg (fun v : S ⟶ Z => v x) he
  apply Scheme.Hom.ext hbase
  intro V
  have : Mono (a.app (g ⁻¹ᵁ V)) :=
    ConcreteCategory.mono_of_injective _ (a.app_injective _)
  rw [← cancel_mono (a.app (g ⁻¹ᵁ V)),Category.assoc,a.naturality,← Category.assoc]
  exact (Scheme.Hom.congr_app he.symm V).symm

private theorem descend_affine {S T Y : Scheme.{u}} (a : S ⟶ T) (b : S ⟶ Y)
    [IsIso a.appTop] [IsAffine Y] : ∃ f : T ⟶ Y, a ≫ f = b := by
  refine ⟨T.toSpecΓ ≫ Spec.map (b.appTop ≫ inv a.appTop) ≫ inv Y.toSpecΓ, ?_⟩
  rw [← cancel_mono Y.toSpecΓ]
  simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc,Scheme.toSpecΓ_naturality,Category.assoc,← Spec.map_comp,
    Category.assoc,IsIso.inv_hom_id,Category.comp_id,Scheme.toSpecΓ_naturality]

variable {k : Type u} [Field k] {W X Y : Variety k}

private theorem descend_open (a : W.S ⟶ X.S) (b : W.S ⟶ Y.S) (ha : Contraction a)
    (U : X.S.Opens) (V : Y.S.Opens) (hv : IsAffineOpen V) (hle : a ⁻¹ᵁ U ≤ b ⁻¹ᵁ V) :
    ∃ f : U.toScheme ⟶ Y.S,
      pullback.fst a U.ι ≫ b = pullback.snd a U.ι ≫ f := by
  have htop : IsIso (a ∣_ U).appTop := by
    rw [morphismRestrict_appTop]
    exact IsIso.comp_isIso' (ha.2.2.2 _) (W.S.presheaf.map_isIso _)
  have : IsAffine V.toScheme := hv
  obtain ⟨f,hf⟩ := descend_affine (a ∣_ U) (b.resLE V _ hle)
  refine ⟨f ≫ V.ι,?_⟩
  rw [← cancel_epi (pullbackRestrictIsoRestrict a U).inv,
    pullbackRestrictIsoRestrict_inv_fst_assoc,← Category.assoc,← morphismRestrict,
    ← Category.assoc,hf,Scheme.Hom.resLE_comp_ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Descend through a modification when there are compatible affine
target charts near each fibre. -/
theorem descend_graph (a : Modification W X) (b : W.S ⟶ Y.S) (hx : IsNormal X.S)
    (h : ∀ x : X.S, ∃ (U : X.S.Opens) (V : Y.S.Opens), x ∈ U ∧
      IsAffineOpen V ∧ a.f ⁻¹ᵁ U ≤ b ⁻¹ᵁ V) : ∃ f : X.S ⟶ Y.S, a.f ≫ f = b := by
  have ha := NV.contractionOfModification a hx
  have : Surjective a.f := ⟨ha.2.2.1⟩
  have := isProper_of_isProjectiveMorphism _ ha.1.1
  choose U V hu hv hle using h
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hu x⟩
  let 𝒰 := X.S.openCoverOfIsOpenCover U hU
  have hlocal : ∀ i : 𝒰.I₀, ∃ f : 𝒰.X i ⟶ Y.S,
      pullback.fst a.f (𝒰.f i) ≫ b = pullback.snd a.f (𝒰.f i) ≫ f :=
    fun i => descend_open a.f b ha (U i) (V i) (hv i) (hle i)
  choose u hfac using hlocal
  refine ⟨𝒰.glueMorphisms u ?_, ?_⟩
  · intro i j
    have := isReduced_of_isOpenImmersion (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)
    have := epi_surjective (pullback.snd a.f (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i))
    rw [← cancel_epi (pullback.snd a.f (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)),
      ← cancel_epi (pullback.congrHom rfl pullback.condition.symm).hom]
    conv_rhs =>
      simp only [pullback.congrHom_hom, limit.lift_π_assoc, PullbackCone.mk_pt, cospan_right,
        PullbackCone.mk_π_app, Category.comp_id]
    rw [← pullbackLeftPullbackSndIso_inv_snd_snd, Category.assoc,
      ← pullbackLeftPullbackSndIso_inv_snd_snd, Category.assoc, ← pullback.condition_assoc,
      ← hfac i, ← pullback.condition_assoc, ← hfac j]
    simp
  · apply Scheme.Cover.hom_ext (𝒰.pullback₁ a.f)
    intro i
    simp [pullback.condition_assoc, hfac]

theorem epi_modification (a : Modification W X) : Epi a.f := by
  have : Surjective a.f := ⟨Resolution.surjective a⟩
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  exact epi_surjective _
end

section

variable {k : Type u} [Field k] {W X Y U : Variety k}
    {π : X.S ⟶ U.S} {ρ : Y.S ⟶ U.S}
    {a : Modification W X} {b : Modification W Y}

structure SmallGraph (π : X.S ⟶ U.S) (ρ : Y.S ⟶ U.S)
    (a : Modification W X) (b : Modification W Y) : Prop where
  projective : ProjectiveOver π
  target : ProjectiveOver ρ
  «over» : a.f ≫ π = b.f ≫ ρ
  normal : IsNormal W.S
  source : IsNormal X.S
  image : IsNormal Y.S
  fac : QFactorial X
  fac' : QFactorial Y
  small : ∀ E : Prime W, Order.coheight (a.f E.val) = 1 ↔ Order.coheight (b.f E.val) = 1

theorem SmallGraph.symm (h : SmallGraph π ρ a b) : SmallGraph ρ π b a :=
  ⟨h.target,h.projective,h.over.symm,h.normal,h.image,h.source,h.fac',h.fac,fun E => (h.small E).symm⟩

def SmallGraph.contraction (h : SmallGraph π ρ a b) : BirationalContraction π :=
  ⟨Y,h.image,ρ,h.target,W,h.normal,a,b,h.over,fun E => (h.small E).mpr⟩

theorem SmallGraph.transform (h : SmallGraph π ρ a b) (D : Divisor X) :
    ∃ A, SameTransform a b D A := (transformUnique h.source h.contraction D).exists

variable [IsAlgClosed k]

theorem compare_nef (h : SmallGraph π ρ a b)
    {D : Divisor X} {G : Divisor Y} {L M : Divisor W}
    (he : SameTransform a b D G) (hl : PullsTo a D L) (hm : PullsTo b G M)
    (hg : Nef ρ G) : M ≤ L := by
  have hd := realCartierOfFactorial h.fac D
  obtain ⟨P,hp,hP,_⟩ := pullbackExists h.source h.normal a D hd
  obtain ⟨Q,hq,hQ,_⟩ := pullbackExists h.image h.normal b G hg.1
  obtain rfl := NV.equalPulls h.source h.normal hd hl hp
  obtain rfl := NV.equalPulls h.image h.normal hg.1 hm hq
  apply sub_nonneg.mp
  refine negativity a h.source h.normal (L-M) 0 ?_ ?_ le_rfl
  · rw [neg_sub]
    apply (nefCurveCriterion _ a.projective h.normal _ (realSub hQ hP)).mpr
    intro C hv
    have h₁ : degree C L = 0 := by
      simpa using (degreeRestriction C L hP h.normal).2 0
        (NV.pullRestricts h.source h.normal hl C.f (NV.restrictsConstant (g := C.f ≫ a.f) hv hd))
    have h₂ := (nefCurveCriterion _ a.projective h.normal _ hQ).mp
      (NV.nefAlong b h.image h.normal a.f a.projective ρ h.target π h.over hg hm) C hv
    simpa only [sub_eq_add_neg, neg_one_smul, h₁, mul_zero, add_zero] using
      h₂.trans_eq (show degree C M = degree C (M + (-1 : ℝ) • L) by
        rw [linearDegree h.normal _ _ _ _ hQ hP,h₁,mul_zero,add_zero])
  · intro P F hP
    let Q : Prime Y := ⟨_,(h.small F).mp (by rw [hP,P.property])⟩
    rw [Finsupp.sub_apply,NV.pullPush _ h.source hl P F hP,NV.pullPush _ h.image hm Q F rfl,
      he F P Q hP rfl,sub_self,Finsupp.zero_apply]

private theorem nef_ample {D : Divisor X} (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hd : Ample π D) : Nef π D := by
  apply (nefCurveCriterion _ hp hx _ (ampleReal hd)).mpr
  intro C hv
  have hn : 0 ≤ C.cls D := by
    by_cases h0 : C.cls = 0
    · simp [h0]
    · exact ((ampleConeCriterion _ hp hx _ (ampleReal hd)).mp hd C.cls (curve_mem hv) h0).le
  simpa only [Curve.cls,ite_eq_left (ampleReal hd)] using hn

/-- Perturbations on the ample side control the pullback difference
in every direction. -/
theorem graph_crepant (h : SmallGraph π ρ a b)
    {D : Divisor X} {G : Divisor Y} (he : SameTransform a b D G)
    (hd : Nef π D) (hg : Ample ρ G)
    {A : Divisor X} {B : Divisor Y} (ht : SameTransform a b A B)
    {L M : Divisor W} (hl : PullsTo a A L) (hm : PullsTo b B M) : L = M := by
  obtain ⟨P,hp,_⟩ := pullbackExists h.source h.normal a D hd.1
  obtain ⟨Q,hq,_⟩ := pullbackExists h.image h.normal b G (ampleReal hg)
  have heq : P = Q := le_antisymm
    (compare_nef h.symm (fun F R S hr hs => (he F S R hs hr).symm) hq hp hd)
    (compare_nef h he hp hq (nef_ample h.image h.target hg))
  subst Q
  obtain ⟨ε,hε,ho⟩ := ampleOpen ρ h.target h.image G B hg (realCartierOfFactorial h.fac' B)
  have hcmp (x : ℝ) (hx : |x| < ε) : P + x • M ≤ P + x • L := by
    refine compare_nef h ?_ (pullbackLinear _ _ _ _ _ hp hl x)
      (pullbackLinear _ _ _ _ _ hq hm x) (nef_ample h.image h.target (ho x hx))
    intro F R S hr hs
    simp only [Finsupp.add_apply,Finsupp.smul_apply,he F R S hr hs,ht F R S hr hs]
  ext E
  have h₁ := hcmp (ε/2) (by rw [abs_of_pos (half_pos hε)]; linarith) E
  have h₂ := hcmp (-(ε/2)) (by rw [abs_neg,abs_of_pos (half_pos hε)]; linarith) E
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h₁ h₂
  apply mul_left_cancel₀ hε.ne'
  linarith only [h₁,h₂]

end

section

variable {k : Type u} [Field k] {W X Y U : Variety k}
    {π : X.S ⟶ U.S} {ρ : Y.S ⟶ U.S}
    {a : Modification W X} {b : Modification W Y}

/-- A pullback which vanishes near a point has effective source divisor
vanishing near the image, as local ring maps reflect units. -/
private theorem avoid_support (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} {G : Divisor W} (hd : QCartier D) (hg : PullsTo a D G)
    {V : X.S.Opens} {O : W.S.Opens} (z : W.S) (hz : a.f z ∈ V) (ho : z ∈ O)
    (he : ∀ P : Prime X, P.val ∈ V → 0 ≤ D P) (hn : ∀ F : Prime W, F.val ∈ O → G F = 0) :
    ∃ B : X.S.Opens, a.f z ∈ B ∧ B ≤ V ∧ ∀ P : Prime X, P.val ∈ B → D P = 0 := by
  obtain ⟨m,hm,hc⟩ := hd
  obtain ⟨A,f,ha,hf,hu⟩ := hc (a.f z)
  obtain ⟨R,hr,hrf,hr'⟩ := NV.pullEquation (y := z) (f := f) hx hw hc (NV.pullsMultiple a hg m)
    ⟨A,ha,hf,hu⟩
  have h (F : Prime W) (hF : F.val ∈ R ⊓ O) : ord F (a.pull f) = 0 := by
    have h := hr' F hF.1
    simpa [hn F hF.2] using h.symm
  obtain ⟨u,hu',e⟩ := germ_unit_of_order_zero hw (show z ∈ R ⊓ O from ⟨hr,ho⟩) _ hrf h
  have hv : a.f z ∈ V ⊓ A := ⟨hz,ha⟩
  have : Nonempty (V ⊓ A : X.S.Opens) := ⟨⟨_,hv⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx (V ⊓ A) f (fun P hp => by
    have h₀ : 0 ≤ (ord P f : ℝ) := by
      rw [← hu P hp.2,Finsupp.smul_apply]
      exact nsmul_nonneg (he P hp.1) m
    exact_mod_cast h₀)
  refine ⟨X.S.basicOpen s, ?_, (X.S.basicOpen_le s).trans inf_le_left, ?_⟩
  · apply (X.S.mem_basicOpen s _ hv).mpr
    apply (isUnit_map_iff (a.f.stalkMap z).hom _).mp
    have e' : a.f.stalkMap z (X.S.presheaf.germ _ _ hv s) = u := by
      apply FaithfulSMul.algebraMap_injective _ W.S.functionField
      rw [a.pull_stalk,X.S.algebraMap_germ_eq_germToFunctionField hv,hs,e]
    exact e'.symm ▸ hu'
  · intro P hP
    have hy := X.S.basicOpen_le s hP
    have ht : ord P f = 0 := by
      rw [ord, ← hs, ← X.S.algebraMap_germ_eq_germToFunctionField hy]
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen s P.val hy).mp hP)
    have h' := hu P hy.2
    rw [Finsupp.smul_apply,ht,Int.cast_zero,nsmul_eq_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast hm.ne')

/-- A common pullback of a divisor which is ample on the second model
makes the rational comparison map regular. -/
private theorem factor_graph (h : SmallGraph π ρ a b) {A : Divisor X} {B : Divisor Y}
    (ht : SameTransform a b A B) (hb : AmpleCartier ρ B)
    {L : Divisor W} (hl : PullsTo a A L) (hm : PullsTo b B L) :
    ∃ f : X.S ⟶ Y.S, a.f ≫ f = b.f := by
  have he (z : W.S) : π (a.f z) = ρ (b.f z) := by
    rw [← Scheme.Hom.comp_apply,h.over,Scheme.Hom.comp_apply]
  apply descend_graph a b.f h.source
  intro x
  obtain ⟨z,rfl⟩ := Resolution.surjective a x
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show ρ (b.f z) ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m,u,O,hm',hs,ho,ho',hh⟩ := hb.2 ⟨V,hV⟩ (b.f z) hv
  obtain ⟨hu,C,hc,h₀⟩ := ((hh _).mp ho).2
  let v := a.pull.symm (b.pull u)
  obtain ⟨J,hj,_⟩ := principalExists v ((map_ne_zero _).mpr ((map_ne_zero _).mpr hu))
  obtain ⟨K,hk,_⟩ := principalExists u hu
  obtain ⟨T,ht',_⟩ := principalExists (b.pull u) ((map_ne_zero _).mpr hu)
  have haT : PullsTo a J T := principal_pull a hj (by simpa [v] using ht')
  have hbT := principal_pull b hk ht'
  have ha' : PullsTo a (J+m • A) (T+m • L) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullbackLinear a _ _ _ _ haT hl (m : ℝ)
  have hb' : PullsTo b (K+m • B) (T+m • L) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullbackLinear b _ _ _ _ hbT hm (m : ℝ)
  have hp (Q : Prime Y) : (K+m • B) Q = (ord Q u : ℝ) + m * B Q := by
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hk.2]
  have hq : QCartier (J+m • A) := by
    apply h.fac
    intro P
    obtain ⟨F,hF⟩ := NV.liftPrime a h.source P
    let Q : Prime Y := ⟨_,(h.small F).mp (by rw [hF,P.property])⟩
    obtain ⟨_,r,hr,_,hR⟩ := hb.1 Q.val
    refine ⟨ord P v + m * ord Q r, ?_⟩
    rw [Finsupp.add_apply,hj.2,Finsupp.smul_apply,nsmul_eq_mul,← ht F P Q hF rfl,hR Q hr,
      Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have heff (P : Prime X) (hP : P.val ∈ π ⁻¹ᵁ V) : 0 ≤ (J+m • A) P := by
    obtain ⟨F,hF⟩ := NV.liftPrime a h.source P
    let Q : Prime Y := ⟨_,(h.small F).mp (by rw [hF,P.property])⟩
    rw [← NV.pullPush _ h.source ha' P F hF, NV.pullPush _ h.image hb' Q F rfl,hp]
    apply (unroundedSectionTest _ _ _ _ hu).mp hs
    change ρ (b.f F.val) ∈ V
    rw [← he,hF]; exact hP
  have hz (F : Prime W) (hF : F.val ∈ b.f ⁻¹ᵁ C) : (T+m • L) F = 0 := by
    apply coeff_local_zero h.image C hF (hb' F)
    intro Q hQ
    rw [hp,h₀ Q hQ]
  obtain ⟨D,hd,hle,hD⟩ := avoid_support (V := π ⁻¹ᵁ V) h.source h.normal hq ha' z
    (show π (a.f z) ∈ V from (he z).symm ▸ hv)
    (show z ∈ b.f ⁻¹ᵁ C from hc) heff hz
  refine ⟨D,O,hd,ho',?_⟩
  intro w hw
  apply (hh _).mpr
  refine ⟨(he w) ▸ (show π (a.f w) ∈ V from hle hw),hu,?_⟩
  have hz' (F : Prime W) (hF : F.val ∈ a.f ⁻¹ᵁ D) : (T+m • L) F = 0 :=
    coeff_local_zero h.source D hF (ha' F) hD
  have heff' (Q : Prime Y) (hQ : Q.val ∈ ρ ⁻¹ᵁ V) : 0 ≤ (K+m • B) Q := by
    rw [hp]; exact (unroundedSectionTest _ _ _ _ hu).mp hs _ hQ
  have hq' : QCartier (K+m • B) := by
    apply h.fac'
    intro Q
    obtain ⟨_,r,hr,_,hR⟩ := hb.1 Q.val
    refine ⟨ord Q u + m * ord Q r, ?_⟩
    rw [hp,hR Q hr,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  obtain ⟨I,hi,_,hI⟩ := avoid_support (V := ρ ⁻¹ᵁ V) (O := a.f ⁻¹ᵁ D) h.image h.normal hq' hb' w
    (show ρ (b.f w) ∈ V from (he w) ▸ (show π (a.f w) ∈ V from hle hw)) hw heff' hz'
  exact ⟨I,hi,fun Q hQ => (hp Q).symm.trans (hI Q hQ)⟩


theorem iso_graph [IsAlgClosed k] (h : SmallGraph π ρ a b)
    {D : Divisor X} {G : Divisor Y} (he : SameTransform a b D G)
    (hd : Nef π D) (hg : Ample ρ G) :
    ∃ i : X.S ≅ Y.S, i.hom ≫ ρ = π ∧ a.f ≫ i.hom = b.f := by
  have h₁ : ∃ f : X.S ⟶ Y.S, a.f ≫ f = b.f := by
    obtain ⟨n,c,I,hi,_⟩ := id hg
    let B := I 0
    have hb : AmpleCartier ρ B := (hi 0).2
    obtain ⟨A,ht⟩ := h.symm.transform B
    obtain ⟨L,hl,_⟩ := pullbackExists h.source h.normal a A (realCartierOfFactorial h.fac A)
    obtain ⟨M,hm,_⟩ := pullbackExists h.image h.normal b B (NV.realOfCartier hb.1)
    have ht' : SameTransform a b A B := fun E P Q hp hq => (ht E Q P hq hp).symm
    obtain rfl := graph_crepant h he hd hg ht' hl hm
    exact factor_graph h ht' hb hl hm
  have h₂ : ∃ f : Y.S ⟶ X.S, b.f ≫ f = a.f := by
    obtain ⟨_,n,c,I,hi,_⟩ := ample_exists h.projective h.source
    let A := I 0
    have ha : AmpleCartier π A := (hi 0).2
    obtain ⟨B,ht⟩ := h.transform A
    obtain ⟨L,hl,_⟩ := pullbackExists h.source h.normal a A (NV.realOfCartier ha.1)
    obtain ⟨M,hm,_⟩ := pullbackExists h.image h.normal b B (realCartierOfFactorial h.fac' B)
    obtain rfl := graph_crepant h he hd hg ht hl hm
    exact factor_graph h.symm (fun E Q P hq hp => (ht E P Q hp hq).symm) ha hm hl
  obtain ⟨f,hf⟩ := h₁
  obtain ⟨g,hg⟩ := h₂
  have := epi_modification a
  have := epi_modification b
  have hfg : f ≫ g = 𝟙 _ := by rw [← cancel_epi a.f,← Category.assoc,hf,hg,Category.comp_id]
  have hgf : g ≫ f = 𝟙 _ := by rw [← cancel_epi b.f,← Category.assoc,hg,hf,Category.comp_id]
  exact ⟨⟨f,g,hfg,hgf⟩,show f ≫ ρ = π by rw [← cancel_epi a.f,← Category.assoc,hf,h.over],hf⟩

variable {T : Variety k} {q : T.S ⟶ U.S}

private theorem refined_small (φ : BirationalContraction q) (h : SmallFactorial φ)
    (u : Modification W φ.W) (F : Prime W) (ht : IsNormal T.S) :
    Order.coheight (φ.a.f (u.f F.val)) = 1 ↔ Order.coheight (φ.b.f (u.f F.val)) = 1 := by
  constructor
  · intro e
    exact h.1 ⟨_,Resolution.coheight_one φ.a ht _ e⟩ e
  · intro e
    exact φ.noExtraction ⟨_,Resolution.coheight_one φ.b φ.normal _ e⟩ e

/-- Apply the graph comparison on a common normal refinement. -/
theorem marked_iso [IsAlgClosed k] (ht : IsNormal T.S) (φ ψ : BirationalContraction q)
    (ha : SmallFactorial φ) (hb : SmallFactorial ψ)
    (D : Divisor T) (hn : NefOn φ D) (G : Divisor ψ.Y) (hG : TransformsTo ψ D G)
    (ham : Ample ψ.ρ G) : SameMarking φ ψ := by
  obtain ⟨W,u,v,hw,hu⟩ := commonModel ht φ.a ψ.a
  obtain ⟨H,hh,hH⟩ := hn
  let a := NV.chainMod u φ.b
  let b := NV.chainMod v ψ.b
  have hc (F : Prime W) : φ.a.f (u.f F.val) = ψ.a.f (v.f F.val) :=
    congrArg (fun m : W.S ⟶ T.S => m F.val) hu
  have h : SmallGraph φ.ρ ψ.ρ a b := by
    refine ⟨φ.projective,ψ.projective,?_,hw,φ.normal,ψ.normal,ha.2,hb.2,?_⟩
    · change (u.f ≫ φ.b.f) ≫ φ.ρ = (v.f ≫ ψ.b.f) ≫ ψ.ρ
      rw [Category.assoc,Category.assoc,← φ.overBase,← ψ.overBase,← Category.assoc,
        ← Category.assoc,hu]
    · intro F
      exact (refined_small φ ha u F ht).symm.trans
        (by rw [hc F]; exact refined_small ψ hb v F ht)
  have he : SameTransform a b H G := by
    intro F P Q hp hq
    have e : Order.coheight (φ.b.f (u.f F.val)) = 1 :=
      show Order.coheight (a.f F.val) = 1 by rw [hp,P.property]
    have e' : Order.coheight (ψ.b.f (v.f F.val)) = 1 :=
      show Order.coheight (b.f F.val) = 1 by rw [hq,Q.property]
    let R : Prime T := ⟨_,(refined_small φ ha u F ht).mpr e⟩
    exact (hG ⟨_, Resolution.coheight_one ψ.b ψ.normal _ e'⟩ R Q (hc F).symm hq).trans
      (hh ⟨_, Resolution.coheight_one φ.b φ.normal _ e⟩ R P rfl hp).symm
  obtain ⟨i,hi,hii⟩ := iso_graph h he hH ham
  refine ⟨i,hi,W,u,v,hu,?_⟩
  rw [← Category.assoc]
  exact hii

end
end BCHM.Directed
end
