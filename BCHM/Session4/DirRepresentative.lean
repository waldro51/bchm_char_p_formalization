module

public import BCHM.Types.Strata
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.FieldSimp
public import BCHM.Session4.DirLow
import BCHM.Session4.DirAmple
import BCHM.Session4.NonLocus
import BCHM.Dilution
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! Restriction of relatively ample divisors along finite morphisms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1

variable {k : Type u} [Field k] {X Y U : Variety k} {D : Divisor X} {G : Divisor Y}
    {f : Y.S ⟶ X.S} {π : X.S ⟶ U.S} {m : ℕ} {a u : X.F} {x : X.S}

private theorem generator_order (ha : LocalEquation (m • D) x a)
    (hu : u ≠ 0) (P : Prime X) (hp : P.val = x) :
    (ord P (a*u) : ℝ) = (ord P u : ℝ) + (m : ℝ) * D P := by
  obtain ⟨A,hA,ha,he⟩ := ha
  have h := he P (hp.symm ▸ hA)
  rw [Finsupp.smul_apply,nsmul_eq_mul] at h
  rw [ord,Scheme.ord_mul ha hu,Int.cast_add,h,add_comm]
  rfl

private theorem generator_unit (hx : IsNormal X.S) (ha : LocalEquation (m • D) x a)
    (hu : u ≠ 0) (z : X.S.presheaf.stalk x)
    (hz : algebraMap (X.S.presheaf.stalk x) X.S.functionField z = a*u) :
    GeneratesAt D m u x ↔ IsUnit z := by
  obtain ⟨V,hV,h⟩ := ha
  constructor
  · rintro ⟨_,W,hW,he⟩
    obtain ⟨w,hw,hw'⟩ := germ_unit_of_order_zero hx (V := V ⊓ W) ⟨hV,hW⟩
      (a*u) (mul_ne_zero h.1 hu) (fun P hp => by
        exact Int.cast_injective (α := ℝ) (by
          rw [generator_order ⟨V,hp.1,h⟩ hu P rfl,he P hp.2,Int.cast_zero]))
    exact (FaithfulSMul.algebraMap_injective _ _ (hw'.trans hz.symm)) ▸ hw
  · intro hunit
    obtain ⟨W,hW,t,ht⟩ := X.S.presheaf.exists_germ_eq z
    have hxW := (X.S.mem_basicOpen t x hW).mpr (ht.symm ▸ hunit)
    refine ⟨hu,V ⊓ X.S.basicOpen t,⟨hV,hxW⟩,fun P hp => ?_⟩
    have hpW := X.S.basicOpen_le t hp.2
    have : Nonempty W := ⟨⟨x,hW⟩⟩
    rw [← generator_order ⟨V,hp.1,h⟩ hu P rfl,ord,← hz,← ht,
      X.S.algebraMap_germ_eq_germToFunctionField hW,← X.S.algebraMap_germ_eq_germToFunctionField hpW,
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen t _ hpW).mp hp.2),Int.cast_zero]

private theorem section_germ (hx : IsNormal X.S) {V : X.S.Opens} (hV : x ∈ V)
    (ha : LocalEquation (m • D) x a) (hu : u ≠ 0) (hs : IsSection D V m u) :
    ∃ z : X.S.presheaf.stalk x, algebraMap (X.S.presheaf.stalk x) X.S.functionField z = a*u := by
  obtain ⟨W,hW,h⟩ := ha
  apply germ_of_order_nonneg hx (V := W ⊓ V) ⟨hW,hV⟩
  intro P hp
  have hh := (unroundedSectionTest _ _ _ _ hu).mp hs P hp.2
  rw [← generator_order ⟨W,hp.1,h⟩ hu P rfl] at hh
  exact_mod_cast hh

theorem ample_finite_cartier (hx : IsNormal X.S) (hy : IsNormal Y.S)
    [IsAffineHom f] (hd : AmpleCartier π D) (hr : RestrictsCartier f D G) :
    AmpleCartier (f ≫ π) G := by
  refine ⟨hr.2.1,fun V y hyV => ?_⟩
  obtain ⟨m,u,A,hm,hs,hyA,hA,he⟩ := hd.2 V (f y) hyV
  have hu := ((he _).mp hyA).2.1
  obtain ⟨hD,_,t,s,ht,hs',hQ⟩ := restrict_nat hr m
  have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  obtain ⟨v,hv,hv'⟩ : ∃ v : Y.F, RestrictsFunction f (t*u) v ∧ v ≠ 0 := by
    obtain ⟨a,ha⟩ := frames_of_cartier hD (f y)
    obtain ⟨z,hz⟩ := section_germ hx hyV ha hu hs
    have hunit := (generator_unit hx ha hu z hz).mp ((he _).mp hyA).2
    have h₁ := restrict_germ f y z
    rw [hz] at h₁
    obtain ⟨W,hW,h⟩ := ha
    have hη : f (genericPoint Y.S) ∈ W :=
      (genericPoint_specializes y).mem_open (f ⁻¹ᵁ W).isOpen hW
    obtain ⟨r,hr',hr0⟩ := restrict_ratio hx (f := f) ht ⟨W,hη,h⟩
    have h₂ := restrict_mul hr' h₁
    rw [← mul_assoc,div_mul_cancel₀ _ h.1] at h₂
    exact ⟨_,h₂,mul_ne_zero hr0
      (Scheme.algebraMap_functionField_ne_zero (hunit.map (f.stalkMap y).hom).ne_zero)⟩
  have hloc (w : Y.S) (hw : (f ≫ π) w ∈ V.1) :
      ∃ (a : X.F) (b : Y.F) (z : X.S.presheaf.stalk (f w)), LocalEquation (m • D) (f w) a ∧
        LocalEquation (m • G) w b ∧
        algebraMap (X.S.presheaf.stalk (f w)) X.S.functionField z = a*u ∧
        algebraMap (Y.S.presheaf.stalk w) Y.S.functionField (f.stalkMap w z) = b*(v/s) := by
    obtain ⟨W,a,hW,h⟩ := hD (f w)
    have ha : LocalEquation (m • D) (f w) a := ⟨W,hW,h⟩
    have hη : f (genericPoint Y.S) ∈ W :=
      (genericPoint_specializes w).mem_open (f ⁻¹ᵁ W).isOpen hW
    obtain ⟨r,hr',hr0⟩ := restrict_ratio hx (f := f) ⟨W,hη,h⟩ ht
    obtain ⟨z,hz⟩ := section_germ hx hw ha hu hs
    refine ⟨a,s*r,z,ha,⟨f ⁻¹ᵁ W,hW,mul_ne_zero hs' hr0,?_⟩,hz,?_⟩
    · intro Q hW'
      obtain ⟨a',b',ha',hb',hb0,hb⟩ := hQ Q
      rw [hb,ord,ord,Scheme.ord_mul hs' hb0,Scheme.ord_mul hs' hr0]
      rw [show Y.S.ord b' Q.val = Y.S.ord r Q.val from
        order_agreement hx Q ha' ⟨W,hW',h⟩ h.1 hb' hr' hr0]
    · have h₁ := restrict_germ f w z
      rw [hz] at h₁
      have h₂ := restrict_mul hr' hv
      rw [← mul_assoc,div_mul_cancel₀ _ ht0] at h₂
      rw [restrict_unique h₁ h₂]
      field_simp
  refine ⟨m,v/s,f ⁻¹ᵁ A,hm,?_,hyA,hA.preimage f,fun w => ?_⟩
  · apply (unroundedSectionTest _ _ _ _ (div_ne_zero hv' hs')).mpr
    intro P hp
    obtain ⟨a,b,z,_,hb,_,hz⟩ := hloc P.val hp
    rw [← generator_order hb (div_ne_zero hv' hs') P rfl,ord,← hz]
    have hne : f.stalkMap P.val z ≠ 0 := by
      intro he
      obtain ⟨_,_,hb0,_⟩ := hb
      rw [he,map_zero] at hz
      exact (mul_ne_zero hb0 (div_ne_zero hv' hs')) hz.symm
    exact_mod_cast Scheme.ord_algebraMap_nonneg hne
  · change f w ∈ A ↔ π (f w) ∈ V.1 ∧ _
    rw [he]
    apply and_congr_right
    intro hw
    obtain ⟨a,b,z,ha,hb,hz,hz'⟩ := hloc w hw
    rw [generator_unit hx ha hu z hz,generator_unit hy hb (div_ne_zero hv' hs') _ hz']
    exact (isUnit_map_iff (f.stalkMap w).hom z).symm

theorem ample_finite (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (f : Y.S ⟶ X.S) [IsAffineHom f] (hd : Ample π D) :
    ∃ G, Restricts f D G ∧ Ample (f ≫ π) G := by
  obtain ⟨r,c,A,hA,rfl⟩ := hd
  choose B hB using fun i => restrictCartier_exists hx f (hA i).2.1
  exact ⟨_,⟨r+1,c,A,B,hB,rfl,rfl⟩,
    ⟨r,c,B,fun i => ⟨(hA i).1,ample_finite_cartier hx hy (hA i).2 (hB i)⟩,rfl⟩⟩

end BCHM.Directed
end

/-! Lower the floor away from a chosen stratum, then use adjunction
to the resulting minimal stratum and a diluted ample representative. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1 Strata
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {K B : Divisor X} {π : X.S ⟶ U.S}

theorem dlt_lower (h : Dlt K B) {D : Divisor X} (hd : RCartier (K+D))
    (hD : 0 ≤ D) (hle : D ≤ B) : Dlt K D := by
  have hx := h.1.2.1
  have hk : SubPair K D := ⟨hx.1,hx.2.1,hd⟩
  have ht (W : Variety k) (hw : IsNormal W.S) (a : Modification W X) (E : Prime W) :
      ∃ d e, LogDiscrepancy a K B E d ∧ LogDiscrepancy a K D E e ∧ 0 ≤ d ∧ d ≤ e := by
    obtain ⟨d,⟨L,hl,hp,hc⟩,hn⟩ := h.1.2.2 W hw a E
    obtain ⟨M,hm,_⟩ := pullbackExists hx.1 hw a _ (realSub hx.2.2 hd)
    have hpos := (hm E).nonneg hx.1 (sub_nonneg.mpr (add_le_add_right hle K))
    refine ⟨d,d+M E,⟨L,hl,hp,hc⟩,⟨L,hl,hp,?_⟩,hn,le_add_of_nonneg_right hpos⟩
    have he := hc.add_smul (hm E) (-1)
    rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at he
    exact he
  obtain ⟨V,hV,hzero⟩ := h.2
  refine ⟨⟨hD,hk,?_⟩,V,?_,?_⟩
  · intro T hn a E
    obtain ⟨d,e,_,he,hd,hle⟩ := ht T hn a E
    exact ⟨e,he,hd.trans hle⟩
  · intro x h
    refine snc_of_subset D B ?_ x (hV x h)
    intro P hn hz
    exact hn (le_antisymm ((hle P).trans_eq hz) (hD P))
  · intro T hn a E he
    obtain ⟨d,e,hd,he',hnn,hle⟩ := ht T hn a E
    have heq := discrepancyUnique hk hn he' he
    exact hzero T hn a E ((le_antisymm (hle.trans_eq heq) hnn) ▸ hd)

/-- Lower every unit component that does not contain the chosen stratum.
The amount removed from the boundary is ample. -/
theorem lower_away (hπ : ProjectiveOver π) (hf : QFactorial X)
    (h : Dlt K B) (ha : AmpleFraction π B) (Z : Set X.S) (hz : Stratum B Z) :
    ∃ D, Dlt K D ∧ Ample π (B-D) ∧ Stratum D Z ∧
      ∀ T, Stratum D T → ¬ T ⊂ Z := by
  obtain ⟨A,hA,ha,hfrac⟩ := ha
  let F := B.filter fun P => B P = 1 ∧ ¬ Z ⊆ P.locus
  obtain ⟨ε,hε,ho⟩ := ampleOpen _ hπ h.1.2.1.1 A F ha (realCartierOfFactorial hf F)
  let t := min 1 (ε/2)
  have ht : 0 < t := lt_min one_pos (half_pos hε)
  have ht' : t ≤ 1 := min_le_left _ _
  have hamp := ho t (by rw [abs_of_pos ht]; exact (min_le_right _ _).trans_lt (half_lt_self hε))
  let D := B-(A+t • F)
  have hF : 0 ≤ F := by
    intro P
    simp only [F,Finsupp.filter_apply,Finsupp.zero_apply]
    split
    · exact h.1.1 P
    · exact le_rfl
  have hle : D ≤ B := sub_le_self _ (add_nonneg hA (smul_nonneg ht.le hF))
  have hD : 0 ≤ D := by
    apply sub_nonneg.mpr
    intro P
    have hh := hfrac P
    by_cases hp : B P = 1
    · simp [Fraction,hp] at hh
      have haz : A P = 0 := le_antisymm hh (hA P)
      by_cases hZ : Z ⊆ P.locus
      · simp [F,hp,haz,hZ]
      · simpa [F,hp,haz,hZ] using ht'
    · simpa [F,Fraction,hp] using hh
  have keep (P : Prime X) (hp : B P = 1) (hZ : Z ⊆ P.locus) : D P = 1 := by
    have hh := hfrac P
    simp [Fraction,hp] at hh
    have haz : A P = 0 := le_antisymm hh (hA P)
    simp [D,F,hp,haz,hZ]
  have keep' (P : Prime X) (hp : D P = 1) : Z ⊆ P.locus := by
    by_contra hZ
    have hh : B P = 1 := le_antisymm (h.1.2.bound P) (hp ▸ hle P)
    have hn : 0 ≤ A P := hA P
    simp [D,F,hh,hZ] at hp
    linarith
  refine ⟨D,dlt_lower h (realCartierOfFactorial hf _) hD hle,?_,?_,?_⟩
  · simpa only [D,sub_sub_cancel] using hamp
  · obtain ⟨J,hJ,hb,hir,hsub,hmax⟩ := hz
    exact ⟨J,hJ,fun P hp => keep _ (hb _ hp) (hsub _ hp),hir,hsub,hmax⟩
  · rintro T ⟨J,_,hb,_,_,hmax⟩ hTZ
    exact hTZ.2 (hmax Z hz.choose_spec.2.2.1 (fun P hp => keep' _ (hb _ hp)) hTZ.1)

theorem klt_empty_floor {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : Dlt K B) (he : ∀ P, B P ≠ 1) : KltPair K B := by
  obtain ⟨W,a,L,G,hLG,hl,hg,hs,hb,hfloor⟩ := resolve_dlt hp h
  refine ⟨h.1.2.1,h.1.1,(kltOnResolution K B h.1.2.1 a hLG.1 L G
    hLG.2.1 hl hg hs).mpr fun E => (hb E).lt_of_ne fun hE => ?_⟩
  obtain ⟨P,hP,_⟩ := Set.mem_iUnion₂.mp (hfloor E hE)
  exact he P hP

theorem Normalization_proj {Z : Set X.S} (N : Normalization Z) (hπ : ProjectiveOver π) :
    ProjectiveOver (N.map ≫ π) := by
  have := N.closed
  have hi : IsProjectiveMorphism N.i :=
    ⟨0,N.i ≫ (projectiveSpaceOver.zeroIsoBase X.S).inv,inferInstance,
      by rw [Category.assoc,projectiveSpaceOver.zeroIsoBase_inv_comp_over,Category.comp_id]⟩
  exact ⟨IsProjectiveMorphism.comp (IsProjectiveMorphism.comp N.a.projective.1 hi) hπ.1,
    by rw [Normalization.map,Category.assoc,hπ.2,Category.assoc,N.base,N.a.projective.2]⟩

theorem add_ample_klt {p : ℕ} [CharP k p] (hp : p.Prime) (hπ : ProjectiveOver π)
    (h : Dlt K B) (he : ∀ P, B P ≠ 1) (H : Divisor X) (ha : Ample π H) :
    ∃ G, KltPair K G ∧ Big π G ∧ RelLinEq π (K+B+H) (K+G) := by
  have hx := h.1.2.1.1
  obtain ⟨F,_,hlin,_,_,hpert⟩ := Dilution.dltPerturbation hp π hπ K B H h
    (semiample_of_ample hx _ ha) 1 one_pos
  obtain ⟨hd,_,hf⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hd
  simp only [one_smul] at hf
  have hlin' : RelLinEq π H F := by
    obtain ⟨n,c,D,hD,hv⟩ := hlin
    exact ⟨n,fun i => -c i,D,hD,by rw [← neg_sub,hv]; simp [Finset.sum_neg_distrib]⟩
  refine ⟨B+F,klt_empty_floor hp hd (fun P hP => he P ((hf P).mp hP)),?_,?_⟩
  · obtain ⟨A,ha,hA⟩ := bigOfNumerical _ hπ hx _ _
      (numericalOfLinear _ hπ hx _ _ hlin') ⟨_,ha,le_rfl⟩
    exact ⟨A,ha,hA.trans (le_add_of_nonneg_left h.1.1)⟩
  · obtain ⟨n,c,D,hD,hv⟩ := hlin'
    exact ⟨n,c,D,hD,by rw [← add_assoc,add_sub_add_left_eq_sub,hv]⟩

end BCHM.Directed
end
