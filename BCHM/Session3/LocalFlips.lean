module

public import BCHM.Session3.SmallModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import BCHM.Session2.ResolutionIdeal
public import BCHM.Session2.ResolutionLocus
public import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import BCHM.Session5.DesIdeal
import Mathlib.Tactic.Linarith
public import BCHM.Session3.Projective
public import BCHM.Divisors
import BCHM.Session5.DesGenerated
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.SectionExtension.AmpleConsumers
public import BCHM.Session3.OpenDiscrepancy
public import BCHM.Session3.FlipPositivity
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import BCHM.Session5.AmpleSums
import BCHM.Session3.AmpleModels

universe u

/-! One degree valid on finitely many base charts. Once a degree controls
all sections, any positive multiple does so as well. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Models
variable {k : Type u} [Field k] {X Y : Variety k}

def Controls (D : Divisor X) (d : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → d ∣ m → ∀ (Y : Variety k) (a : Modification Y X) (G : Divisor Y),
    IsNormal Y.S → AmpleCartier a.f G → PushesTo a G (m • D) → pulls D m a G → Small a

theorem section_mul (D : Divisor X) (m n : ℕ) (s : X.F) :
    IsSection (m • D) ⊤ n s ↔ IsSection D ⊤ (n*m) s := by
  simp only [IsSection,Nat.cast_mul,mul_assoc,Finsupp.nsmul_apply,nsmul_eq_mul]

theorem controls_of_generation [IsAffine X.S] (hx : IsNormal X.S)
    (D : Divisor X) (r : ℕ) (hr : 0 < r)
    (hfg : FinitelyGeneratedOver (X := X) (U := X) (𝟙 X.S) (r • D)) :
    ∃ d : ℕ, 0 < d ∧ Controls D d := by
  obtain ⟨N,hN,htrans⟩ := transfer_all hx _ hfg
  refine ⟨N*r,Nat.mul_pos hN hr,fun m hm hdiv Y a G hy ha hp h => ?_⟩
  obtain ⟨l,hl⟩ := hdiv
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun he => hm.ne' (by rw [hl,he,mul_zero])
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let L := (l : ℝ)⁻¹ • G
  have hu : pulls (r • D) N a L := by
    intro t ht
    have hv := degree_test D m a G h hm (N*r) ⟨l,hl⟩ t ((section_mul D r N t).mp ht)
    have he (P : Prime Y) : ((N*r : ℕ) : ℝ) * ((m : ℝ)⁻¹ • G) P = (1 : ℕ) * (L P : ℝ) := by
      simp only [L,Finsupp.smul_apply,smul_eq_mul,Nat.cast_one,one_mul,← mul_assoc]
      congr 1
      rw [← div_eq_mul_inv,div_eq_iff hm',hl,Nat.cast_mul]
      field_simp
      push_cast
      <;> ring
    simpa only [IsSection,he] using hv
  apply no_exceptional hx hy a _ G ha hp
  intro n s hs
  have heq : n * m = n * (N*l) * r := by rw [hl]; ring
  have hsec : IsSection (r • D) ⊤ (n*(N*l)) s :=
    (section_mul D _ _ _).mpr (heq ▸ (section_mul D m n s).mp hs)
  have hv := htrans Y a hy L hu _ _ hsec
  have he (P : Prime Y) :
      ((n*(N*l) : ℕ) : ℝ) * ((N : ℝ)⁻¹ • L) P = (n : ℝ) * G P := by
    simp only [L,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul]
    field_simp
  simpa only [IsSection,he] using hv

theorem common_multiple {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]
    (O : Z → Opens Z) (ho : ∀ z, z ∈ O z) (m : Z → ℕ) (hm : ∀ z, 0 < m z) :
    ∃ n : ℕ, 0 < n ∧ ∀ z, ∃ w, z ∈ O w ∧ m w ∣ n := by
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun z => (O z : Set Z))
    (fun z => (O z).isOpen) fun z _ => Set.mem_iUnion.mpr ⟨z,ho z⟩
  refine ⟨∏ w ∈ S, m w,Finset.prod_pos (fun w _ => hm w),fun z => ?_⟩
  obtain ⟨w,hw,hz⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ z))
  exact ⟨w,hz,Finset.dvd_prod_of_mem m hw⟩

end BCHM.Session3.Models
end

/-! The negative of the exceptional Cartier divisor on a normalized
blowup. Its coefficients are the minima of the orders of the given
ideal, on every affine open meeting the corresponding centre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors
open scoped Classical nonZeroDivisors
namespace BCHM.Session3.Polar
open Resolution Resolution.ExceptionalDivisor
variable {k : Type u} [Field k] {X Y T : Variety k}

theorem stalk (a : Modification Y X) (I : X.S.IdealSheafData) (U : X.S.affineOpens)
    (y : Y.S) (hu : a.f y ∈ U.val) :
    (I.ideal U).map (Chart.atPoint a.f U y hu).hom = IdealSheafData.stalk (I.comap a.f) y := by
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv]
  exact Chart.comap_germ I a.f U y hu ⟨V,hV⟩ hv

theorem germ (a : Modification Y X) (U : X.S.affineOpens) [Nonempty U.val]
    (y : Y.S) (hu : a.f y ∈ U.val) (s : Γ(X.S,U.val)) :
    algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (Chart.atPoint a.f U y hu s) =
      a.pull (X.S.germToFunctionField U.val s) := by
  rw [← X.S.algebraMap_germ_eq_germToFunctionField hu,stalk_comm]
  rfl

theorem invertible (b : Modification Y T) (J : T.S.IdealSheafData)
    (hJ : IsEffectiveCartierDivisor J) : IsEffectiveCartierDivisor (J.comap b.f) := by
  have hp (x : T.S) : ∃ A : T.S.affineOpens, x ∈ A.1 ∧ ∃ t : Γ(T.S,A.1),
      t ∈ nonZeroDivisors _ ∧ J.ideal A = Ideal.span {t} := by
    obtain ⟨U,hU,hx,t,ht,hgen⟩ := exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor J hJ x
    exact ⟨⟨U,hU⟩,hx,t,isRegular_iff_mem_nonZeroDivisors.mp ht,hgen⟩
  apply isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro y
  obtain ⟨U,hy,t,ht,he⟩ := invertible_pull b J hp y
  exact ⟨U.val,U.property,hy,t,isRegular_iff_mem_nonZeroDivisors.mpr ht,he⟩

theorem pull_span (c : Modification T X) (b : Modification Y T) (I : X.S.IdealSheafData)
    (U : X.S.affineOpens) (y : Y.S) (hy : c.f (b.f y) ∈ U.val) (t : Γ(X.S,U.val))
    (h : (I.ideal U).map (Chart.atPoint c.f U (b.f y) hy).hom =
      Ideal.span {Chart.atPoint c.f U (b.f y) hy t}) :
    IdealSheafData.stalk (I.comap (compose c b).f) y =
      Ideal.span {Chart.atPoint (compose c b).f U y hy t} := by
  rw [← stalk (compose c b) I U y hy]
  have he : Chart.atPoint (compose c b).f U y hy =
      Chart.atPoint c.f U (b.f y) hy ≫ b.f.stalkMap y := by
    change Chart.atPoint (b.f ≫ c.f) U y hy = _
    unfold Chart.atPoint
    rw [Scheme.Hom.stalkMap_comp,Category.assoc]
    rfl
  rw [he,CommRingCat.hom_comp,← Ideal.map_map,h,Ideal.map_span,Set.image_singleton]
  rfl

theorem normalized_charts (c : Modification T X) (b : Modification Y T)
    [AlgebraicGeometry.IsFinite b.f] (I : X.S.IdealSheafData)
    (e : T.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = c.f)
    (U : X.S.affineOpens) (x : Y.S) (hx : (compose c b).f x ∈ U.val) :
    ∃ (t : I.ideal U) (V : Y.S.Opens), t.val ≠ 0 ∧ x ∈ V ∧ IsAffineOpen V ∧
      V ≤ (compose c b).f ⁻¹ᵁ U.val ∧ ∀ y : Y.S, ∀ hy : (compose c b).f y ∈ U.val,
      y ∈ V ↔ IdealSheafData.stalk (I.comap (compose c b).f) y =
        Ideal.span {Chart.atPoint (compose c b).f U y hy t.val} := by
  obtain ⟨t,A,ht,ha,hA,hle,hgen⟩ := Chart.opens I c.f e he U (b.f x) hx
  refine ⟨t,b.f ⁻¹ᵁ A,ht,ha,hA.preimage b.f,fun _ hz => hle hz,fun y hy => ?_⟩
  have : Nonempty U.val := ⟨⟨_,hy⟩⟩
  let r := Chart.atPoint c.f U (b.f y) hy
  have hn (s : Γ(X.S,U.val)) (hs : s ≠ 0) : r s ≠ 0 := by
    intro hh
    have hne := (map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr hs
    apply (map_ne_zero_iff _ c.pull.injective).mpr hne
    rw [← germ c U (b.f y) hy]
    change algebraMap _ _ (r s) = _
    rw [hh,map_zero]
  constructor
  · exact fun h => pull_span c b I U y hy _ ((hgen _ hy (hn _ ht)).mp h)
  intro h
  obtain ⟨s,B,hs,hB,_,_,hgen'⟩ := Chart.opens I c.f e he U (b.f y) hy
  have hs' : (I.ideal U).map r.hom = Ideal.span {r s.val} := (hgen' _ hy (hn _ hs)).mp hB
  have ht' : r t.val ∈ Ideal.span {r s.val} := by
    rw [← hs']; exact Ideal.mem_map_of_mem _ t.property
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ht'
  let φ := (b.f.stalkMap y).hom
  have e' (w : Γ(X.S,U.val)) :
      Chart.atPoint (compose c b).f U y hy w = φ (r w) := by
    change Chart.atPoint (b.f ≫ c.f) U y hy w = _
    unfold Chart.atPoint
    rw [Scheme.Hom.stalkMap_comp]; rfl
  have hm : φ (r s.val) ∈ Ideal.span {φ (r t.val)} := by
    rw [← e',← e',← h,← stalk (compose c b) I U y hy]
    exact Ideal.mem_map_of_mem _ s.property
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hm
  have hs0 : φ (r s.val) ≠ 0 := by
    rw [← e']
    intro hh
    apply (map_ne_zero_iff _ (compose c b).pull.injective).mpr
      ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr hs)
    rw [← germ (compose c b) U y hy,hh,map_zero]
  have hu' : IsUnit u := by
    apply (isUnit_map_iff φ u).mp
    refine isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ hs0 ?_⟩
    rw [mul_one,← mul_assoc,← map_mul,← hu,← hv]
  apply (hgen _ hy (hn _ ht)).mpr
  change (I.ideal U).map r.hom = Ideal.span {r t.val}
  rw [hu,Ideal.span_singleton_mul_right_unit hu',hs']

structure Polarization (a : Modification Y X) (I : X.S.IdealSheafData) (H : Divisor Y) : Prop where
  ample : AmpleCartier a.f H
  lower : ∀ (U : X.S.affineOpens) [Nonempty U.val] (P : Prime Y), a.f P.val ∈ U.val →
    ∀ s ∈ I.ideal U, s ≠ 0 → 0 ≤ (ord P (a.pull (X.S.germToFunctionField U.val s)) : ℝ) + H P
  attains : ∀ (U : X.S.affineOpens) [Nonempty U.val] (P : Prime Y), a.f P.val ∈ U.val →
    ∃ s ∈ I.ideal U, s ≠ 0 ∧ (ord P (a.pull (X.S.germToFunctionField U.val s)) : ℝ) + H P = 0

theorem polarize (c : Modification T X) (b : Modification Y T)
    [AlgebraicGeometry.IsFinite b.f] (hy : IsNormal Y.S) (I : X.S.IdealSheafData)
    (e : T.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = c.f)
    (hI : IsEffectiveCartierDivisor (I.comap (compose c b).f)) :
    ∃ H, Polarization (compose c b) I H := by
  let a := compose c b
  obtain ⟨G,hc,_,_,hg⟩ := ExceptionalDivisor.divisor (Y := Y) _ hI
  have hlow (U : X.S.affineOpens) [Nonempty U.val] (P : Prime Y) (hp : a.f P.val ∈ U.val)
      (s) (hs : s ∈ I.ideal U) (hs0 : s ≠ 0) :
      0 ≤ (ord P (a.pull (X.S.germToFunctionField U.val s)) : ℝ) + (-G) P := by
    have hn := (map_ne_zero_iff _ a.pull.injective).mpr
      ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr hs0)
    obtain ⟨V,u,hv,hu,heu⟩ := local_equation (Y := Y) _ hI P.val
    have h := ord_le P u hu (heu _ hv) (Chart.atPoint a.f U P.val hp s)
      (fun h => hn ((germ a U _ hp s).symm.trans (by rw [h,map_zero]))) (by
        rw [← stalk a I U P.val hp]
        exact Ideal.mem_map_of_mem _ hs)
    rw [germ] at h
    rw [Finsupp.neg_apply,← sub_eq_add_neg,hg P _ hu (heu _ hv)]
    exact sub_nonneg.mpr (Int.cast_le.mpr h)
  refine ⟨-G,⟨⟨by simpa using Comparison.cartierInt hc (-1),?_⟩,hlow,?_⟩⟩
  · intro U x hx
    obtain ⟨t,A,ht,ha,hA,hle,htest⟩ := normalized_charts c b I e he U x hx
    have : Nonempty U.val := ⟨⟨_,hx⟩⟩
    let s := a.pull (X.S.germToFunctionField U.val t.val)
    have hs : s ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr
      ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
    refine ⟨1,s,A,one_pos,(section_iff _ _ _ _ hs).mpr ?_,ha,hA,fun y => ?_⟩
    · intro P hp
      simpa using hlow U P hp t.val t.property ht
    constructor
    · intro h
      refine ⟨hle h,hs,A,h,fun P hp => ?_⟩
      rw [Finsupp.neg_apply,Nat.cast_one,one_mul,
        hg P s hs ⟨_,germ a U _ (hle hp) _,(htest _ (hle hp)).mp hp⟩,add_neg_cancel]
    · rintro ⟨hu,h⟩
      obtain ⟨v,hv,heq⟩ := generates_iff hy _ hI G hg s hs y h
      have hh := (FaithfulSMul.algebraMap_injective (Y.S.presheaf.stalk y) Y.S.functionField)
        ((germ a U y hu t.val).trans hv.symm)
      apply (htest _ hu).mpr
      rw [hh]; exact heq
  · intro U _ P hp
    obtain ⟨t,A,ht,ha,_,_,htest⟩ := normalized_charts c b I e he U P.val hp
    let s := a.pull (X.S.germToFunctionField U.val t.val)
    have hs : s ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr
      ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
    refine ⟨t.val,t.property,ht,?_⟩
    rw [Finsupp.neg_apply,hg P s hs ⟨_,germ a U _ hp _,(htest _ hp).mp ha⟩]
    exact add_neg_cancel _

theorem exists_polarization (I : X.S.IdealSheafData) (hn : I ≠ ⊥) :
    ∃ (Y : Variety k) (a : Modification Y X) (H : Divisor Y), IsNormal Y.S ∧ Polarization a I H := by
  have := isIntegral_blowUp I hn
  have hp := projective_blowUp (X := X) I
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  let T : Variety k := ⟨blowUp I,blowUpToBase I ≫ X.toSpec,quasiProjective_comp (X := X) _ hp⟩
  obtain ⟨c,hc⟩ := modification_of_birational (T := T) (X := X) (blowUpToBase I)
    ⟨hp,rfl⟩ (isBirational_blowUpToBase I hn)
  obtain ⟨Y,b,hy,hb⟩ := normalization T
  have ht : IsEffectiveCartierDivisor (I.comap c.f) := by
    rw [hc]; exact Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  have hi : IsEffectiveCartierDivisor (I.comap (compose c b).f) := by
    change IsEffectiveCartierDivisor (I.comap (b.f ≫ c.f))
    rw [Scheme.IdealSheafData.comap_comp]
    exact invertible b _ ht
  obtain ⟨H,hH⟩ := polarize c b hy I (Iso.refl _) ((Category.id_comp _).trans hc.symm) hi
  exact ⟨Y,compose c b,H,hy,hH⟩

end BCHM.Session3.Polar
end

/-! Order minima for the ideal of a nonpositive integral divisor.
The resulting model tests sections on every affine base open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Models
variable {k : Type u} [Field k] {X Y : Variety k}

def tests (a : Modification Y X) (D : Divisor X) (G : Divisor Y) : Prop :=
  ∀ V : X.S.affineOpens, ∀ s : X.F, IsSection D V.val 1 s →
    IsSection G (a.f ⁻¹ᵁ V.val) 1 (a.pull s)

theorem represents (hx : IsNormal X.S) (D : Divisor X) (hd : D ≤ 0)
    (V : X.S.affineOpens) [Nonempty V.val] {s : X.F} (hs : s ≠ 0)
    (h : IsSection D V.val 1 s) :
    ∃ t ∈ (NV.vanishingSheaf hx (-D)).ideal V, t ≠ 0 ∧ X.S.germToFunctionField V.val t = s := by
  have hl (P : Prime X) (hp : P.val ∈ V.val) : (-D) P ≤ (ord P s : ℝ) := by
    have hh := (unroundedSectionTest _ _ _ _ hs).mp h P hp
    rw [Nat.cast_one,one_mul] at hh
    rw [Finsupp.neg_apply]
    linarith
  obtain ⟨t,ht⟩ := exists_regular_section hx V.val s (fun P hp => by
    have h0 : D P ≤ 0 := hd P
    exact Int.cast_nonneg_iff (R := ℝ) |>.mp ((show (0 : ℝ) ≤ (-D) P by
      rw [Finsupp.neg_apply]; exact neg_nonneg.mpr h0).trans (hl _ hp)))
  refine ⟨t,?_,fun h0 => hs (ht.symm.trans (by rw [h0,map_zero])),ht⟩
  intro _ _ P hp
  change (-D) P ≤ (ord P (X.S.germToFunctionField V.val t) : ℝ)
  rw [ht]
  exact hl P hp

theorem vanishing_nonzero (hx : IsNormal X.S) (D : Divisor X) (hd : D ≤ 0) :
    NV.vanishingSheaf hx (-D) ≠ ⊥ := by
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint X.S))
  have : Nonempty V := ⟨⟨_,hv⟩⟩
  obtain ⟨s,hs,hsec,_⟩ := clear_away hx V hV (genericPoint X.S) hv D 1 one_ne_zero (by
    intro P hP
    have he := (hP.antisymm (genericPoint_specializes _)).eq
    have hz := P.property
    rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hz
    exact (zero_ne_one hz).elim)
  obtain ⟨t,ht,ht0,_⟩ := represents hx D hd ⟨V,hV⟩ hs
    ((unroundedSectionTest D V 1 s hs).mpr (by simpa using hsec))
  intro he
  rw [he] at ht
  exact ht0 ht

theorem vanishing_model (hx : IsNormal X.S) (D : Divisor X)
    (hd : D ≤ 0) (hi : IntegralDiv D) :
    ∃ (Y : Variety k) (a : Modification Y X) (G : Divisor Y),
      IsNormal Y.S ∧ AmpleCartier a.f G ∧ PushesTo a G D ∧ tests a D G := by
  obtain ⟨Y,a,G,hy,hg⟩ := Polar.exists_polarization _ (vanishing_nonzero hx D hd)
  have ht : tests a D G := by
    intro V s hs
    by_cases h0 : s = 0
    · exact .inl (by rw [h0,map_zero])
    apply (unroundedSectionTest _ _ _ _ ((map_ne_zero_iff _ a.pull.injective).mpr h0)).mpr
    intro E hp
    have : Nonempty V.val := ⟨⟨_,hp⟩⟩
    obtain ⟨t,h,hne,he⟩ := represents hx D hd V h0 hs
    simpa only [he,Nat.cast_one,one_mul] using hg.lower V E hp t h hne
  refine ⟨Y,a,G,hy,hg.ample,?_,ht⟩
  intro P E hE
  obtain ⟨O,ho,hp,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top P.val)
  have : Nonempty O := ⟨⟨_,hp⟩⟩
  let V : X.S.affineOpens := ⟨O,ho⟩
  have hE' : a.f E.val ∈ V.val := hE.symm ▸ hp
  apply le_antisymm
  · obtain ⟨t,ht,ht0,he⟩ := hg.attains V E hE'
    have hh : (-D) P ≤ (ord P (X.S.germToFunctionField O t) : ℝ) :=
      ht inferInstance ht0 P hp
    rw [a.ord_pull hx hy E P hE] at he
    rw [Finsupp.neg_apply] at hh
    change (ord P (X.S.germToFunctionField O t) : ℝ) + G E = 0 at he
    linarith
  · obtain ⟨z,hz⟩ := hi P
    obtain ⟨s,hs,hsec,he⟩ := exact_order hx O ho P hp D z hz
    have h := (unroundedSectionTest _ _ _ _ ((map_ne_zero_iff _ a.pull.injective).mpr hs)).mp
      (ht V s ((unroundedSectionTest D O 1 s hs).mpr (by simpa using hsec))) E hE'
    rw [a.ord_pull hx hy E P hE,Nat.cast_one,one_mul] at h
    linarith

end BCHM.Session3.Models
end

/-! A common Cartier denominator on a quasi-projective base.
An ample section avoiding a finite set of prime divisors in its
nonvanishing open gives a Cartier divisor positive along every one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveFromSections
open Stacks.HProjective Stacks.SectionExtension
open scoped Classical
namespace BCHM.Session3
open ChartDivisor
variable {k : Type u} [Field k] {X : Variety k}

theorem section_bound (hx : IsNormal X.S) (L : X.S.Modules)
    [Stacks.Ample.IsInvertibleModule X.S L] {ι : Type u} [Finite ι] (s : ι → Γ(L,⊤))
    (hc : ∀ x : X.S, ∃ i, x ∈ nvCover s i) (b : Live s) :
    ∃ D : Divisor X, Cartier D ∧ 0 ≤ D ∧ ∀ P : Prime X, P.val ∉ nvCover s b.val → 1 ≤ D P := by
  obtain ⟨D,he⟩ := exists_divisor s hc b
  refine ⟨D,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := live_cover s hc x
    exact ⟨_,_,hi,quot_ne s i b,he i⟩
  · intro P
    obtain ⟨i,hi⟩ := live_cover s hc P.val
    rw [Finsupp.zero_apply,he i P hi]
    exact_mod_cast (quot_ord s i b P hi)
  · intro P hp
    obtain ⟨i,hi⟩ := live_cover s hc P.val
    have := primeStalkDVR hx P
    have hu := mt (quot_unit s i b hi).mpr hp
    have hn := quot_ne s i b
    rw [he i P hi,← quot_germ s i b hi]
    rw [← quot_germ s i b hi] at hn
    have hm := (Scheme.mem_maximalIdeal_iff_one_le_ord
      (show X.S.presheaf.germ _ _ hi (ratio s i.val b.val) ≠ 0 from
        fun h => hn (by rw [h,map_zero]))).mp hu
    exact_mod_cast hm

section
attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
open Stacks.AmpleFiniteAvoidance Stacks.SectionProduct Stacks.TensorPowers

theorem denominator (hx : IsNormal X.S) (O : X.S.Opens) (ho : genericPoint X.S ∈ O) :
    ∃ D : Divisor X, Cartier D ∧ 0 ≤ D ∧ ∀ P : Prime X, P.val ∉ O → 1 ≤ D P := by
  obtain ⟨_,L,hi,ha⟩ := isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective
  have hamp := isAmple_of_isRelativelyAmple_of_isAffine X.toSpec L ha
  obtain ⟨n,a,hn,hg,hle,_⟩ := exists_affine_nvOpen_containing_finite_le_of_isAmple L hamp
    (Set.finite_singleton (genericPoint X.S)) O (Set.singleton_subset_iff.mpr ho)
  obtain ⟨N,a',F,c,_,_,he,_,hc⟩ := exists_common_degree_affine_cover L hamp hn a
  let M := natTensorPow L N
  let s : Option {y : X.S // y ∈ F} → Γ(M,⊤) :=
    fun i => globalSection X.S M (i.elim a' c)
  have hs : ∀ x : X.S, ∃ i, x ∈ nvCover s i := by
    intro x
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hc (Opens.mem_top x))
    exact ⟨some i,hi⟩
  have he' : nvCover s none = nvOpen L a := by
    change nvOpen L a' = nvOpen L a
    exact Opens.ext he
  let b : Live s := ⟨none,by rw [he']; exact hg (Set.mem_singleton _)⟩
  obtain ⟨D,hD,hD0,hp⟩ := section_bound hx M s hs b
  refine ⟨D,hD,hD0,fun P hP => hp P ?_⟩
  change P.val ∉ nvCover s none
  rw [he']
  exact fun h => hP (hle h)
end

theorem effective_bound (hx : IsNormal X.S) (G : Divisor X) :
    ∃ D : Divisor X, Cartier D ∧ 0 ≤ D ∧ G ≤ D := by
  have hc : IsClosed (support G) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let O : X.S.Opens := ⟨(support G)ᶜ,hc.isOpen_compl⟩
  obtain ⟨D,hD,hD0,h⟩ := denominator hx O (genericOutside G)
  obtain ⟨r,hr⟩ := (G.support.finite_toSet.image G).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt r
  refine ⟨n • D,NV.cartierNat hD n,nsmul_nonneg hD0 _,fun P => ?_⟩
  by_cases hp : P ∈ G.support
  · have h1 := h P (fun he => he (Set.mem_iUnion₂.mpr ⟨P,hp,subset_closure (Set.mem_singleton _)⟩))
    rw [Finsupp.nsmul_apply,nsmul_eq_mul]
    exact (hr (Set.mem_image_of_mem G hp)).trans
      (hn.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1))
  · rw [Finsupp.notMem_support_iff.mp hp]
    exact (show 0 ≤ n • D from nsmul_nonneg hD0 _) P

end BCHM.Session3
end

/-! Small ample models on a covering by affine open immersions.
Only one degree is used to construct the global modification.
On each affine, the tests for that degree force smallness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
namespace BCHM.Session3.Glue
open Models
variable {k : Type u} [Field k] {X Y W T : Variety k}

def Model (D : Divisor X) : Prop :=
  ∃ (Y : Variety k) (a : Modification Y X) (G : Divisor Y),
    IsNormal Y.S ∧ QFactorial Y ∧ Small a ∧ PushesTo a G D ∧ Ample a.f G

def Local (D : Divisor X) : Prop :=
  ∀ x : X.S, ∃ (T : Variety k) (j : T.S ⟶ X.S) (_ : IsOpenImmersion j),
    j ≫ X.toSpec = T.toSpec ∧ x ∈ Set.range j ∧ IsAffine T.S ∧
    IsNormal T.S ∧ Model (Open.divisor j D)

theorem base_open (a : Modification Y X) (hy : IsNormal Y.S) (j : T.S ⟶ X.S)
    [IsOpenImmersion j] (hj : j ≫ X.toSpec = T.toSpec) :
    ∃ (W : Variety k) (b : Modification W T) (i : W.S ⟶ Y.S),
      IsOpenImmersion i ∧ i ≫ Y.toSpec = W.toSpec ∧ IsNormal W.S ∧
      i ≫ a.f = b.f ≫ j ∧ Set.range i = a.f ⁻¹' Set.range j := by
  let U := j.opensRange
  let V := a.f ⁻¹ᵁ U
  have hu : (U : Set X.S).Nonempty := Set.range_nonempty _
  have hv : (V : Set Y.S).Nonempty := by
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,rfl⟩ := Resolution.surjective a x
    exact ⟨y,hx⟩
  let W := Open.openPart Y V hv
  let T' := Open.openPart X U hu
  let e : T'.S ≅ T.S := j.isoOpensRange.symm
  obtain ⟨c,hc⟩ := Open.openModel a U hu hv
  have he : e.hom ≫ j = U.ι := by
    rw [← cancel_epi e.inv,Iso.inv_hom_id_assoc]
    exact j.isoOpensRange_hom_ι.symm
  have he' : e.hom ≫ T.toSpec = T'.toSpec := by
    rw [← hj,← Category.assoc,he]
  have hpr : ProjectiveOver (X := W) (U := T) (c.f ≫ e.hom) :=
    ⟨IsProjectiveMorphism.of_iso (Iso.refl _) e (by simp) c.projective.1,
      by rw [Category.assoc,he',c.projective.2]⟩
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational _ hpr
    (c.birational.comp (Open.birational (X := T) (Y := T') e.hom))
  refine ⟨W,b,V.ι,inferInstance,rfl,Open.normalOpenPart Y hy V,?_,?_⟩
  · rw [hb,Category.assoc,he,hc,morphismRestrict_ι]
  · exact V.range_ι

theorem small (a : Modification Y X) (b : Modification W T)
    (i : W.S ⟶ Y.S) (j : T.S ⟶ X.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ a.f = b.f ≫ j) (ha : Small a) : Small b := by
  intro P
  rw [← coheight_eq_of_isOpenImmersion j]
  change Order.coheight ((b.f ≫ j) P.val) = 1
  rw [← he]
  exact ha (Open.prime i P)

theorem pushes (a : Modification Y X) (b : Modification W T)
    (i : W.S ⟶ Y.S) (j : T.S ⟶ X.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ a.f = b.f ≫ j) {D : Divisor X} {G : Divisor Y} (h : PushesTo a G D) :
    PushesTo b (Open.divisor i G) (Open.divisor j D) := by
  intro P Q hQ
  apply h (Open.prime j P) (Open.prime i Q)
  change (i ≫ a.f) Q.val = j P.val
  rw [he,Scheme.Hom.comp_apply,hQ]

theorem restrict_model (j : T.S ⟶ X.S) [IsOpenImmersion j] (hj : j ≫ X.toSpec = T.toSpec)
    {D : Divisor X} (h : Model D) : Model (Open.divisor j D) := by
  obtain ⟨Y,a,G,hy,hf,hs,hp,ha⟩ := h
  obtain ⟨W,b,i,hi,_,hw,he,hr⟩ := base_open a hy j hj
  exact ⟨W,b,Open.divisor i G,hw,Open.factorial i hf,small a b i j he hs,
    pushes a b i j he hp,Open.ample i j he hr ha⟩

theorem restrict_tests (a : Modification Y X) (b : Modification W T)
    (i : W.S ⟶ Y.S) (j : T.S ⟶ X.S) [IsOpenImmersion i] [IsOpenImmersion j] [IsAffine T.S]
    (he : i ≫ a.f = b.f ≫ j) (D : Divisor X) (N : ℕ) (G : Divisor Y)
    (h : tests a (N • D) G) : pulls (Open.divisor j D) N b (Open.divisor i G) := by
  have := Open.dominant i
  have := Open.dominant j
  intro t ht
  obtain ⟨s,rfl⟩ := (Open.open_bijective j).surjective t
  by_cases h0 : s = 0
  · exact .inl (by rw [h0,map_zero,map_zero])
  have hu : IsAffineOpen j.opensRange := isAffineOpen_opensRange j
  have hh : IsSection (N • D) j.opensRange 1 s := by
    apply (unroundedSectionTest _ _ _ _ h0).mpr
    intro P hP
    obtain ⟨Q,rfl⟩ := Open.prime_of_image j P hP
    have hq := (unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr h0)).mp ht Q trivial
    rw [Open.coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at hq
    rw [Nat.cast_one,one_mul,Finsupp.nsmul_apply,nsmul_eq_mul]
    exact hq
  rw [Open.pull_square b a j i he]
  have hn := (map_ne_zero_iff _ a.pull.injective).mpr h0
  apply (unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr hn)).mpr
  intro P _
  rw [Open.coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  apply (unroundedSectionTest _ _ _ _ hn).mp (h ⟨_,hu⟩ _ hh) (Open.prime i P)
  change (i ≫ a.f) P.val ∈ Set.range j
  rw [he]
  exact Set.mem_range_self _

theorem factorial_local (Y : Variety k)
    (h : ∀ y : Y.S, ∃ (W : Variety k) (i : W.S ⟶ Y.S), IsOpenImmersion i ∧
      y ∈ Set.range i ∧ QFactorial W) : QFactorial Y := by
  intro G hG
  have hu (y : Y.S) : ∃ (U : Y.S.Opens) (n : ℕ), y ∈ U ∧ 0 < n ∧
      ∀ z ∈ U, ∃ s, LocalEquation (n • G) z s := by
    obtain ⟨W,i,hi,⟨w,rfl⟩,hf⟩ := h y
    have := Open.dominant i
    obtain ⟨n,hn,hc⟩ := hf (Open.divisor i G) (fun P => hG (Open.prime i P))
    refine ⟨i.opensRange,n,⟨w,rfl⟩,hn,?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨V,s,hv,hs,he⟩ := hc z
    obtain ⟨t,rfl⟩ := (Open.open_bijective i).surjective s
    refine ⟨t,i ''ᵁ V,⟨z,hv,rfl⟩,(map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mp hs,?_⟩
    rintro P ⟨u,hu,hP⟩
    obtain ⟨Q,rfl⟩ := Open.prime_of_image i P ⟨u,hP⟩
    change i u = i Q.val at hP
    have hq := he Q (i.isOpenEmbedding.injective hP ▸ hu)
    rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at hq
    exact hq
  choose U n hU hn he using hu
  have := Y.compact
  obtain ⟨m,hm,h⟩ := common_multiple U hU n hn
  refine ⟨m,hm,fun z => ?_⟩
  obtain ⟨w,hw,l,hl⟩ := h z
  obtain ⟨s,V,hv,hs,hq⟩ := he w z hw
  refine ⟨V,s^l,hv,pow_ne_zero _ hs,fun P hp => ?_⟩
  rw [hl,mul_comm,mul_smul,Finsupp.nsmul_apply,nsmul_eq_mul,hq P hp,
    ord,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]

end BCHM.Session3.Glue
end

/-! Construction of the global model by a normalized blowup. The local
models are only used to obtain the finite generation bounds and to
identify the resulting small model via uniqueness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
namespace BCHM.Session3.Glue
open Models
variable {k : Type u} [Field k] {X Y W T : Variety k}

theorem scale {π : Y.S ⟶ X.S} {G : Divisor Y} (h : Ample π G) {c : ℝ} (hc : 0 < c) :
    Ample π (c • G) := by
  obtain ⟨r,b,L,hb,rfl⟩ := h
  exact ⟨r,fun i => c*b i,L,fun i => ⟨mul_pos hc (hb i).1,(hb i).2⟩,
    by simp only [Finset.smul_sum,smul_smul]⟩

theorem scaleModel {D : Divisor X} (h : Model D) {c : ℝ} (hc : 0 < c) : Model (c • D) := by
  obtain ⟨Y,a,G,hy,hq,hs,hp,ha⟩ := h
  refine ⟨Y,a,c • G,hy,hq,hs,?_,scale ha hc⟩
  intro P Q he
  rw [Finsupp.smul_apply,Finsupp.smul_apply,hp P Q he]

theorem invertScale {D : Divisor X} {m : ℕ} (hm : 0 < m) (h : Model (m • D)) : Model D := by
  have h' := scaleModel h (inv_pos.mpr (Nat.cast_pos.mpr hm) : 0 < (m : ℝ)⁻¹)
  rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at h'

theorem shift (hx : IsNormal X.S) {D L : Divisor X} (hd : IntegralDiv D)
    (hl : Cartier L) (h : Model D) : Model (D-L) := by
  obtain ⟨Y,a,G,hy,hq,hs,hp,ha⟩ := h
  have hrat : RationalDiv G := by
    intro E
    let P : Prime X := ⟨_,hs E⟩
    obtain ⟨z,hz⟩ := hd P
    exact ⟨z,by rw [hp P E rfl,hz]; simp⟩
  obtain ⟨m,hm,ha'⟩ := Session5.ampleMultiple hrat ha
  obtain ⟨F,hF,h⟩ := Resolution.pull_cartier a hx _ (Comparison.cartierNat hl m)
  have hf : PushesTo a F (m • L) := by
    intro P Q he
    obtain ⟨V,t,hv,_,hv',he'⟩ := h P.val
    rw [he' Q (he.symm ▸ hv),hv' P hv,a.ord_pull hx hy Q P he]
  have hang := Resolution.ample_twist hy a _ F ha' hF (by
    intro x
    obtain ⟨V,t,hv,ht,_,ht'⟩ := h x
    exact ⟨V,a.pull t,hv,(map_ne_zero_iff _ a.pull.injective).mpr ht,ht'⟩)
  apply invertScale hm
  refine ⟨Y,a,m • G-F,hy,hq,hs,?_,0,fun _ => 1,fun _ => m • G-F,
    fun _ => ⟨one_pos,hang⟩,by simp⟩
  intro P Q he
  rw [smul_sub,Finsupp.sub_apply,Finsupp.sub_apply,hf P Q he,Finsupp.nsmul_apply,
    Finsupp.nsmul_apply,hp P Q he]
  rfl

theorem shifted_local {D L : Divisor X} (hd : IntegralDiv D)
    (hl : Cartier L) (h : Local D) : Local (D-L) := by
  intro x
  obtain ⟨T,j,hj,he,hr,ht,hn,hm⟩ := h x
  refine ⟨T,j,hj,he,hr,ht,hn,?_⟩
  have he' : Open.divisor j (D-L) = Open.divisor j D - Open.divisor j L := by ext; rfl
  rw [he']
  exact shift hn (fun Q => hd (Open.prime j Q)) (Open.cartier j hl) hm

variable [IsAlgClosed k]

theorem uniform_chart {D : Divisor X} (hd : IntegralDiv D) (h : Local D) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : X.S, ∃ (T : Variety k) (j : T.S ⟶ X.S) (_ : IsOpenImmersion j),
      j ≫ X.toSpec = T.toSpec ∧ x ∈ Set.range j ∧ IsAffine T.S ∧ IsNormal T.S ∧
      Model (Open.divisor j D) ∧ ∃ d : ℕ, d ∣ m ∧ Controls (Open.divisor j D) d := by
  choose T j hj he hr ht hn hm using h
  have hc (x : X.S) : ∃ d : ℕ, 0 < d ∧ Controls (Open.divisor (j x) D) d := by
    have hD : IntegralDiv (Open.divisor (j x) D) := fun P => hd (Open.prime (j x) P)
    obtain ⟨Y,a,G,hy,_,hs,hp,ha⟩ := hm x
    obtain ⟨r,hr,hfg⟩ := modelGeneration (hn x) _ hD a G hy hs hp ha
    exact controls_of_generation (hn x) _ r hr hfg
  choose d hd' hcont using hc
  have := X.compact
  obtain ⟨m,hpos,hcov⟩ := common_multiple (fun x => (j x).opensRange) hr d hd'
  refine ⟨m,hpos,fun x => ?_⟩
  obtain ⟨z,hz,hdiv⟩ := hcov x
  exact ⟨T z,j z,hj z,he z,hz,ht z,hn z,hm z,d z,hdiv,hcont z⟩

theorem negative_model (hx : IsNormal X.S) (D : Divisor X) (hd : IntegralDiv D)
    (h0 : D ≤ 0) (h : Local D) : Model D := by
  obtain ⟨m,hm,hchart⟩ := uniform_chart hd h
  have hD : IntegralDiv (m • D) := by
    intro P
    obtain ⟨z,hz⟩ := hd P
    exact ⟨(m : ℤ)*z,by simp [Finsupp.nsmul_apply,nsmul_eq_mul,hz]⟩
  obtain ⟨Y,a,G,hy,ha,hp,htest⟩ := vanishing_model hx (m • D) (nsmul_nonpos h0 _) hD
  have hloc (y : Y.S) :
      ∃ (W : Variety k) (i : W.S ⟶ Y.S), IsOpenImmersion i ∧ y ∈ Set.range i ∧
        QFactorial W ∧ ∀ P : Prime W, Order.coheight (a.f (i P.val)) = 1 := by
    obtain ⟨T,j,hj,he,hr,ht,hn,hmodel,d,hdiv,hd⟩ := hchart (a.f y)
    obtain ⟨W,b,i,hi,_,hw,hsq,hri⟩ := base_open a hy j he
    have ha' := Open.ampleCartier i j hsq hri ha
    have hp' : PushesTo b (Open.divisor i G) (m • Open.divisor j D) := by
      rw [show m • Open.divisor j D = Open.divisor j (m • D) by ext; rfl]
      exact pushes a b i j hsq hp
    have htest' := restrict_tests a b i j hsq D m G htest
    have hs := hd m hm hdiv W b _ hw ha' hp' htest'
    have hmodel' := scaleModel hmodel (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
    rw [Nat.cast_smul_eq_nsmul] at hmodel'
    obtain ⟨Z,c,H,hZ,hq,hsmall,hpush,hamp⟩ := hmodel'
    have hD' : IntegralDiv (m • Open.divisor j D) := fun Q => hD (Open.prime j Q)
    obtain ⟨e,_,_⟩ := smallAmpleUnique b c hn hw hZ hs hsmall _ hD' _ _ hp' hpush
      ⟨0,fun _ => 1,fun _ => Open.divisor i G,fun _ => ⟨one_pos,ha'⟩,by simp⟩ hamp
    refine ⟨W,i,hi,hri.symm.subset hr,Open.factorial (Y := W) e.hom hq,fun P => ?_⟩
    change Order.coheight ((i ≫ a.f) P.val) = 1
    rw [hsq,Scheme.Hom.comp_apply,coheight_eq_of_isOpenImmersion j]
    exact hs P
  have hf : QFactorial Y := factorial_local Y (by
    intro y
    obtain ⟨W,i,hi,hr,hf,_⟩ := hloc y
    exact ⟨W,i,hi,hr,hf⟩)
  apply invertScale hm
  refine ⟨Y,a,G,hy,hf,?_,hp,0,fun _ => 1,fun _ => G,fun _ => ⟨one_pos,ha⟩,by simp⟩
  intro Q
  obtain ⟨W,i,hi,hr,_,hs⟩ := hloc Q.val
  obtain ⟨P,rfl⟩ := Open.prime_of_image i _ hr
  exact hs P

theorem global_model (hx : IsNormal X.S) {D : Divisor X} (hd : IntegralDiv D) (h : Local D) :
    Model D := by
  obtain ⟨L,hL,_,hl⟩ := effective_bound hx D
  have hd' : IntegralDiv (D-L) := by
    intro P
    obtain ⟨a,ha⟩ := hd P
    obtain ⟨b,hb⟩ := Comparison.integralOfCartier hL P
    exact ⟨a-b,by rw [Finsupp.sub_apply,ha,hb,Int.cast_sub]⟩
  have hneg := negative_model hx _ hd' (sub_nonpos.mpr hl) (shifted_local hd hL h)
  have hL' : Cartier (-L) := by simpa using Comparison.cartierInt hL (-1)
  simpa using shift hx hd' hL' hneg

end BCHM.Session3.Glue
end

/-! Local flip data in terms of the ample models of one integral divisor
on the target. All maps to the target have the prescribed generic map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
namespace BCHM.Session3.Glue
open Graphs
variable {k : Type u} [Field k] {X Y W T U : Variety k}

theorem model_of_flip (a : Modification X W) (hx : IsNormal X.S)
    {m : ℕ} (hm : 0 < m) {K B : Divisor X} {D : Divisor W}
    (hp : PushesTo a (m • (K+B)) D) (h : FlipExists a K B) : Model D := by
  obtain ⟨φ,b,G,hb,hs,hc,hq,ht,ha⟩ := h
  refine ⟨φ.Y,b,m • G,φ.normal,hq,hs,?_,?_⟩
  · intro P Q hQ
    obtain ⟨E,he,_⟩ := φ.b.primeOver φ.normal Q
    let F : Prime X := ⟨_,φ.noExtraction E (by rw [he]; exact Q.property)⟩
    have he' : a.f F.val = P.val := by
      change (φ.a.f ≫ a.f) E.val = _
      rw [φ.overBase,← hb,Scheme.Hom.comp_apply,he,hQ]
    rw [← hp P F he',Finsupp.nsmul_apply,Finsupp.nsmul_apply,ht E F Q rfl he]
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact scale ha (Nat.cast_pos.mpr hm)

theorem flip_of_model (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {K B : Divisor X} {D : Divisor W} (hp : PushesTo a (K+B) D) (h : Model D) :
    FlipExists a K B := by
  obtain ⟨Y,b,G,hy,hq,hs,hg,ha⟩ := h
  obtain ⟨T,c,d,ht,he⟩ := commonModel hw a b
  have hne (E : Prime T) (h : Order.coheight (d.f E.val) = 1) : Order.coheight (c.f E.val) = 1 := by
    apply Resolution.coheight_one a hw
    change Order.coheight ((c.f ≫ a.f) E.val) = 1
    rw [he]
    exact hs ⟨_,h⟩
  let φ : BirationalContraction a.f := ⟨Y,hy,b.f,b.projective,T,ht,c,d,he,hne⟩
  refine ⟨φ,b,G,rfl,hs,Models.contractionOfModification b hw,hq,?_,ha⟩
  intro E P Q hP hQ
  let R : Prime W := ⟨_,hs Q⟩
  have he' : a.f P.val = R.val := by
    change c.f E.val = P.val at hP
    change d.f E.val = Q.val at hQ
    change a.f P.val = b.f Q.val
    rw [← hP,← hQ]
    exact congrArg (fun g : T.S ⟶ W.S => g E.val) he
  exact (hg R Q rfl).trans (hp R P he').symm

theorem normal (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hx : IsNormal X.S) : IsNormal Y.S := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro y
  let e := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
  have : IsDomain (Y.S.presheaf.stalk y) := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩

theorem restrict_push (a : Modification X W) (b : Modification Y T)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ a.f = b.f ≫ j) {K B : Divisor X} {L G : Divisor Y}
    {D : Divisor W} {m : ℕ} (hp : PushesTo a (m • (K+B)) D)
    (hK : ProperRestriction i K L) (hB : ProperRestriction i B G) :
    PushesTo b (m • (L+G)) (Open.divisor j D) := by
  have hl : m • (L+G) = Open.divisor i (m • (K+B)) := by
    ext P
    simp only [Finsupp.nsmul_apply,Finsupp.add_apply,Open.coeff,
      ((Open.proper i).mp hK).2,((Open.proper i).mp hB).2]
  rw [hl]
  exact pushes a b i j he hp

theorem local_of_flips (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {K B : Divisor X} {D : Divisor W} {m : ℕ} (hm : 0 < m)
    (hp : PushesTo a (m • (K+B)) D) (q : U.S ⟶ W.S) [IsOpenImmersion q]
    (hq : q ≫ W.toSpec = U.toSpec) (h : ∀ u : U.S, ¬ FailsAt a K B (q u)) :
    Local (Open.divisor q D) := by
  intro u
  have hh := h u
  unfold FailsAt at hh
  push Not at hh
  obtain ⟨A,hu,Y,T,i,j,b,L,G,hi,hj,hi',hj',he,_,hr,hK,hB,hf⟩ := hh
  have hmodel := model_of_flip b (normal i hx) hm (restrict_push a b i j he hp hK hB) hf
  obtain ⟨t,ht⟩ := hr.ge hu
  have ht' : t ∈ j ⁻¹ᵁ q.opensRange := ⟨u,ht.symm⟩
  obtain ⟨V,hv,htV,hsub⟩ := exists_isAffineOpen_mem_and_subset ht'
  let Z := Open.openPart T V ⟨t,htV⟩
  let v : Z.S ⟶ T.S := V.ι
  have : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion V.ι)
  have hr' : Set.range (v ≫ j) ⊆ Set.range q := by
    rintro _ ⟨z,rfl⟩; exact hsub z.property
  let r := IsOpenImmersion.lift q (v ≫ j) hr'
  have er : r ≫ q = v ≫ j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion r := by unfold r; infer_instance
  have he' : r ≫ U.toSpec = Z.toSpec := by
    rw [← hq,← Category.assoc,er,Category.assoc,hj']
  have hmem : u ∈ Set.range r := by
    refine ⟨⟨t,htV⟩,q.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun g : Z.S ⟶ W.S => g ⟨t,htV⟩) er).trans ht
  refine ⟨Z,r,inferInstance,he',hmem,hv,normal r (normal q hw),?_⟩
  have e : Open.divisor r (Open.divisor q D) = Open.divisor v (Open.divisor j D) := by
    ext P
    exact congrArg D (Subtype.ext (congrArg (fun g : Z.S ⟶ W.S => g P.val) er))
  rw [e]
  exact restrict_model v rfl hmodel

theorem integral_push (a : Modification X W) (K : Divisor X) (S : Prime X) (B : Divisor X)
    (h : NegativeFloor a K S B) :
    ∃ (m : ℕ) (D : Divisor W), 0 < m ∧ IntegralDiv D ∧ PushesTo a (m • (K+(S.divisor+B))) D := by
  obtain ⟨_,hp,hb,_,_,_,hc,_,_,ha⟩ := h
  obtain ⟨n,_,ω,_,he⟩ := hp.1.2.1.2.1
  have hr : RationalDiv (-(K+S.divisor+B)) := by
    intro P
    obtain ⟨r,hr⟩ := hb P
    obtain ⟨z,hz,_⟩ := he P
    refine ⟨-((z : ℚ) + (if S = P then 1 else 0) + r),?_⟩
    simp [Prime.divisor,Finsupp.single_apply,hz,hr,apply_ite]
  obtain ⟨m,hm,hm'⟩ := Session5.ampleMultiple hr ha
  have hD : Cartier (m • (K+(S.divisor+B))) := by
    simpa only [neg_one_smul,smul_neg,neg_neg,add_assoc] using Comparison.cartierInt hm'.1 (-1)
  obtain ⟨D,hd,hp⟩ := Resolution.push_integral a hc.2.1 _ hD
  exact ⟨m,D,hm,hd,hp⟩

theorem on_open [IsAlgClosed k] (a : Modification X W) (K : Divisor X) (S : Prime X)
    (B : Divisor X) (h : NegativeFloor a K S B)
    (O : W.S.Opens) (ho : (O : Set W.S).Nonempty)
    (hgood : ∀ x ∈ O, ¬ FailsAt a K (S.divisor+B) x) : FlipOn a K (S.divisor+B) O := by
  obtain ⟨m,D,hm,hd,hp⟩ := integral_push a K S B h
  have hx := h.2.1.1.2.1.1
  have hw := h.2.2.2.2.2.2.1.2.1
  let T := Open.openPart W O ho
  let j : T.S ⟶ W.S := O.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion O.ι)
  have hl := local_of_flips a hx hw hm hp j rfl (fun u => hgood _ u.property)
  have ht := normal j hw
  have hm' := global_model ht (fun P => hd (Open.prime j P)) hl
  obtain ⟨Y,b,i,hi,hi',hy,he,hr⟩ := base_open a hx j rfl
  have hf := h.1
  have hK := (Open.proper i (G := Open.divisor i K)).mpr ⟨realCartierOfFactorial hf K,fun _ => rfl⟩
  have hB := (Open.proper i (G := Open.divisor i (S.divisor+B))).mpr
    ⟨realCartierOfFactorial hf (S.divisor+B),fun _ => rfl⟩
  refine ⟨Y,T,i,j,b,_,_,hi,inferInstance,hi',rfl,he,?_,O.range_ι,hK,hB,?_⟩
  · exact hr.trans (congrArg (Set.preimage a.f) O.range_ι)
  · have hp' := restrict_push a b i j he hp hK hB
    let H := (m : ℝ)⁻¹ • Open.divisor j D
    have hmodel : Model H := scaleModel hm' (inv_pos.mpr (Nat.cast_pos.mpr hm))
    refine flip_of_model b hy ht ?_ hmodel
    intro P Q hQ
    unfold H
    rw [Finsupp.smul_apply,smul_eq_mul,← hp' P Q hQ,
      Finsupp.nsmul_apply,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

end BCHM.Session3.Glue
end
