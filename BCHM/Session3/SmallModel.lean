module
public import BCHM.Divisors
import BCHM.Session2.ResolutionChart
public import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BCHM.Session5.Residues
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
public import BCHM.Session3.ModelGeneration
universe u


/-! The ample polarization on the normalization of the blowup of an ideal.
We describe it by the minima of the orders of the elements of the ideal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Blowup
open Resolution
variable {k : Type u} [Field k] {X T Y : Variety k}

def image (f : Modification T X) : Γ(X.S,⊤) →+* T.F :=
  f.pull.toRingHom.comp (X.S.germToFunctionField ⊤).hom

theorem image_inj (f : Modification T X) : Function.Injective (image f) :=
  f.pull.injective.comp (X.S.germToFunctionField_injective ⊤)

theorem image_ne (f : Modification T X) {s : Γ(X.S,⊤)} (hs : s ≠ 0) : image f s ≠ 0 :=
  (map_ne_zero_iff _ (image_inj f)).mpr hs

theorem image_stalk (f : Modification T X) (x : T.S) (s : Γ(X.S,⊤)) :
    algebraMap (T.S.presheaf.stalk x) T.S.functionField
      (f.f.stalkMap x (X.S.presheaf.germ ⊤ (f.f x) trivial s)) = image f s := by
  rw [f.pull_stalk]
  exact congrArg f.pull (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (f.f x)) s)

structure Cover (f : Modification T X) (J : Ideal Γ(X.S,⊤)) where
  t : T.S → Γ(X.S,⊤)
  mem : ∀ x, t x ∈ J
  ne : ∀ x, t x ≠ 0
  V : T.S → T.S.Opens
  affine : ∀ x, IsAffineOpen (V x)
  contains : ∀ x, x ∈ V x
  ratio : ∀ (x z : T.S), z ∈ V x → ∀ s ∈ J, ∃ u : T.S.presheaf.stalk z,
    image f s = image f (t x) * algebraMap _ T.S.functionField u ∧
    (IsUnit u → ∀ y, s = t y → z ∈ V y)

theorem exists_cover [IsAffine X.S] (J : Ideal Γ(X.S,⊤)) (hne : J ≠ ⊥) :
    ∃ (T : Variety k) (f : Modification T X), Nonempty (Cover f J) := by
  let I : X.S.IdealSheafData := Scheme.IdealSheafData.ofIdealTop J
  let U : X.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have hI : I.ideal U = J := by simp [I,U]
  have hn : I ≠ ⊥ := by
    intro hh
    apply hne
    rw [← hI,hh]
    rfl
  have := isIntegral_blowUp I hn
  have hp := projective_blowUp (X := X) I
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  let T : Variety k := ⟨blowUp I, blowUpToBase I ≫ X.toSpec, quasiProjective_comp (X := X) _ hp⟩
  obtain ⟨f,hf⟩ := modification_of_birational (T := T) (X := X) (blowUpToBase I)
    ⟨hp,rfl⟩ (isBirational_blowUpToBase I hn)
  choose t V ht hv ha _ het using fun x : T.S =>
    Chart.opens I f.f (Iso.refl _) ((Category.id_comp _).trans hf.symm) U x trivial
  let r (x : T.S) := Chart.atPoint f.f U x trivial
  have hr (x : T.S) (a : Γ(X.S,⊤)) :
      algebraMap (T.S.presheaf.stalk x) T.S.functionField (r x a) = image f a :=
    image_stalk f x a
  have hne' (y z : T.S) : r z (t y).val ≠ 0 := by
    intro h
    exact image_ne f (ht y) ((hr z _).symm.trans (by rw [h,map_zero]))
  refine ⟨T,f,⟨⟨fun x => (t x).val,fun x => hI ▸ (t x).property,ht,V,ha,hv,?_⟩⟩⟩
  intro x z hz s hs
  have he := (het x z trivial (hne' x z)).mp hz
  have hm : r z s ∈ Ideal.span {r z (t x).val} := by
    rw [← he]
    exact Ideal.mem_map_of_mem _ (hI.symm ▸ hs)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨b,?_,fun hu y hy => (het y z trivial (hne' y z)).mpr ?_⟩
  · rw [← hr z, hb,map_mul,hr]
  · rw [← hy,hb,Ideal.span_singleton_mul_right_unit hu]
    exact he

theorem Cover.pull {f : Modification T X} {J : Ideal Γ(X.S,⊤)} (h : Cover f J)
    (b : Modification Y T) [AlgebraicGeometry.IsFinite b.f] :
    Nonempty (Cover (compose f b) J) := by
  refine ⟨⟨fun x => h.t (b.f x),fun x => h.mem _,fun x => h.ne _,
    fun x => b.f ⁻¹ᵁ h.V (b.f x),fun x => (h.affine _).preimage b.f,fun x => h.contains _,?_⟩⟩
  intro x z hz s hs
  obtain ⟨u,hu,hh⟩ := h.ratio _ _ hz s hs
  refine ⟨b.f.stalkMap z u,?_,fun hv y hy => hh ((isUnit_map_iff (b.f.stalkMap z).hom u).mp hv)
    (b.f y) hy⟩
  have hi (s : Γ(X.S,⊤)) : image (compose f b) s = b.pull (image f s) := rfl
  rw [hi,hi,hu,map_mul,b.pull_stalk]

theorem Cover.minimal {f : Modification Y X} {J : Ideal Γ(X.S,⊤)} (h : Cover f J)
    (x : Y.S) (P : Prime Y) (hx : P.val ∈ h.V x) {s : Γ(X.S,⊤)} (hs : s ∈ J) (hs0 : s ≠ 0) :
    ord P (image f (h.t x)) ≤ ord P (image f s) := by
  obtain ⟨u,hu,_⟩ := h.ratio x P.val hx s hs
  have hn : u ≠ 0 := fun hh => image_ne f hs0 (by rw [hu,hh,map_zero,mul_zero])
  rw [hu,ord,ord,Scheme.ord_mul (image_ne f (h.ne _)) (Scheme.algebraMap_functionField_ne_zero hn)]
  exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hn)

theorem Cover.orders {f : Modification Y X} {J : Ideal Γ(X.S,⊤)} (h : Cover f J) :
    ∃ H : Divisor Y, ∀ x : Y.S, ∀ P : Prime Y, P.val ∈ h.V x →
      H P = -(ord P (image f (h.t x)) : ℝ) := by
  let g (P : Prime Y) := -(ord P (image f (h.t P.val)) : ℝ)
  have he (x : Y.S) (P : Prime Y) (hp : P.val ∈ h.V x) :
      g P = -(ord P (image f (h.t x)) : ℝ) := by
    have hh := le_antisymm
      (h.minimal P.val P (h.contains _) (h.mem x) (h.ne x))
      (h.minimal x P hp (h.mem P.val) (h.ne P.val))
    simp only [g,hh]
  have := Y.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (h.V x : Set Y.S))
    (fun x => (h.V x).isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x,h.contains x⟩
  have hfin : (Function.support g).Finite := by
    apply (s.finite_toSet.biUnion fun x _ => finiteOrderSupport (image f (h.t x))).subset
    intro P hp
    obtain ⟨x,hx,hP⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ P.val))
    exact Set.mem_iUnion₂.mpr ⟨x,hx,fun hz => hp ((he x P hP).trans (by simp [hz]))⟩
  exact ⟨Finsupp.ofSupportFinite g hfin,he⟩

/-- Twisting the minimum by a common denominator still gives precisely the
standard generation opens. -/
theorem Cover.ample [IsAffine X.S] {f : Modification Y X} {J : Ideal Γ(X.S,⊤)}
    (h : Cover f J) (hy : IsNormal Y.S) {c : Y.F} (hc : c ≠ 0) :
    ∃ H : Divisor Y, AmpleCartier f.f H ∧
      (∀ P : Prime Y, ∀ s ∈ J, s ≠ 0 → 0 ≤ (ord P (image f s / c) : ℝ) + H P) ∧
      ∀ P : Prime Y, ∃ s ∈ J, s ≠ 0 ∧ (ord P (image f s / c) : ℝ) + H P = 0 := by
  obtain ⟨G,hG⟩ := h.orders
  obtain ⟨A,ha,_⟩ := principalExists c hc
  let H := G+A
  let w (s : Γ(X.S,⊤)) := image f s / c
  have hw (x : Y.S) : w (h.t x) ≠ 0 := div_ne_zero (image_ne _ (h.ne _)) hc
  have he (x : Y.S) (P : Prime Y) (hp : P.val ∈ h.V x) {s : Γ(X.S,⊤)} (hs : s ≠ 0) :
      (ord P (w s) : ℝ) + H P =
        (ord P (image f s) : ℝ) - (ord P (image f (h.t x)) : ℝ) := by
    simp only [H,w,Finsupp.add_apply,hG _ _ hp,ha.2,ord,Scheme.ord_div _ (image_ne f hs) hc,
      Int.cast_sub]
    ring
  have heq (x : Y.S) (P : Prime Y) (hp : P.val ∈ h.V x) :
      (ord P (w (h.t x)) : ℝ) + H P = 0 := by rw [he x P hp (h.ne _),sub_self]
  have hmin (P : Prime Y) (s) (hs : s ∈ J) (hn : s ≠ 0) : 0 ≤ (ord P (w s) : ℝ) + H P := by
    rw [he P.val P (h.contains _) hn]
    exact sub_nonneg.mpr (Int.cast_le.mpr (h.minimal _ _ (h.contains _) hs hn))
  refine ⟨H,⟨?_,?_⟩,hmin,fun P => ⟨h.t P.val,h.mem _,h.ne _,heq _ P (h.contains _)⟩⟩
  · intro x
    refine ⟨h.V x,(w (h.t x))⁻¹,h.contains _,inv_ne_zero (hw _),fun P hp => ?_⟩
    have hz := heq x P hp
    simp only [ord,Scheme.ord_inv,Int.cast_neg] at hz ⊢
    exact eq_neg_of_add_eq_zero_right hz
  · intro U x hx
    have : IsAffine (h.V x).toScheme := h.affine x
    refine ⟨1,w (h.t x),h.V x ⊓ f.f ⁻¹ᵁ U.1,one_pos,?_,⟨h.contains _,hx⟩,
      affine_inter_chart (W := h.V x) (f := f.f) inferInstance U,fun y => ?_⟩
    · apply (unroundedSectionTest _ _ _ _ (hw _)).mpr
      exact fun P _ => by simpa using hmin P _ (h.mem x) (h.ne x)
    constructor
    · rintro ⟨hy,hu⟩
      exact ⟨hu,hw _,h.V x,hy,fun P hp => by simpa using heq x P hp⟩
    · rintro ⟨hu,_,V,hv,hz⟩
      refine ⟨?_,hu⟩
      obtain ⟨u,hu',hmem⟩ := h.ratio y y (h.contains _) _ (h.mem x)
      apply hmem _ x rfl
      obtain ⟨v,hv',he'⟩ := ChartDivisor.germ_unit_of_order_zero hy
        (show y ∈ V ⊓ h.V y from ⟨hv,h.contains y⟩) (image f (h.t x) / image f (h.t y))
        (div_ne_zero (image_ne _ (h.ne _)) (image_ne _ (h.ne _))) (by
          intro P hp
          have hh : (ord P (w (h.t x)) : ℝ) + H P = 0 := by simpa using hz P hp.1
          rw [he y P hp.2 (h.ne _)] at hh
          rw [ord,Scheme.ord_div _ (image_ne _ (h.ne _)) (image_ne _ (h.ne _))]
          exact sub_eq_zero.mpr (Int.cast_injective (α := ℝ) (sub_eq_zero.mp hh)))
      have hvu : v = u := by
        apply IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField
        rw [he',hu',mul_div_cancel_left₀ _ (image_ne f (h.ne y))]
      exact hvu ▸ hv'

theorem normalized [IsAffine X.S] (J : Ideal Γ(X.S,⊤)) (hne : J ≠ ⊥) {c : X.F} (hc : c ≠ 0) :
    ∃ (Y : Variety k) (f : Modification Y X) (H : Divisor Y), IsNormal Y.S ∧ AmpleCartier f.f H ∧
      (∀ P : Prime Y, ∀ s ∈ J, s ≠ 0 →
        0 ≤ (ord P (f.pull (X.S.germToFunctionField ⊤ s / c)) : ℝ) + H P) ∧
      ∀ P : Prime Y, ∃ s ∈ J, s ≠ 0 ∧
        (ord P (f.pull (X.S.germToFunctionField ⊤ s / c)) : ℝ) + H P = 0 := by
  obtain ⟨T,g,⟨h⟩⟩ := exists_cover (X := X) J hne
  obtain ⟨Y,b,hy,hb⟩ := normalization T
  obtain ⟨h'⟩ := h.pull b
  let f := compose g b
  obtain ⟨H,ha,hmin,he⟩ := h'.ample hy ((map_ne_zero_iff _ f.pull.injective).mpr hc)
  refine ⟨Y,f,H,hy,ha,?_,fun P => ?_⟩
  · intro P s hs h0
    rw [map_div₀]
    exact hmin P s hs h0
  obtain ⟨s,hs,h0,hp⟩ := he P
  exact ⟨s,hs,h0,by rw [map_div₀]; exact hp⟩

end BCHM.Session3.Blowup
end


/-! Exact prescribed orders on affine opens and the absence of
exceptional divisors on an ample model representing the sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Models
variable {k : Type u} [Field k] {X Y : Variety k}

theorem prime_eq {P Q : Prime X} (h : Q.val ⤳ P.val) : P = Q := by
  have he : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr h
  by_contra hn
  have hlt : P.val < Q.val :=
    ⟨he,fun hge => hn (Subtype.ext ((Scheme.le_iff_specializes.mp hge).antisymm h).eq)⟩
  have hgt := Order.coheight_strictAnti hlt (by simp [Q.property])
  simp [P.property,Q.property] at hgt

/-- Multiply a rational function by a sufficiently high power of a
regular function which is a unit at the distinguished point. -/
theorem clear_away (hx : IsNormal X.S) (V : X.S.Opens) (hv : IsAffineOpen V)
    (x : X.S) (hxV : x ∈ V) (D : Divisor X) (g : X.F) (hg : g ≠ 0)
    (h : ∀ P : Prime X, P.val ⤳ x → 0 ≤ (ord P g : ℝ) + D P) :
    ∃ u : X.F, u ≠ 0 ∧ (∀ P : Prime X, P.val ∈ V → 0 ≤ (ord P u : ℝ) + D P) ∧
      ∀ P : Prime X, P.val ⤳ x → ord P u = ord P g := by
  let b (P : Prime X) := (ord P g : ℝ) + D P
  let A := {P : Prime X | b P < 0}
  have hfin : A.Finite := by
    apply ((finiteOrderSupport g).union D.support.finite_toSet).subset
    intro P hp
    by_contra hn
    have hn1 : ord P g = 0 := by_contra fun hh => hn (.inl hh)
    have hn2 : D P = 0 := by_contra fun hh => hn (.inr (Finsupp.mem_support_iff.mpr hh))
    exact (show b P < 0 from hp).not_ge (by simp [b,hn1,hn2])
  let O : X.S.Opens := ⟨(⋃ P ∈ A, P.locus)ᶜ,
    (hfin.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl⟩
  have ho : x ∈ O := by
    intro hh
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hh
    exact (show b P < 0 from hP).not_ge (h P (specializes_iff_mem_closure.mpr hx))
  obtain ⟨t,ht,hxt⟩ := hv.exists_basicOpen_le (V := O) ⟨x,ho⟩ hxV
  have : Nonempty V := ⟨⟨x,hxV⟩⟩
  have ht0 : t ≠ 0 := fun e => by simp [e] at hxt
  let r := X.S.germToFunctionField V t
  have hr : r ≠ 0 := (map_ne_zero_iff _ (X.S.germToFunctionField_injective V)).mpr ht0
  obtain ⟨B,hB⟩ := (hfin.image (fun P => -b P)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge B
  refine ⟨r^n*g,mul_ne_zero (pow_ne_zero n hr) hg,fun P hp => ?_,fun P hp => ?_⟩
  · rw [ord,Scheme.ord_mul (pow_ne_zero n hr) hg,Scheme.ord_pow,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,add_assoc]
    change 0 ≤ (n : ℝ) * (ord P r : ℝ) + b P
    by_cases hneg : b P < 0
    · have := primeStalkDVR hx P
      have h1 : 1 ≤ ord P r :=
        (Scheme.one_le_ord_iff_notMem_basicOpen (U := V) ⟨P.val,hp⟩ ht0).mpr
          (fun hh => ht hh (Set.mem_iUnion₂.mpr ⟨P,hneg,subset_closure (Set.mem_singleton _)⟩))
      have hn' : -b P ≤ (n : ℝ) := (hB (Set.mem_image_of_mem _ hneg)).trans hn
      have h1' : (1 : ℝ) ≤ (ord P r : ℝ) := by exact_mod_cast h1
      linarith only [hn',mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg (α := ℝ) n)]
    have hr' : 0 ≤ ord P r := Scheme.ord_algebraMap_section_nonneg (U := V) ⟨P.val,hp⟩ ht0
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hr')) (le_of_not_gt hneg)
  · have h0 : ord P r = 0 := Scheme.ord_eq_zero_of_mem_basicOpen (U := V)
      ⟨P.val,hp.mem_open V.isOpen hxV⟩ (hp.mem_open (X.S.basicOpen t).isOpen hxt)
    rw [ord,Scheme.ord_mul (pow_ne_zero n hr) hg,Scheme.ord_pow,
      show X.S.ord r P.val = 0 from h0,mul_zero,zero_add]
    rfl

theorem nonzero_global [IsAffine X.S] (hx : IsNormal X.S) (D : Divisor X) :
    ∃ u : X.F, u ≠ 0 ∧ ∀ P : Prime X, 0 ≤ (ord P u : ℝ) + D P := by
  obtain ⟨u,hu,h,_⟩ := clear_away hx ⊤ (isAffineOpen_top _) (genericPoint X.S)
    trivial D 1 one_ne_zero (fun P hp => by
      have he := (hp.antisymm (genericPoint_specializes _)).eq
      have hz := P.property
      rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hz
      exact (zero_ne_one hz).elim)
  exact ⟨u,hu,fun P => h P trivial⟩

theorem exact_order (hx : IsNormal X.S) (V : X.S.Opens) (hv : IsAffineOpen V)
    (P : Prime X) (hp : P.val ∈ V) (D : Divisor X) (z : ℤ) (hz : D P = (z : ℝ)) :
    ∃ u : X.F, u ≠ 0 ∧ (∀ Q : Prime X, Q.val ∈ V → 0 ≤ (ord Q u : ℝ) + D Q) ∧
      (ord P u : ℝ) + D P = 0 := by
  have := primeStalkDVR hx P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let g := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField t ^ (-z)
  have hg : g ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)
  have h0 : ord P g = -z := Scheme.ord_zpow_algebraMap_irreducible ht _
  obtain ⟨u,hu,h,he⟩ := clear_away hx V hv P.val hp D g hg (fun Q hq => by
    rw [← prime_eq hq,hz,h0]; simp)
  exact ⟨u,hu,h,by rw [he P (specializes_refl _),hz,h0]; simp⟩

/-- An exceptional prime would supply a section with a simple pole on a
generating chart. Multiplication by a high power of the defining section
clears the other poles, contradicting the assumed extension property. -/
theorem no_exceptional [IsAffine X.S] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (D : Divisor X) (H : Divisor Y)
    (ha : AmpleCartier a.f H) (hpush : PushesTo a H D)
    (hsec : ∀ m s, IsSection D ⊤ m s → IsSection H ⊤ m (a.pull s)) :
    Small a := by
  intro E
  by_contra hexc
  obtain ⟨n,t,V,_,ht,hev,hv,hgen⟩ := ha.2 ⟨⊤,isAffineOpen_top _⟩ E.val trivial
  obtain ⟨_,ht0,W,hew,hw⟩ := (hgen E.val).mp hev
  let α (P : Prime Y) := (ord P t : ℝ) + n * H P
  have hα (P : Prime Y) : 0 ≤ α P := (unroundedSectionTest _ _ _ _ ht0).mp ht P trivial
  have hαE : α E = 0 := hw E hew
  have hmem (P : Prime Y) (hp : α P = 0) : P.val ∈ V := by
    obtain ⟨O,ho,_,hO⟩ := equation_of_generization (-(n • H)) P.val ht0 (by
      intro Q hq
      rw [← prime_eq hq,Finsupp.neg_apply,Finsupp.nsmul_apply,nsmul_eq_mul]
      exact (eq_neg_of_add_eq_zero_left hp).symm)
    refine (hgen P.val).mpr ⟨trivial,ht0,O,ho,fun Q hq => ?_⟩
    rw [← hO Q hq,Finsupp.neg_apply,Finsupp.nsmul_apply,nsmul_eq_mul,neg_add_cancel]
  obtain ⟨u,hu,hgood,hpole⟩ := exact_order hy V hv E hev E.divisor 1 (by simp [Prime.divisor])
  obtain ⟨b,hb⟩ := ((finiteOrderSupport u).image (fun P => -(ord P u : ℝ) / α P)).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_ge b
  have hbound (P : Prime Y) (hp : P ≠ E) : 0 ≤ (ord P u : ℝ) + m * α P := by
    by_cases hn : 0 ≤ (ord P u : ℝ)
    · exact add_nonneg hn (mul_nonneg (Nat.cast_nonneg _) (hα _))
    have hpos : 0 < α P := lt_of_le_of_ne (hα P) (fun hh => hn (by
      simpa [Prime.divisor,Finsupp.single_apply,hp,Ne.symm hp] using hgood P (hmem P hh.symm)))
    have hne : ord P u ≠ 0 := fun hz => hn (by simp [hz])
    have hle : -(ord P u : ℝ) / α P ≤ (m : ℝ) :=
      (hb (Set.mem_image_of_mem _ (show P ∈ Function.support (fun Q => ord Q u) from hne))).trans hm
    exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ hpos).mp hle)
  let s := a.pull.symm (t^m * u)
  have hs : a.pull s = t^m * u := a.pull.apply_symm_apply _
  have hs0 : a.pull s ≠ 0 := hs.symm ▸ mul_ne_zero (pow_ne_zero _ ht0) hu
  have heq (P : Prime Y) : (ord P (a.pull s) : ℝ) + ((m*n : ℕ) : ℝ) * H P =
      (ord P u : ℝ) + m * α P := by
    rw [hs,ord,Scheme.ord_mul (pow_ne_zero _ ht0) hu,Scheme.ord_pow]
    simp only [α,ord,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    ring
  have hreg : IsSection D ⊤ (m*n) s := by
    apply (unroundedSectionTest _ _ _ _ ((map_ne_zero_iff _ a.pull.injective).mp hs0)).mpr
    intro P _
    obtain ⟨Q,hq,_⟩ := a.primeOver hx P
    rw [← a.ord_pull hx hy Q P hq,← hpush P Q hq,heq]
    exact hbound Q (fun hh => hexc (by rw [← hh,hq,P.property]))
  have hh := (unroundedSectionTest _ _ _ _ hs0).mp (hsec _ _ hreg) E trivial
  rw [heq,hαE,mul_zero,add_zero] at hh
  simp [Prime.divisor] at hpole
  linarith

end BCHM.Session3.Models
end


/-! Transfer section inequalities from one common multiple of the degrees
of generators. This avoids a generation-in-degree-one assumption. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
namespace BCHM.Session3.Models
variable {k : Type u} [Field k] {X Y : Variety k}

def sectionIdeal (hx : IsNormal X.S) (D : Divisor X) (N : ℕ) (c : X.F) :
    Ideal Γ(X.S,⊤) where
  carrier := {s | IsSection D ⊤ N (X.S.germToFunctionField ⊤ s / c)}
  zero_mem' := .inl (by rw [map_zero,zero_div])
  add_mem' := by
    intro f g hf hg
    change IsSection D ⊤ N (X.S.germToFunctionField ⊤ (f+g) / c)
    rw [map_add,add_div]
    exact Residues.addSections hx hf hg
  smul_mem' := by
    intro a s hs
    change IsSection D ⊤ N (X.S.germToFunctionField ⊤ (a*s) / c)
    rw [map_mul,mul_div_assoc]
    simpa only [zero_add] using sectionMul D ⊤ 0 N _ _ (Residues.scalarSection a) hs

theorem zero_pull (hx : IsNormal X.S) (a : Modification Y X) (D : Divisor X)
    (H : Divisor Y) (s : X.F) (hs : IsSection D ⊤ 0 s) :
    IsSection H ⊤ 0 (a.pull s) := by
  by_cases h0 : s = 0
  · exact .inl (by rw [h0,map_zero])
  obtain ⟨t,ht,_⟩ := regularInCodimensionOne hx ⊤ s fun P hp => by
    simpa using hs.resolve_left h0 P hp
  have h : Y.S.germToFunctionField ⊤ (a.f.appTop t) = a.pull s := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y.S)
    rw [← ht,← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (a.f y)),
      ← a.pull_stalk,a.f.germ_stalkMap_apply]
    exact (Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) (f := a.f.appTop t)).symm
  rw [← h]
  exact Residues.scalarSection _

def pulls (D : Divisor X) (N : ℕ) (a : Modification Y X) (H : Divisor Y) : Prop :=
  ∀ t : X.F, IsSection D ⊤ N t → IsSection H ⊤ 1 (a.pull t)

theorem degree_test (D : Divisor X) (N : ℕ) (a : Modification Y X) (H : Divisor Y)
    (h : pulls D N a H) (hN : 0 < N) (i : ℕ) (hi : i ∣ N) (s : X.F)
    (hs : IsSection D ⊤ i s) :
    IsSection ((N : ℝ)⁻¹ • H) ⊤ i (a.pull s) := by
  by_cases h0 : s = 0
  · exact .inl (by rw [h0,map_zero])
  obtain ⟨l,hl⟩ := hi
  have hpos : 0 < (l : ℝ) := by
    have hne : l ≠ 0 := fun hz => hN.ne' (by rw [hl,hz,mul_zero])
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hp : IsSection D ⊤ N (s^l) := by
    apply (BCHM.unroundedSectionTest _ _ _ _ (pow_ne_zero l h0)).mpr
    intro P hP
    have h' := (BCHM.unroundedSectionTest _ _ _ _ h0).mp hs P hP
    rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,hl,Nat.cast_mul]
    unfold ord at h'
    nlinarith only [mul_nonneg hpos.le h']
  have ha := (map_ne_zero_iff _ a.pull.injective).mpr h0
  have hh := h _ hp
  rw [map_pow] at hh
  apply (BCHM.unroundedSectionTest _ _ _ _ ha).mpr
  intro P hP
  have hz := (BCHM.unroundedSectionTest _ _ _ _ (pow_ne_zero l ha)).mp hh P hP
  rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_one,one_mul] at hz
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [Finsupp.smul_apply,smul_eq_mul,mul_add,← mul_assoc (l : ℝ),mul_comm (l : ℝ) (i : ℝ),
    ← Nat.cast_mul,← hl,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),one_mul]
  exact hz

/-- Every local section inequality on the normalized blowup is forced
by the inequalities in one degree N. -/
theorem transfer_all [IsAffine X.S] (hx : IsNormal X.S) (D : Divisor X)
    (hfg : FinitelyGeneratedOver (X := X) (U := X) (𝟙 X.S) D) :
    ∃ N : ℕ, 0 < N ∧ ∀ (Y : Variety k) (a : Modification Y X)
      (_ : IsNormal Y.S) (H : Divisor Y), pulls D N a H →
      ∀ n s, IsSection D ⊤ n s → IsSection ((N : ℝ)⁻¹ • H) ⊤ n (a.pull s) := by
  let U : X.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have : Nonempty (𝟙 X.S ⁻¹ᵁ U.val) := ⟨⟨genericPoint X.S,trivial⟩⟩
  obtain ⟨G,hG,hsec,hgen⟩ := hfg U
  let d := hG.toFinset.sup Polynomial.natDegree
  let N := Nat.factorial d
  have hN := Nat.factorial_pos d
  refine ⟨N,hN,fun Y a hy H h n s hs => ?_⟩
  let B := (N : ℝ)⁻¹ • H
  let f := Polynomial.mapRingHom a.pull.toRingHom
  let T := (Residues.sections hy a.f B ⊤).comap f
  have hT (q : Polynomial X.F) : q ∈ T ↔ ∀ i, IsSection B ⊤ i (a.pull (q.coeff i)) := by
    change (∀ i, IsSection B ⊤ i ((Polynomial.map a.pull.toRingHom q).coeff i)) ↔ _
    simp only [Polynomial.coeff_map]
    rfl
  have hmono : Polynomial.monomial n s ∈ SectionAlgebra (X := X) (U := X) (𝟙 X.S) D U.val :=
    Residues.monoMem hs
  rw [hgen] at hmono
  suffices hmem : Polynomial.monomial n s ∈ T by simpa using (hT _).mp hmem n
  let scalars : Set (Polynomial X.F) := Set.range fun t : Γ(X.S, U.val) =>
    Polynomial.C (X.S.germToFunctionField (𝟙 X.S ⁻¹ᵁ U.val) (Scheme.Hom.app (𝟙 X.S) U.val t))
  refine (show Subring.closure (scalars ∪ G) ≤ T from Subring.closure_le.mpr ?_) hmono
  rintro q (⟨t,rfl⟩|hq)
  · apply (hT _).mpr
    intro i
    rw [coeff_C]
    split
    · subst i
      exact zero_pull hx a D B _ (Residues.scalarSection _)
    · exact .inl (map_zero _)
  · apply (hT _).mpr
    intro i
    have hq' : IsSection D ⊤ i (q.coeff i) := hsec hq i
    by_cases hz : i = 0
    · subst i
      exact zero_pull hx a D B _ hq'
    by_cases hi : q.coeff i = 0
    · exact .inl (by rw [hi,map_zero])
    have hle : i ≤ d := (Polynomial.le_natDegree_of_ne_zero hi).trans
      (Finset.le_sup (f := Polynomial.natDegree) (hG.mem_toFinset.mpr hq))
    exact degree_test D N a H h hN i (Nat.dvd_factorial (Nat.pos_of_ne_zero hz) hle) _ hq'

end BCHM.Session3.Models
end



/-! A normalized blowup of a single section ideal represents a finitely
generated divisorial algebra. The divisor is relatively ample and all
of its sections have the required orders in every degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Models
variable {k : Type u} [Field k] {X Y : Variety k}

/-- A common denominator turns the space of sections into an ideal. -/
theorem section_ideal [IsAffine X.S] (hx : IsNormal X.S) (D : Divisor X) (N : ℕ) :
    ∃ c : X.F, c ≠ 0 ∧ sectionIdeal hx D N c ≠ ⊥ ∧
      ∀ s : X.F, s ≠ 0 → IsSection D ⊤ N s →
        ∃ t ∈ sectionIdeal hx D N c, t ≠ 0 ∧ X.S.germToFunctionField ⊤ t / c = s := by
  obtain ⟨c,hc,h⟩ := nonzero_global hx (-(N • D))
  have hmem (s : X.F) (hs : s ≠ 0) (hsec : IsSection D ⊤ N s) :
      ∃ t ∈ sectionIdeal hx D N c, t ≠ 0 ∧ X.S.germToFunctionField ⊤ t / c = s := by
    obtain ⟨t,ht,_⟩ := regularInCodimensionOne hx ⊤ (s*c) (fun P hp => by
      have h₁ := (unroundedSectionTest _ _ _ _ hs).mp hsec P hp
      have h₂ := h P
      rw [Finsupp.neg_apply,Finsupp.nsmul_apply,nsmul_eq_mul] at h₂
      have he : ord P (s*c) = ord P s + ord P c := Scheme.ord_mul hs hc
      rw [he]
      have hsum : 0 ≤ (ord P s : ℝ) + (ord P c : ℝ) := by linarith
      exact_mod_cast hsum)
    have he : X.S.germToFunctionField ⊤ t / c = s := by rw [ht,mul_div_cancel_right₀ _ hc]
    refine ⟨t,?_,fun hh => hs (by rw [← he,hh,map_zero,zero_div]),he⟩
    change IsSection D ⊤ N (X.S.germToFunctionField ⊤ t / c)
    rwa [he]
  refine ⟨c,hc,?_,hmem⟩
  obtain ⟨s,hs,hs'⟩ := nonzero_global hx (N • D)
  obtain ⟨t,ht,hn,_⟩ := hmem s hs ((unroundedSectionTest _ _ _ _ hs).mpr
    (fun P _ => by simpa only [Finsupp.nsmul_apply,nsmul_eq_mul] using hs' P))
  intro he
  exact hn ((he ▸ ht : t ∈ (⊥ : Ideal Γ(X.S,⊤))))

theorem blowup_sections [IsAffine X.S] (hx : IsNormal X.S) (D : Divisor X)
    (hd : IntegralDiv D) (N : ℕ) :
    ∃ (Y : Variety k) (a : Modification Y X) (H : Divisor Y),
      IsNormal Y.S ∧ AmpleCartier a.f H ∧ pulls D N a H ∧ PushesTo a H (N • D) := by
  obtain ⟨c,hc,hJ,h⟩ := section_ideal hx D N
  let J := sectionIdeal hx D N c
  obtain ⟨Y,a,H,hy,ha,hmin,he⟩ := Blowup.normalized (X := X) J hJ hc
  have hp : pulls D N a H := by
    intro s hs
    by_cases h0 : s = 0
    · exact .inl (by rw [h0,map_zero])
    obtain ⟨t,ht,hn,heq⟩ := h s h0 hs
    apply (unroundedSectionTest _ _ _ _ ((map_ne_zero_iff _ a.pull.injective).mpr h0)).mpr
    intro E _
    simpa only [heq,Nat.cast_one,one_mul] using hmin E t ht hn
  refine ⟨Y,a,H,hy,ha,hp,?_⟩
  intro P E hE
  apply le_antisymm
  · obtain ⟨t,ht,hn,heq⟩ := he E
    let s := X.S.germToFunctionField ⊤ t / c
    have hs : s ≠ 0 := div_ne_zero ((map_ne_zero_iff _ (X.S.germToFunctionField_injective ⊤)).mpr hn) hc
    have hle := (unroundedSectionTest D ⊤ N s hs).mp ht P trivial
    rw [a.ord_pull hx hy E P hE] at heq
    rw [Finsupp.nsmul_apply,nsmul_eq_mul]
    change (ord P s : ℝ) + H E = 0 at heq
    linarith
  · obtain ⟨z,hz⟩ := hd P
    obtain ⟨s,hs,hsec,hzero⟩ := exact_order hx ⊤ (isAffineOpen_top _) P trivial (N • D)
      ((N : ℤ)*z) (by simp [Finsupp.nsmul_apply,nsmul_eq_mul,hz])
    have hle := (unroundedSectionTest H ⊤ 1 _ ((map_ne_zero_iff _ a.pull.injective).mpr hs)).mp
      (hp _ ((unroundedSectionTest D ⊤ N s hs).mpr (fun Q hq => by
        simpa only [Finsupp.nsmul_apply,nsmul_eq_mul] using hsec Q hq))) E trivial
    rw [a.ord_pull hx hy E P hE,Nat.cast_one,one_mul] at hle
    linarith

theorem small_of_generation [IsAffine X.S] (hx : IsNormal X.S) (D : Divisor X)
    (hd : IntegralDiv D) (m : ℕ) (hm : 0 < m)
    (hfg : FinitelyGeneratedOver (X := X) (U := X) (𝟙 X.S) (m • D)) :
    ∃ (Y : Variety k) (a : Modification Y X) (G : Divisor Y),
      IsNormal Y.S ∧ Small a ∧ PushesTo a G D ∧ Ample a.f G := by
  obtain ⟨N,hN,htrans⟩ := transfer_all hx _ hfg
  have hd' : IntegralDiv (m • D) := by
    intro P
    obtain ⟨z,hz⟩ := hd P
    exact ⟨(m : ℤ)*z,by simp [Finsupp.nsmul_apply,nsmul_eq_mul,hz]⟩
  obtain ⟨Y,a,H,hy,ha,hp,hpush⟩ := blowup_sections hx _ hd' N
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale : 0 < (N : ℝ) * m := mul_pos hn (Nat.cast_pos.mpr hm)
  have hs : Small a := by
    apply no_exceptional hx hy a _ H ha hpush
    intro n s hsec
    have hsec' : IsSection (m • D) ⊤ (n*N) s := by
      simpa only [IsSection,Nat.cast_mul,mul_assoc,Finsupp.nsmul_apply,nsmul_eq_mul] using hsec
    have h := htrans Y a hy H hp (n*N) s hsec'
    have he (E : Prime Y) : ((n*N : ℕ) : ℝ) * ((N : ℝ)⁻¹ • H) E = (n : ℝ) * H E := by
      rw [Nat.cast_mul,Finsupp.smul_apply,smul_eq_mul,mul_assoc,
        mul_inv_cancel_left₀ hn.ne']
    simpa only [IsSection,he] using h
  refine ⟨Y,a,((N : ℝ)*m)⁻¹ • H,hy,hs,?_,0,fun _ => ((N : ℝ)*m)⁻¹,fun _ => H,
    fun _ => ⟨inv_pos.mpr hscale,ha⟩,by simp⟩
  intro P E hE
  rw [Finsupp.smul_apply,smul_eq_mul,hpush P E hE,Finsupp.nsmul_apply,
    Finsupp.nsmul_apply,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc (N : ℝ),inv_mul_cancel_left₀ hscale.ne']

end BCHM.Session3.Models
end

