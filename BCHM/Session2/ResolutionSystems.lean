module

public import BCHM.Session2.ResolutionIdeal
public import BCHM.Session2.RestrictedOrders
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Principalize restricted systems by clearing them on the affine base.
The image need not be finite-dimensional as a vector space over k. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Systems
open BCHM.Resolution

variable {k : Type u} [Field k] {X Y Z : Variety k} {n r m : ℕ}

/-- On an affine variety every divisor has a global section generating
outside its support at any prescribed point there. -/
theorem avoid (hx : IsNormal X.S) [IsAffine X.S] (D : Divisor X)
    (x : X.S) (h : x ∉ support D) :
    ∃ t : X.F, t ≠ 0 ∧ (∀ P, 0 ≤ (ord P t : ℝ) + D P) ∧ GeneratesAt D 1 t x := by
  have hc : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  obtain ⟨q,hq,hxq⟩ := (isAffineOpen_top X.S).exists_basicOpen_le
    (V := ⟨_, hc.isOpen_compl⟩) ⟨x,h⟩ trivial
  have hq0 : q ≠ 0 := fun h => by rw [h,Scheme.basicOpen_zero] at hxq; exact hxq.elim
  have he (P : Prime X) (hp : P.val ∈ X.S.basicOpen q) :
      (ord P 1 : ℝ) + (1 : ℕ) * D P = 0 := by
    have h0 : D P = 0 := Classical.byContradiction fun h =>
      hq hp (Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr h,
        subset_closure (Set.mem_singleton _)⟩)
    simp [ord,h0]
  have : Nonempty (⊤ : X.S.Opens) := ⟨⟨x,trivial⟩⟩
  obtain ⟨t, ht, ht'⟩ := extend_basic hx D D ⊤ q hq0 1 1 1 one_ne_zero one_ne_zero
    ((section_iff _ _ _ _ one_ne_zero).mpr fun P hp => (he P hp).ge) (by intros; rfl)
  have hg := (ht' x trivial).mpr ⟨hxq,one_ne_zero,X.S.basicOpen q,hxq,he⟩
  exact ⟨t,hg.1,fun P => by simpa using (section_iff _ _ _ _ hg.1).mp ht P trivial,hg⟩

theorem nonzeroAll (A : Setup k n) (m : ℕ) :
    ∃ s ∈ Image A.ν (m • A.P), s ≠ 0 := by
  obtain ⟨D, hd, _⟩ := pushforwardUnique A.smallMap A.normalW A.normalX (m • A.P)
  let P : Prime A.W := ⟨A.smallMap.f A.L.val, A.small A.L⟩
  have hP : D P = 0 := by rw [← hd P A.L rfl]; simp [A.Pavoids]
  have hp : P.val ∉ support D := by
    intro hn
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp hn
    have hle : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hPQ
    have hne : P.val ≠ Q.val := fun e =>
      Finsupp.mem_support_iff.mp hQ ((show P = Q from Subtype.ext e) ▸ hP)
    have hc := Order.coheight_add_one_le (show P.val < Q.val from
      lt_iff_le_not_ge.mpr ⟨hle, fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm
        (Scheme.le_iff_specializes.mp hle)).eq⟩)
    rw [P.property, Q.property] at hc
    norm_num at hc
  have := A.affine
  obtain ⟨t,ht,ht',_,V,hv,hg⟩ := avoid A.normalW D _ hp
  let f := A.smallMap.pull t
  have hf : f ≠ 0 := (map_ne_zero_iff _ A.smallMap.pull.injective).mpr ht
  have he (Q : Prime A.X) : ord Q f = ord (⟨A.smallMap.f Q.val, A.small Q⟩ : Prime A.W) t :=
    ord_pull A.smallMap A.normalW Q.val (A.small Q) _
  have h0 : ord A.L f = 0 := by
    have ht0 : ord P t = 0 := by simpa [hP] using hg P hv
    exact (he A.L).trans ht0
  have := primeDVR A.normalX A.L
  obtain ⟨s,hs⟩ := restrictOfReg A.ν (show Reg A.L.val f from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mpr h0.ge)
  refine ⟨s, ⟨f, fun x => .inr fun Q _ => ?_, hs⟩,
    (restrictInvOfOrdZero A.normalX hf h0 hs).1⟩
  let R : Prime A.W := ⟨A.smallMap.f Q.val,A.small Q⟩
  rw [hd R Q rfl, he Q]
  exact ht' R

theorem nonzero (A : Setup k n) (_h : Cartier (m • A.P)) :
    ∃ s ∈ Image A.ν (m • A.P), s ≠ 0 := nonzeroAll A m

/-- The same denominator, raised to the degree, works for every degree.
This makes the principalization independent of the choice of good open. -/
theorem clear_uniform (A : Setup k n) :
    ∃ t : A.U.F, t ≠ 0 ∧ ∀ m : ℕ, 0 < m →
      ∃ b : Image A.ν (m • A.P) → Γ(A.U.S,⊤),
        ∀ s, A.U.S.germToFunctionField ⊤ (b s) = t^m * A.g.pull.symm s.val := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  obtain ⟨H,hH⟩ := normalizedBound A A.ν.normal (identity A.S)
  choose y hy using fun P : Prime A.U => surjective A.g P.val
  have hc (P : Prime A.U) : Order.coheight (A.g.f (y P)) = 1 := by rw [hy]; exact P.property
  let c (P : Prime A.U) : Prime A.S := ⟨y P,coheight_one A.g A.normalU _ (hc P)⟩
  have hi : Function.Injective c := fun P Q h => Subtype.ext
    ((hy P).symm.trans ((congrArg (fun Z : Prime A.S => A.g.f Z.val) h).trans (hy Q)))
  let D := -(H.comapDomain c hi.injOn)
  have hn : genericPoint A.U.S ∉ support D := by
    intro h
    obtain ⟨P, _, hp⟩ := Set.mem_iUnion₂.mp h
    have e := ((specializes_iff_mem_closure.mpr hp).antisymm
      ((genericPoint_spec A.U.S).specializes trivial)).eq
    have hP := P.property
    rw [e, show Order.coheight (genericPoint A.U.S) = 0 from Order.coheight_top _] at hP
    exact zero_ne_one hP
  obtain ⟨t,ht,hD,_⟩ := avoid A.normalU D _ hn
  refine ⟨t,ht,fun m hm => ?_⟩
  have h (s : Image A.ν (m • A.P)) (P : Prime A.U) :
      0 ≤ ord P (t^m * A.g.pull.symm s.val) := by
    by_cases hs : s.val = 0
    · simp [hs,ord]
    have h := hH (c P) m hm (ord (c P) s.val) ⟨s.val,s.property,hs,rfl⟩
    have h' := (le_div_iff₀ (show 0 < (m : ℝ) by exact_mod_cast hm)).mp h
    have ho : ord (c P) s.val = ord P (A.g.pull.symm s.val) := by
      have eq := ord_pull A.g A.normalU (y P) (hc P) (A.g.pull.symm s.val)
      rw [A.g.pull.apply_symm_apply, hy] at eq
      exact eq
    rw [ho] at h'
    have ht' := mul_le_mul_of_nonneg_left (hD P) (Nat.cast_nonneg (α := ℝ) m)
    rw [show D P = -H (c P) by simp [D]] at ht'
    rw [ord,Scheme.ord_mul (pow_ne_zero m ht) ((map_ne_zero_iff _ A.g.pull.symm.injective).mpr hs),
      Scheme.ord_pow]
    have hsum : 0 ≤ m * (ord P t : ℝ) + ord P (A.g.pull.symm s.val) := by linarith only [h',ht']
    unfold ord at hsum
    exact_mod_cast hsum
  choose b hb using fun s => exists_regular_section A.normalU ⊤ _ (fun P _ => h s P)
  exact ⟨b,hb⟩

theorem clear_image (A : Setup k n) (hm : 0 < m) :
    ∃ (t : A.U.F) (b : Image A.ν (m • A.P) → Γ(A.U.S,⊤)), t ≠ 0 ∧
      ∀ s, A.U.S.germToFunctionField ⊤ (b s) = t * A.g.pull.symm s.val := by
  obtain ⟨t,ht,h⟩ := clear_uniform A
  obtain ⟨b,hb⟩ := h m hm
  exact ⟨t^m,b,pow_ne_zero m ht,hb⟩

theorem principal_member {R ι : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (f : ι → R) {b : R} (hb : b ≠ 0) (h : Ideal.span (Set.range f) = Ideal.span {b}) :
    ∃ i, Ideal.span {b} = Ideal.span {f i} := by
  by_contra hn
  have hle : Ideal.span (Set.range f) ≤ Ideal.span {b} * IsLocalRing.maximalIdeal R := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
      (show f i ∈ Ideal.span {b} by rw [← h]; exact Ideal.mem_span_range_self)
    exact Ideal.mem_span_singleton_mul.mpr ⟨u, fun hunit =>
      hn ⟨i, by rw [hu, Ideal.span_singleton_mul_right_unit hunit]⟩, hu.symm⟩
  obtain ⟨u,hu,he⟩ := Ideal.mem_span_singleton_mul.mp
    (hle (show b ∈ Ideal.span (Set.range f) by rw [h]; exact Ideal.mem_span_singleton_self _))
  have : u = 1 := mul_left_cancel₀ hb (he.trans (mul_one b).symm)
  exact (show ¬IsUnit u from hu) (this.symm ▸ isUnit_one)

/-- An arbitrary family generating an invertible ideal contains a local
generator at each point. Compute the fixed divisor from those generators. -/
theorem moving {ι : Type u} (J : Y.S.IdealSheafData)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) (d : ι → Y.F)
    (h : ∀ y : Y.S, ∃ b : ι → Y.S.presheaf.stalk y,
      IdealSheafData.stalk J y = Ideal.span (Set.range b) ∧
      ∀ i, algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (b i) = d i) :
    ∃ G : Divisor Y, Cartier G ∧ (∀ i, d i ≠ 0 → ∀ P, G P ≤ (ord P (d i) : ℝ)) ∧
      ∀ x : Y.S, ∃ (i : ι) (V : Y.S.Opens), d i ≠ 0 ∧ x ∈ V ∧
        ∀ P : Prime Y, P.val ∈ V → G P = (ord P (d i) : ℝ) := by
  obtain ⟨G,hc,_,_,hg⟩ := ExceptionalDivisor.divisor (Y := Y) J hJ
  refine ⟨G,hc,?_,?_⟩
  · intro i hi P
    obtain ⟨V,s,hv,hs,he⟩ := ExceptionalDivisor.local_equation (Y := Y) J hJ P.val
    obtain ⟨b,hb,hb'⟩ := h P.val
    rw [hg P _ hs (he _ hv), ← hb' i]
    exact Int.cast_le.mpr (ExceptionalDivisor.ord_le P s hs (he _ hv) _
      (fun h0 => hi ((hb' i).symm.trans (by rw [h0,map_zero])))
      (by rw [hb]; exact Ideal.mem_span_range_self))
  intro x
  obtain ⟨V,s,hv,hs,he⟩ := ExceptionalDivisor.local_equation (Y := Y) J hJ x
  obtain ⟨a,ha,hgen⟩ := he _ hv
  have ha0 : a ≠ 0 := fun h => hs (ha.symm.trans (by rw [h,map_zero]))
  obtain ⟨b,hb,hb'⟩ := h x
  obtain ⟨i,hi⟩ := principal_member b ha0 (hb.symm.trans hgen)
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hi
  obtain ⟨W,hw,v,hv'⟩ := Y.S.presheaf.exists_germ_eq u.val
  have : Nonempty W := ⟨⟨x,hw⟩⟩
  let t := Y.S.germToFunctionField W v
  have ht : t ≠ 0 := by
    unfold t
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hw, hv']
    exact Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero
  have hd : d i = s*t := by
    unfold t
    rw [← hb' i, ← hu, map_mul, ha, ← Y.S.algebraMap_germ_eq_germToFunctionField hw, hv']
  have hxv : x ∈ Y.S.basicOpen v :=
    (Y.S.mem_basicOpen v _ hw).mpr (by rw [hv']; exact u.isUnit)
  refine ⟨i, V ⊓ Y.S.basicOpen v, hd.symm ▸ mul_ne_zero hs ht, ⟨hv,hxv⟩, fun P hp => ?_⟩
  have hq := Y.S.basicOpen_le v hp.2
  have h0 : ord P t = 0 := by
    unfold t ord
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hq]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((Y.S.mem_basicOpen v _ hq).mp hp.2)
  rw [hg P _ hs (he _ hp.1), hd]
  simp only [ord, Scheme.ord_mul hs ht, show Y.S.ord t P.val = 0 from h0, add_zero]

private theorem principalize (a : Modification Y X) (J : Fin r → X.S.IdealSheafData)
    (hJ : ∀ i, J i ≠ ⊥) :
    ∃ (Z : Variety k) (b : Modification Z Y), IsNormal Z.S ∧
      ∀ i, Stacks.Divisors.IsEffectiveCartierDivisor ((J i).comap (b.f ≫ a.f)) := by
  have hbot : IsIso (a.f ∣_ (⊥ : X.S.Opens)) := iso_of_local _ _ fun _ h => h.elim
  obtain ⟨T, b, _, h⟩ := blowUp_family a (Finset.univ.image J) ⊥ hbot (by
    intro I hI
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hI
    exact fun h => hJ i (Scheme.IdealSheafData.support_eq_top_iff.mp h))
    (fun _ _ _ h => h.elim)
  obtain ⟨Z,c,hZ,_⟩ := normalization T
  refine ⟨Z,compose b c,hZ,fun i => ?_⟩
  change Stacks.Divisors.IsEffectiveCartierDivisor ((J i).comap ((c.f ≫ b.f) ≫ a.f))
  rw [Category.assoc, Scheme.IdealSheafData.comap_comp]
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro z
  obtain ⟨V,hv,t,ht,he⟩ := invertible_pull c _ (h (J i)
    (Finset.mem_image_of_mem J (Finset.mem_univ i))) z
  exact ⟨_,V.property,hv,t,isRegular_iff_mem_nonZeroDivisors.mpr ht,he⟩

/-- Unit detection for regular germs by their codimension-one orders.
This also holds when passing to a finite normalization preserves all
orders at primes. -/
def DetectsUnits (Y : Variety k) : Prop :=
  ∀ {V : Y.S.Opens} {y : Y.S}, y ∈ V →
    ∀ (u : Y.S.presheaf.stalk y) (t : Y.F),
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField u = t → t ≠ 0 →
      (∀ P : Prime Y, P.val ∈ V → ord P t = 0) → IsUnit u

/-- Refine an affine generation open by a basic open. This guarantees
it is contained in an open where a given second section generates. -/
private theorem refine_ample (hy : DetectsUnits Y) (π : Y.S ⟶ X.S) (H : Divisor Y)
    (ha : AmpleCartier π H) (U : X.S.affineOpens) (x : Y.S) (hx : π x ∈ U.val)
    (V : Y.S.Opens) (hv : x ∈ V) :
    ∃ (n : ℕ) (f : Y.F) (B : Y.S.Opens), 0 < n ∧ IsSection H (π ⁻¹ᵁ U.val) n f ∧
      x ∈ B ∧ B ≤ V ∧ IsAffineOpen B ∧ ∀ y, y ∈ B ↔ π y ∈ U.val ∧ GeneratesAt H n f y := by
  obtain ⟨m,s,A,hm,hs,hx',hA,hg⟩ := ha.2 U x hx
  have hs0 := ((hg x).mp hx').2.1
  obtain ⟨q,hq,hxq⟩ := hA.exists_basicOpen_le (V := V) ⟨x,hv⟩ hx'
  have : Nonempty A := ⟨⟨x,hx'⟩⟩
  let t := Y.S.germToFunctionField A q
  have ht : t ≠ 0 := by
    unfold t
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hx']
    exact Scheme.algebraMap_functionField_ne_zero ((Y.S.mem_basicOpen _ _ hx').mp hxq).ne_zero
  have ht' : IsSection (0 : Divisor Y) A 1 t :=
    (section_iff _ _ _ _ ht).mpr fun P hp => by
      simp only [Finsupp.zero_apply,mul_zero,add_zero]
      exact Int.cast_nonneg (Scheme.ord_algebraMap_section_nonneg
        (⟨P.val,hp⟩ : A) (show q ≠ 0 from fun h => ht (by simp [t,h])))
  have hgen (y : Y.S) : y ∈ Y.S.basicOpen q ↔ y ∈ A ∧ GeneratesAt 0 1 t y := by
    constructor
    · intro h
      refine ⟨Y.S.basicOpen_le q h, ht, Y.S.basicOpen q, h, fun P hp => ?_⟩
      have hp' := Y.S.basicOpen_le q hp
      rw [Finsupp.zero_apply, mul_zero, add_zero, ord, show t = Y.S.germToFunctionField A q from rfl,
        ← Y.S.algebraMap_germ_eq_germToFunctionField hp',
        Scheme.ord_algebraMap_eq_zero_of_isUnit ((Y.S.mem_basicOpen _ _ hp').mp hp), Int.cast_zero]
    · rintro ⟨hyV,_,W,hw,hg⟩
      exact (Y.S.mem_basicOpen q y hyV).mpr (hy hw _ t
        (Y.S.algebraMap_germ_eq_germToFunctionField hyV q) ht
        (fun P hp => by simpa using hg P hp))
  obtain ⟨M,hM⟩ := extend_product H 0 ha.1 (π ⁻¹ᵁ U.val) A (Y.S.basicOpen q)
    m 1 hm one_pos s t hs0 ht hs ht' hg hgen
  obtain ⟨f,hf,hg'⟩ := hM (M+1) (Nat.le_succ M)
  refine ⟨m*(M+1),f,Y.S.basicOpen q,Nat.mul_pos hm (Nat.succ_pos M),?_,hxq,hq,hA.basicOpen _,?_⟩
  · simpa only [zero_add, mul_one, IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,
      mul_assoc] using hf
  · simpa only [zero_add, mul_one, Scheme.Hom.mem_preimage, GeneratesAt,
      Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc] using hg'

private theorem add_generated (hy : DetectsUnits Y) (π : Y.S ⟶ X.S)
    (H D : Divisor Y) (ha : AmpleCartier π H) (hd : Cartier D)
    (hg : ∀ x : Y.S, ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s x)
    (r : ℕ) : AmpleCartier π (H + r • D) := by
  refine ⟨cartierAdd ha.1 (cartierNat hd r), fun U x hx => ?_⟩
  obtain ⟨s,hs,hs0,V,hv,hg⟩ := hg x
  obtain ⟨n,f,B,hn,hf,hx',hle,hB,hg'⟩ := refine_ample hy π H ha U x hx V hv
  have hf0 := ((hg' x).mp hx').2.1
  let t := f*s^(n*r)
  have ht : t ≠ 0 := mul_ne_zero hf0 (pow_ne_zero _ hs0)
  have he (P : Prime Y) : (ord P t : ℝ) + n * (H + r • D) P =
      ((ord P f : ℝ) + n * H P) + ↑n * ↑r * ((ord P s : ℝ) + (1 : ℕ)*D P) := by
    simp only [t, ord, Scheme.ord_mul hf0 (pow_ne_zero _ hs0),
      Scheme.ord_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have hnn (P : Prime Y) : 0 ≤ (n : ℝ) * ↑r * ((ord P s : ℝ) + (1 : ℕ)*D P) :=
    mul_nonneg (by positivity) ((section_iff _ _ _ _ hs0).mp hs P trivial)
  have hnn' := (section_iff _ _ _ _ hf0).mp hf
  refine ⟨n,t,B,hn,(section_iff _ _ _ _ ht).mpr ?_,hx',hB,fun y => ?_⟩
  · intro P hp
    rw [he]
    exact add_nonneg (hnn' _ hp) (hnn P)
  constructor
  · intro h
    obtain ⟨hu,_,W,hw,he'⟩ := (hg' y).mp h
    exact ⟨hu, ht, V ⊓ W, ⟨hle h, hw⟩, fun P hp =>
      by rw [he, he' P hp.2, hg P hp.1, mul_zero, add_zero]⟩
  · rintro ⟨hu,_,W,hw,h⟩
    refine (hg' y).mpr ⟨hu,hf0,W ⊓ π ⁻¹ᵁ U.val, ⟨hw,hu⟩, fun P hp => ?_⟩
    have h' := h P hp.1
    rw [he] at h'
    exact ((add_eq_zero_iff_of_nonneg (hnn' P hp.2) (hnn P)).mp h').1

theorem nef_generated_of_unit (hy : DetectsUnits Y) (π : Y.S ⟶ X.S)
    (D : Divisor Y) (hm : 0 < m) (hd : Cartier (m • D))
    (hg : ∀ x : Y.S, ∃ s, IsSection (m • D) ⊤ 1 s ∧ GeneratesAt D m s x) :
    Nef π D := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hg' (x : Y.S) : ∃ s, IsSection (m • D) ⊤ 1 s ∧ GeneratesAt (m • D) 1 s x := by
    obtain ⟨s,hs,hs'⟩ := hg x
    exact ⟨s,hs,by simpa [GeneratesAt,nsmul_eq_mul] using hs'⟩
  refine ⟨?_, ?_⟩
  · have := Session1.realSmul (Session1.realCartier hd) (m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm'.ne', one_smul] at this
  rintro _ ⟨r,c,H,hH,rfl⟩ ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((ε*c 0*m)⁻¹)
  have h0 := (hH 0).1
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  let δ := ((N : ℝ)*m)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < ε*c 0 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at hN
    unfold δ
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith only [hN]
  let b (i : Fin (r+1)) := ε*c i - if i = 0 then δ else 0
  refine ⟨r+1,Fin.cons δ b,Fin.cons (H 0 + N • m • D) H,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hδ, add_generated hy π _ _ (hH 0).2 hd hg' N⟩
    | succ i =>
      simp only [Fin.cons_succ]
      refine ⟨?_,(hH i).2⟩
      by_cases hi : i = 0
      · simpa [b,hi] using sub_pos.mpr hδ'
      simpa [b,hi] using mul_pos hε (hH i).1
  conv_rhs => rw [Fin.sum_univ_succ]
  have he : δ • N • m • D = D := by
    unfold δ
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul (N : ℝ),
      smul_smul, inv_mul_cancel₀ (by positivity : (N : ℝ)*m ≠ 0), one_smul]
  rw [smul_smul N] at he
  simp only [Fin.cons_succ,Fin.cons_zero,smul_add,he,b,sub_smul,ite_smul,zero_smul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.smul_sum,smul_smul]
  abel

theorem nef_generated (hy : IsNormal Y.S) (π : Y.S ⟶ X.S)
    (D : Divisor Y) (hm : 0 < m) (hd : Cartier (m • D))
    (hg : ∀ x : Y.S, ∃ s, IsSection (m • D) ⊤ 1 s ∧ GeneratesAt D m s x) :
    Nef π D := by
  refine nef_generated_of_unit ?_ π D hm hd hg
  intro V y hw v t hv ht he
  obtain ⟨u,hu,hu'⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hy hw t ht he
  have h := (FaithfulSMul.algebraMap_injective (Y.S.presheaf.stalk y) Y.S.functionField)
    (hv.trans hu'.symm)
  exact h.symm ▸ hu

theorem from_ideal (A : Setup k n) [IsAffine A.U.S] (hm : 0 < m)
    (t : A.U.F) (ht : t ≠ 0) (b : Image A.ν (m • A.P) → Γ(A.U.S,⊤))
    (hb : ∀ s, A.U.S.germToFunctionField ⊤ (b s) = t * A.g.pull.symm s.val)
    (a : Modification Z A.S) (hz : IsNormal Z.S)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range b))).comap (a.f ≫ A.g.f))) :
    ∃ D : Divisor Z, Cartier (m • D) ∧ a.pull '' Image A.ν (m • A.P) ⊆ Sections (m • D) ∧
      (∀ z : Z.S, ∃ f ∈ a.pull '' Image A.ν (m • A.P), GeneratesAt D m f z) ∧
      Nef (a.f ≫ A.g.f) D := by
  let u := compose A.g a
  let I : A.U.S.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range b))
  let J := I.comap u.f
  let q := u.pull t
  let d (s : Image A.ν (m • A.P)) := q * a.pull s.val
  have hq : q ≠ 0 := (map_ne_zero_iff _ u.pull.injective).mpr ht
  have span (z : Z.S) : ∃ c : Image A.ν (m • A.P) → Z.S.presheaf.stalk z,
      IdealSheafData.stalk J z = Ideal.span (Set.range c) ∧
      ∀ i, algebraMap (Z.S.presheaf.stalk z) Z.S.functionField (c i) = d i := by
    let U : A.U.S.affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let φ := Chart.atPoint u.f U z trivial
    refine ⟨fun i => φ (b i), ?_, ?_⟩
    · obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
      rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv]
      change ((I.comap u.f).ideal ⟨V,hV⟩).map _ = _
      have he : I.ideal U = Ideal.span (Set.range b) := by simp [I,U]
      rw [← Chart.comap_germ I u.f U z trivial ⟨V,hV⟩ hv, he, Ideal.map_span, ← Set.range_comp]
      rfl
    · intro i
      change algebraMap (Z.S.presheaf.stalk z) Z.S.functionField
        (u.f.stalkMap z (A.U.S.presheaf.germ ⊤ _ trivial (b i))) = _
      rw [← stalk_comm, A.U.S.algebraMap_germ_eq_germToFunctionField (show u.f z ∈
        (⊤ : A.U.S.Opens) from trivial), hb, map_mul,
        ← pull_comp A.g a u rfl (A.g.pull.symm i.val), A.g.pull.apply_symm_apply]
  obtain ⟨G,hG,hle,hgen⟩ := moving (Y := Z) J hJ d span
  obtain ⟨F,hF,_⟩ := principalExists q hq
  have hc : Cartier F := fun _ => ⟨⊤,q,trivial,hq,fun P _ => hF.2 P⟩
  let D := (m : ℝ)⁻¹ • (F-G)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hD : m • D = F-G := by
    unfold D
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hm'.ne',one_smul]
  have hd : Cartier (m • D) := by rw [hD]; exact cartier_sub hc hG
  have heq (s : Image A.ν (m • A.P)) (hs : a.pull s.val ≠ 0) (P : Prime Z) :
      (ord P (a.pull s.val) : ℝ) + (m • D) P = (ord P (d s) : ℝ) - G P := by
    rw [hD, Finsupp.sub_apply, hF.2, show d s = q * a.pull s.val from rfl]
    simp only [ord, Scheme.ord_mul hq hs, Int.cast_add]
    ring
  have hinc : a.pull '' Image A.ν (m • A.P) ⊆ Sections (m • D) := by
    rintro _ ⟨s,hs,rfl⟩ x
    by_cases hs0 : a.pull s = 0
    · exact .inl hs0
    refine .inr fun P _ => ?_
    rw [heq ⟨s,hs⟩ hs0 P]
    exact sub_nonneg.mpr (hle ⟨s,hs⟩ (mul_ne_zero hq hs0) P)
  have hg (x : Z.S) : ∃ f ∈ a.pull '' Image A.ν (m • A.P), GeneratesAt D m f x := by
    obtain ⟨s,V,hs,hv,hg⟩ := hgen x
    have hs0 : a.pull s.val ≠ 0 := right_ne_zero_of_mul hs
    refine ⟨_, ⟨s.val,s.property,rfl⟩, hs0, V, hv, fun P hp => ?_⟩
    simpa only [Finsupp.smul_apply,nsmul_eq_mul,hg P hp,sub_self] using heq s hs0 P
  refine ⟨D,hd,hinc,hg,nef_generated hz _ D hm hd ?_⟩
  intro x
  obtain ⟨f,hf,hg⟩ := hg x
  refine ⟨f, (section_iff _ _ _ _ hg.1).mpr fun P _ => ?_, hg⟩
  simpa using sectionAtPrime (hinc hf) hg.1 P

theorem resolve (A : Setup k n) (g : Modification Y A.S)
    (m : Fin r → ℕ) (hm : ∀ i, 0 < m i ∧ Cartier (m i • A.P)) :
    ∃ (Z : Variety k) (h : Modification Z Y) (a : Modification Z A.S),
      IsNormal Z.S ∧ a.f = h.f ≫ g.f ∧ ∀ i, ∃ D : Divisor Z,
        ((0 < m i ∧ Cartier (m i • A.P)) ∧ Cartier (m i • D) ∧
          a.pull '' Image A.ν (m i • A.P) ⊆ Sections (m i • D) ∧
          ∀ z : Z.S, ∃ f ∈ a.pull '' Image A.ν (m i • A.P), GeneratesAt D (m i) f z) ∧
        Nef (a.f ≫ A.g.f) D := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  choose t b ht hb using fun i => clear_image A (hm i).1
  let J (i) : A.U.S.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (b i)))
  have hJ (i) : J i ≠ ⊥ := by
    obtain ⟨s,hs,hs0⟩ := nonzero A (hm i).2
    have hn : b i ⟨s,hs⟩ ≠ 0 := fun h =>
      mul_ne_zero (ht i) ((map_ne_zero_iff _ A.g.pull.symm.injective).mpr hs0)
        ((hb i ⟨s,hs⟩).symm.trans (by rw [h,map_zero]))
    have hmem : b i ⟨s,hs⟩ ∈ (J i).ideal ⟨⊤, isAffineOpen_top _⟩ := by
      simpa [J] using (Ideal.mem_span_range_self (f := b i) (x := ⟨s,hs⟩))
    intro h
    rw [h] at hmem
    exact hn hmem
  obtain ⟨Z,h,hz,hc⟩ := principalize (compose A.g g) J hJ
  refine ⟨Z,h,compose g h,hz,rfl,fun i => ?_⟩
  have hI : Stacks.Divisors.IsEffectiveCartierDivisor
      ((J i).comap ((h.f ≫ g.f) ≫ A.g.f)) := by
    rw [Category.assoc]
    exact hc i
  obtain ⟨D,hd,hi,hg,hn⟩ := from_ideal A (hm i).1 (t i) (ht i) (b i) (hb i)
    (compose g h) hz hI
  exact ⟨D,⟨hm i,hd,hi,hg⟩,hn⟩

end BCHM.Comparison.Systems
end
end
