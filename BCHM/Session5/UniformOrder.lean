module

public import BCHM.Divisors
public import BCHM.Session5.TwistDescent
public import BCHM.Session5.DesProper
public import BCHM.Session1.BBRestriction
import StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! On an effective Cartier support equal to the set-theoretic fibre,
a uniform power of the local equation lies in the ideal of the fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X Z : Variety k} {f : X.S ⟶ Z.S} {z : Z.S}

private theorem fibreRadical (hz : IsClosed ({z} : Set Z.S))
    {U : Z.S.Opens} (hu : IsAffineOpen U) (hzu : z ∈ U)
    {V : X.S.Opens} (hv : IsAffineOpen V) (hvu : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X.S,V)) (h : ∀ y : V, f y.val = z → y.val ∉ X.S.basicOpen s) :
    s ∈ ((hu.primeIdealOf ⟨z,hzu⟩).asIdeal.map (f.appLE U V hvu).hom).radical := by
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro J ⟨hle,hJ⟩
  obtain ⟨y,hy⟩ := hv.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(X.S,V))
  have hj : (hv.primeIdealOf ⟨y.val,y.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal hy
  rw [← hj] at hle ⊢
  have hh : (hu.primeIdealOf ⟨z,hzu⟩).asIdeal ≤
      (hu.primeIdealOf ⟨f y.val,hvu y.property⟩).asIdeal := by
    rw [← IsAffineOpen.comap_primeIdealOf_appLE U hu V hv hvu y.property]
    exact Ideal.map_le_iff_le_comap.mp hle
  have he := (hu.primeIdealOf_isMaximal_of_isClosed ⟨z,hzu⟩ hz).eq_of_le
    (hu.primeIdealOf ⟨f y.val,hvu y.property⟩).isPrime.ne_top hh
  have hpoint := congrArg hu.fromSpec (PrimeSpectrum.ext he)
  rw [hu.fromSpec_primeIdealOf,hu.fromSpec_primeIdealOf] at hpoint
  rw [hv.primeIdealOf_eq_map_closedPoint]
  change X.S.presheaf.germ V _ y.property s ∈ maximalIdeal _
  exact fun hu' => h y hpoint.symm ((X.S.mem_basicOpen' s y).mpr hu')

private theorem powerAtStalk {U : Z.S.Opens} (hu : IsAffineOpen U)
    {V : X.S.Opens} (hvu : V ≤ f ⁻¹ᵁ U) (y : X.S) (hy : y ∈ V)
    {s : Γ(X.S,V)} {n : ℕ}
    (h : s^n ∈ (hu.primeIdealOf ⟨f y,hvu hy⟩).asIdeal.map (f.appLE U V hvu).hom) :
    (X.S.presheaf.germ V y hy s)^n ∈
      (maximalIdeal _).map (f.stalkMap y).hom := by
  rw [← map_pow]
  have hh : (hu.primeIdealOf ⟨f y,hvu hy⟩).asIdeal.map (f.appLE U V hvu).hom ≤
      ((maximalIdeal _).map (f.stalkMap y).hom).comap (X.S.presheaf.germ V y hy).hom := by
    rw [Ideal.map_le_iff_le_comap,hu.primeIdealOf_eq_map_closedPoint]
    intro t ht
    change Z.S.presheaf.germ U (f y) (hvu hy) t ∈ maximalIdeal _ at ht
    change X.S.presheaf.germ V y hy (f.appLE U V hvu t) ∈ (maximalIdeal _).map _
    have he : X.S.presheaf.germ V y hy (f.appLE U V hvu t) =
        f.stalkMap y (Z.S.presheaf.germ U (f y) (hvu hy) t) := by
      simp only [Scheme.Hom.appLE,CommRingCat.comp_apply,X.S.presheaf.germ_res_apply]
      exact (f.germ_stalkMap_apply U y (hvu hy) t).symm
    rw [he]
    exact Ideal.mem_map_of_mem _ ht
  exact hh h

def PowerAtPoint (f : X.S ⟶ Z.S) (D : Divisor X) (y : X.S) (n : ℕ) : Prop :=
  ∃ t : X.S.presheaf.stalk y, LocalEquation D y (algebraMap _ X.S.functionField t) ∧
    t ^ n ∈ (maximalIdeal _).map (f.stalkMap y).hom

private theorem localFibrePower (hx : IsNormal X.S) (hz : IsClosed ({z} : Set Z.S))
    {D : Divisor X} (hd : Cartier D) (he : 0 ≤ D) (hb : support D = f ⁻¹' {z}) (x : X.S) :
    ∃ (V : X.S.Opens) (n : ℕ), x ∈ V ∧
      ∀ y ∈ V, f y = z → PowerAtPoint f D y n := by
  by_cases h : f x = z
  · obtain ⟨U,hu,hzu,_⟩ := exists_isAffineOpen_mem_and_subset
      (show z ∈ (⊤ : Z.S.Opens) from trivial)
    obtain ⟨O,t,hxO,ht,hD⟩ := hd x
    obtain ⟨V,hv,hxV,hvo⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ O ⊓ f ⁻¹ᵁ U from ⟨hxO,show f x ∈ U by rwa [h]⟩)
    have hvu : V ≤ f ⁻¹ᵁ U := hvo.trans inf_le_right
    have : Nonempty V := ⟨⟨x,hxV⟩⟩
    have hn (P : Prime X) (hp : P.val ∈ V) : 0 ≤ ord P t := by
      have h' : (0 : ℝ) ≤ D P := he P
      rw [hD P (hvo hp).1] at h'
      exact_mod_cast h'
    obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx V t hn
    have hvan (y : V) (hy : f y.val = z) : y.val ∉ X.S.basicOpen s := by
      intro hm
      obtain ⟨P,hP,hcl⟩ := Set.mem_iUnion₂.mp (show y.val ∈ support D by rw [hb]; exact hy)
      have hp := (specializes_iff_mem_closure.mpr hcl).mem_open (X.S.basicOpen s).isOpen hm
      have hv' := X.S.basicOpen_le s hp
      have hzero : ord P (X.S.germToFunctionField V s) = 0 :=
        Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,hv'⟩ hp
      apply Finsupp.mem_support_iff.mp hP
      rw [hD P (hvo hv').1,← hs,hzero,Int.cast_zero]
    obtain ⟨n,hn⟩ := fibreRadical hz hu hzu hv hvu s hvan
    refine ⟨V,n,hxV,fun y hy hyz => ⟨X.S.presheaf.germ V y hy s,?_,?_⟩⟩
    · rw [X.S.algebraMap_germ_eq_germToFunctionField hy,hs]
      exact ⟨O,(hvo hy).1,ht,hD⟩
    · apply powerAtStalk hu hvu y hy
      have hpoint : (⟨f y,hvu hy⟩ : U) = ⟨z,hzu⟩ := Subtype.ext hyz
      rwa [hpoint]
  · exact ⟨⟨(f ⁻¹' {z})ᶜ,(hz.preimage f.continuous).isOpen_compl⟩,0,h,
      fun _ hy hyz => (hy hyz).elim⟩

theorem fibrePower (hx : IsNormal X.S) (hz : IsClosed ({z} : Set Z.S))
    {D : Divisor X} (hd : Cartier D) (he : 0 ≤ D) (hb : support D = f ⁻¹' {z}) :
    ∃ n : ℕ, 0 < n ∧ ∀ y, f y = z → PowerAtPoint f D y n := by
  choose V m hv hm using localFibrePower hx hz hd he hb
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  refine ⟨I.sup m + 1,Nat.succ_pos _,fun y hy => ?_⟩
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
  obtain ⟨t,ht,ht'⟩ := hm x y hxy hy
  exact ⟨t,ht,Ideal.pow_mem_of_pow_mem _ ht' ((Finset.le_sup hx).trans (Nat.le_succ _))⟩

end BCHM.Session5

end

/-! Choose the frame one away from an effective divisor. Its pullback
on a normal curve then measures the actual orders of the local equations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session5
open Session1
variable {k : Type u} [Field k] {X W Z : Variety k}

theorem traceEffective (hx : IsNormal X.S) (g : W.S ⟶ X.S) {D : Divisor X}
    (hd : Cartier D) (he : 0 ≤ D) (hη : g (genericPoint W.S) ∉ support D) :
    ∃ F, RestrictsCartier g D F ∧ 0 ≤ F ∧
      ∀ (E : Prime W) (v : X.S.presheaf.stalk (g E.val)),
        LocalEquation D (g E.val) (algebraMap _ X.S.functionField v) →
        g.stalkMap E.val v ≠ 0 ∧
        F E = (ord E (algebraMap _ W.S.functionField (g.stalkMap E.val v)) : ℝ) := by
  have ht : LocalEquation D (g (genericPoint W.S)) 1 := by
    have hclosed : IsClosed (support D) :=
      isClosed_biUnion_finset fun _ _ => isClosed_closure
    refine ⟨⟨(support D)ᶜ,hclosed.isOpen_compl⟩,hη,one_ne_zero,fun P hp => ?_⟩
    simp only [ord,Scheme.ord_one,Pi.zero_apply,Int.cast_zero]
    by_contra hP
    exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hP,
      subset_closure (Set.mem_singleton _)⟩)
  have hloc (y : W.S) : ∃ (V : X.S.Opens) (a : X.F) (b : W.F),
      g y ∈ V ∧ EquationOn D V a ∧ RestrictsFunction g (a / 1) b ∧ b ≠ 0 := by
    obtain ⟨V,a,hv,ha⟩ := hd (g y)
    have hη' := ((genericPoint_specializes y).map g.continuous).mem_open V.isOpen hv
    obtain ⟨b,hr,hb⟩ := restrict_ratio hx ⟨V,hη',ha⟩ ht
    exact ⟨V,a,b,hv,ha,hr,hb⟩
  choose V a b hv ha hr hb using hloc
  have hh (E : Prime W) (i j : W.S) (hi : g E.val ∈ V i) (hj : g E.val ∈ V j) :
      ord E (b i / b j) = 0 := by
    rw [ord,Scheme.ord_div _ (hb i) (hb j),sub_eq_zero]
    exact order_agreement hx E ⟨_,hi,ha i⟩ ⟨_,hj,ha j⟩ (ha j).1 (hr i) (hr j) (hb j)
  obtain ⟨F,hF,hv'⟩ := divisorOfEquations (fun i => g ⁻¹ᵁ V i) b (fun y => ⟨y,hv y⟩) hb hh
  have hval (E : Prime W) (v : X.S.presheaf.stalk (g E.val))
      (h : LocalEquation D (g E.val) (algebraMap _ X.S.functionField v)) :
      g.stalkMap E.val v ≠ 0 ∧
      F E = (ord E (algebraMap _ W.S.functionField (g.stalkMap E.val v)) : ℝ) := by
    obtain ⟨O,hm,ho⟩ := h
    have hη' := ((genericPoint_specializes E.val).map g.continuous).mem_open O.isOpen hm
    obtain ⟨u,hu,hu'⟩ := restrict_ratio hx ⟨O,hη',ho⟩ ht
    have hu'' := restrict_unique (by simpa only [div_one] using hu :
      RestrictsFunction g (algebraMap _ X.S.functionField v) u) (restrict_germ g E.val v)
    refine ⟨fun h0 => hu' (by rw [hu'',h0,map_zero]),?_⟩
    rw [(hv' E.val).2 E (hv E.val),← hu'']
    exact congrArg Int.cast (order_agreement hx E ⟨_,hv _,ha _⟩ ⟨O,hm,ho⟩ ho.1
      (hr E.val) hu hu')
  refine ⟨F,⟨hd,hF,1,1,ht,one_ne_zero,fun E => ⟨a E.val,b E.val,⟨_,hv _,ha _⟩,
    hr _,hb _,by rw [one_mul]; exact (hv' E.val).2 E (hv E.val)⟩⟩,fun E => ?_,hval⟩
  obtain ⟨v,hv''⟩ := germ_of_order_nonneg hx (hv E.val) (a E.val) (fun P hP => by
    have h : (0 : ℝ) ≤ D P := he P
    rw [(ha E.val).2 P hP] at h
    exact_mod_cast h)
  obtain ⟨hn,h⟩ := hval E v (by rw [hv'']; exact ⟨_,hv _,ha _⟩)
  rw [Finsupp.zero_apply,h]
  exact_mod_cast Scheme.ord_algebraMap_nonneg hn

theorem orderLower (hw : IsNormal W.S) (E : Prime W)
    (v : W.S.presheaf.stalk E.val) (hv : v ≠ 0) {i n : ℕ}
    (hp : v^n ∈ (maximalIdeal (W.S.presheaf.stalk E.val)) ^ i) :
    (i : ℝ) ≤ (n : ℝ) * (ord E (algebraMap _ W.S.functionField v) : ℝ) := by
  have := primeStalkDVR hw E
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (W.S.presheaf.stalk E.val)
  rw [ht.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hp
  obtain ⟨w,hw'⟩ := hp
  have hw0 := right_ne_zero_of_mul (hw' ▸ pow_ne_zero n hv : t^i*w ≠ 0)
  have h : (i : ℤ) ≤ Scheme.ord (algebraMap _ W.S.functionField (v^n)) E.val := by
    rw [hw',map_mul,map_pow,Scheme.ord_mul (pow_ne_zero i
      (Scheme.algebraMap_functionField_ne_zero ht.ne_zero))
      (Scheme.algebraMap_functionField_ne_zero hw0),Scheme.ord_pow,
      Scheme.ord_algebraMap_irreducible ht,mul_one]
    exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hw0)
  rw [map_pow,Scheme.ord_pow] at h
  unfold ord
  exact_mod_cast h

theorem powerAlong (g : W.S ⟶ X.S) (f : X.S ⟶ Z.S)
    (x : W.S) {i : ℕ}
    (h : ∀ t ∈ maximalIdeal (Z.S.presheaf.stalk ((g ≫ f) x)),
      (g ≫ f).stalkMap x t ∈ (maximalIdeal (W.S.presheaf.stalk x)) ^ i)
    {v : X.S.presheaf.stalk (g x)} {n : ℕ}
    (hp : v^n ∈ (maximalIdeal _).map (f.stalkMap (g x)).hom) :
    (g.stalkMap x v)^n ∈ (maximalIdeal (W.S.presheaf.stalk x)) ^ i := by
  have hl : (maximalIdeal _).map (f.stalkMap (g x)).hom ≤
      ((maximalIdeal (W.S.presheaf.stalk x)) ^ i).comap (g.stalkMap x).hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    have hh := h t ht
    rw [Scheme.Hom.stalkMap_comp] at hh
    exact hh
  rw [← map_pow]
  exact hl hp

end BCHM.Session5

end

/-! Estimate the order of a point along a parametrized curve. A fixed
Cartier index and a uniform power of the equations of the reduced support
work after every further surjective model change. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV
open Session1 Session5
variable {k : Type u} [Field k] {W Y Z : Variety k}

private theorem compositeOrder {A B : Scheme.{u}} (g : A ⟶ B) (d : B ⟶ Z.S)
    (x : A) {i : ℕ}
    (h : ∀ t ∈ maximalIdeal (Z.S.presheaf.stalk (d (g x))),
      d.stalkMap (g x) t ∈ (maximalIdeal (B.presheaf.stalk (g x))) ^ i) :
    ∀ t ∈ maximalIdeal (Z.S.presheaf.stalk ((g ≫ d) x)),
      (g ≫ d).stalkMap x t ∈ (maximalIdeal (A.presheaf.stalk x)) ^ i := by
  have hle : (maximalIdeal _).map (g.stalkMap x).hom ≤ maximalIdeal _ := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    exact fun hu => hv (isUnit_of_map_unit (g.stalkMap x).hom v hu)
  intro t ht
  have hh := Ideal.mem_map_of_mem (g.stalkMap x).hom (h t ht)
  rw [Ideal.map_pow] at hh
  rw [Scheme.Hom.stalkMap_comp]
  exact Ideal.pow_right_mono hle i hh

private theorem sumOrder {C : Curve Y} {D : Curve Z} (h : C.T.S ≅ D.T.S)
    (w : Prime D.T →₀ ℕ) (F : Divisor C.T) (hf : 0 ≤ F) (n : ℕ)
    (hb : ∀ E ∈ w.support, (w E : ℝ) ≤ (n : ℝ) *
      F ⟨h.inv E.val,(coheight_eq_of_isOpenImmersion h.inv).trans E.property⟩) :
    ((w.sum (fun _ i => i) : ℕ) : ℝ) ≤ (n : ℝ) * F.sum (fun _ x => x) := by
  let l (E : Prime D.T) : Prime C.T :=
    ⟨h.inv E.val,(coheight_eq_of_isOpenImmersion h.inv).trans E.property⟩
  have hl : Function.Injective l := fun _ _ he =>
    Subtype.ext (h.inv.injective (congrArg Subtype.val he))
  have hs : w.support.image l ⊆ F.support := by
    intro P hp
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
    apply Finsupp.mem_support_iff.mpr
    intro he
    have hpos : (0 : ℝ) < w E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp hE))
    have hlt : (0 : ℝ) < (n : ℝ) * F (l E) := hpos.trans_le (hb E hE)
    rw [he,mul_zero] at hlt
    exact (lt_irrefl _ hlt)
  simp only [Finsupp.sum,Nat.cast_sum]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hsum : ∑ E ∈ w.support, F (l E) = ∑ P ∈ w.support.image l, F P :=
    (Finset.sum_image hl.injOn).symm
  exact hsum.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun P _ _ => hf P))

theorem boundPointOrder [IsAlgClosed k] (f : W.S ⟶ Z.S)
    (hw : IsNormal W.S) (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (T : Divisor W) (ht : QCartier T) (he : 0 ≤ T) (hb : support T = f ⁻¹' {z}) :
    ∃ e : ℕ, 0 < e ∧ ∀ (Y : Variety k) (a : Y.S ⟶ W.S), IsNormal Y.S →
      ProjectiveOver a → Function.Surjective a → ∀ S : Divisor Y, ProperRestriction a T S →
      ∀ (C : Curve Y) (D : Curve Z) (h : C.T.S ≅ D.T.S),
        C.f ≫ a ≫ f = h.hom ≫ D.f → ∀ m, pointOrder D z m → (m : ℝ) ≤ e * degree C S := by
  obtain ⟨r,hr,hT⟩ := ht
  have hs : support (r • T) = f ⁻¹' {z} := by
    have heq : (r • T).support = T.support := by
      ext P
      simp [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ne_zero.mpr hr.ne']
    simpa only [support,heq] using hb
  obtain ⟨n,hn,hpow⟩ := fibrePower hw hz hT (nsmul_nonneg he r) hs
  refine ⟨n*r,mul_pos hn hr,fun Y a hy _ ha S hS C D h hc m hm => ?_⟩
  let g := C.f ≫ a
  have hc' : g ≫ f = h.hom ≫ D.f := (Category.assoc _ _ _).trans hc
  have hη : g (genericPoint C.T.S) ∉ support (r • T) := by
    rw [hs]
    intro hm
    have he (x : C.T.S) : D.f (h.hom x) = z := by
      change (h.hom ≫ D.f) x ∈ ({z} : Set Z.S)
      rw [← hc']
      exact ((genericPoint_specializes x).map (g ≫ f).continuous).mem_closed hz hm
    obtain ⟨x,y,hxy⟩ := D.nonconstant
    obtain ⟨u,rfl⟩ := h.hom.surjective x
    obtain ⟨v,rfl⟩ := h.hom.surjective y
    exact hxy ((he u).trans (he v).symm)
  obtain ⟨F,hF,hpos,hval⟩ := traceEffective hw g hT (nsmul_nonneg he r) hη
  have hres := properRestricts ha hw (properNat hS r) hT
  have hCF := restrictCartierThrough hw hres (g := C.f) hF
  have hrc : RCartier S := by
    have h' := realSmul (realCartier hres.2.1) (r : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr.ne')] at h'
  have hd := (degreeRestriction C _ (realCartier hres.2.1) hy).2 F
    ⟨1,fun _ => 1,fun _ => r • S,fun _ => F,fun _ => hCF,by simp,by simp⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hy C hrc] at hd
  rw [Nat.cast_mul,mul_assoc,hd]
  obtain ⟨w,rfl,hord⟩ := hm
  refine sumOrder h w F hpos n (fun E hE => ?_)
  let P : Prime C.T := ⟨h.inv E.val,(coheight_eq_of_isOpenImmersion h.inv).trans E.property⟩
  have hP : h.hom P.val = E.val := by
    change h.hom (h.inv E.val) = E.val
    rw [← Scheme.Hom.comp_apply,h.inv_hom_id]
    rfl
  have he : D.f E.val = z := by
    by_contra h'
    exact Finsupp.mem_support_iff.mp hE ((hord E).1 h')
  have hmem : f (g P.val) = z := by
    change (g ≫ f) P.val = z
    rw [hc',Scheme.Hom.comp_apply,hP,he]
  have hlow : ∀ t ∈ maximalIdeal (Z.S.presheaf.stalk ((g ≫ f) P.val)),
      (g ≫ f).stalkMap P.val t ∈ (maximalIdeal (C.T.S.presheaf.stalk P.val)) ^ w E := by
    rw [hc']
    apply compositeOrder
    rw [hP]
    exact ((hord E).2 he).1
  obtain ⟨v,hv,hv'⟩ := hpow _ hmem
  obtain ⟨hv0,hvF⟩ := hval P v hv
  change (w E : ℝ) ≤ (n : ℝ) * F P
  rw [hvF]
  exact orderLower C.normal P _ hv0 (powerAlong g f P.val hlow hv')

end BCHM.NV
