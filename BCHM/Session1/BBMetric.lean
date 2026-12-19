module

public import BCHM.Session1.BBApproximate
public import BCHM.Session1.BBPointModel
public import BCHM.Session1.BBRegularFrame
public import BCHM.Session1.BBRestriction
public import BCHM.Types.Quotient
import BCHM.Session1.BBDegree
import BCHM.Session1.BBSections
import BCHM.Session1.ChartClearing
import BCHM.Session1.FrameRelations
import BCHM.Session1.Linear
import BCHM.Session1.PrincipalDegree
import BCHM.Session1.RealDegree
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Pulling back to the normalized blowup and descending its sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.BB
open Session1 Bounded.Generation
variable {k : Type u} [Field k] {X Y : Variety k} {H : Divisor X}
    {F E : Divisor Y} {x : X.S} {g : X.F}

def PullFrames (a : Modification Y X) (H : Divisor X) (F : Divisor Y) : Prop :=
  ∀ z : X.S, ∃ (V : X.S.Opens) (f : X.F), z ∈ V ∧ f ≠ 0 ∧
    (∀ P : Prime X, P.val ∈ V → H P = (ord P f : ℝ)) ∧
    (∀ P : Prime Y, a.f P.val ∈ V → F P = (ord P (a.pull f) : ℝ))

theorem pullRestriction (a : Modification Y X) (hx : IsNormal X.S)
    (hh : Cartier H) (hf : Cartier F) (h : PullFrames a H F) :
    RestrictsCartier a.f H F := by
  obtain ⟨U,t,hU,ht,he,_⟩ := h (a.f (genericPoint Y.S))
  have ht' : LocalEquation H (a.f (genericPoint Y.S)) t := ⟨U,hU,ht,he⟩
  refine ⟨hh,hf,t,a.pull t,ht',(map_ne_zero_iff _ a.pull.injective).mpr ht,fun P => ?_⟩
  obtain ⟨V,f,hV,hf,hf',hF⟩ := h (a.f P.val)
  have hη := (genericPoint_specializes P.val).mem_open (a.f ⁻¹ᵁ V).isOpen hV
  obtain ⟨s,hs,hs'⟩ := restrict_ratio hx ⟨V,hη,hf,hf'⟩ ht'
  refine ⟨f,s,⟨V,hV,hf,hf'⟩,hs,hs',?_⟩
  obtain ⟨u,hu,rfl⟩ := hs
  have hu' := Resolution.stalk_comm a (genericPoint Y.S) u
  rw [hu,map_div₀] at hu'
  have h1 : a.pull f/a.pull t = a.f.stalkMap (genericPoint Y.S) u := by
    simpa [RingHom.algebraMap_toAlgebra] using hu'
  rw [← h1,mul_div_cancel₀ _ ((map_ne_zero_iff _ a.pull.injective).mpr ht)]
  exact hF P hV

theorem absolutePolar (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (ha : AbsAmple H) (hh : Cartier H) (hf : Cartier F) (h : PullFrames a H F)
    (hE : AmpleCartier a.f (-E)) :
    ∃ N : ℕ, AbsAmple (N • F - E) := by
  obtain ⟨T,π,ht,hπ,hH⟩ := ha
  have := isProper_of_isProjectiveMorphism _ hπ.1
  have hA := Resolution.ample_cartier _ hh hH
  obtain ⟨m,hm,hA⟩ := affinePower ht hA
  have chart (y : Y.S) :
      ∃ (B : Y.S.Opens) (l M : ℕ), y ∈ B ∧ IsAffineOpen B ∧ 0 < l ∧
        ∀ N ≥ M, ∃ s : Y.F, IsSection (N • F - E) ⊤ l s ∧
          ∀ z, z ∈ B ↔ GeneratesAt (N • F - E) l s z := by
    obtain ⟨t,V,hV,ht0,hts,hv,htg⟩ := hA.2 (a.f y)
    obtain ⟨n,r,B,hn,hr,hB,hb,hrg⟩ := hE.2 ⟨V,hv⟩ y hV
    have hr0 := ((hrg _).mp hB).2.1
    have ht' : IsSection H ⊤ m t := by
      rw [unroundedSectionTest _ _ _ _ ht0] at hts ⊢
      simpa [Finsupp.smul_apply,nsmul_eq_mul] using hts
    obtain ⟨hs,hgen⟩ := Resolution.pull_section a hx hy H F ⊤ m t ht0 ht' h
    have he (z : Y.S) : z ∈ a.f ⁻¹ᵁ V ↔
        z ∈ a.f ⁻¹ᵁ ⊤ ∧ GeneratesAt F m (a.pull t) z := by
      rw [show z ∈ a.f ⁻¹ᵁ V ↔ a.f z ∈ V from Iff.rfl,htg, hgen z trivial]
      rw [and_iff_right (show z ∈ a.f ⁻¹ᵁ ⊤ from trivial)]
      simp [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul]
    obtain ⟨M,hM⟩ := Resolution.extend_product F (-E) hf _ _ B m n hm hn _ r
      ((map_ne_zero_iff _ a.pull.injective).mpr ht0) hr0 hs hr he hrg
    refine ⟨B,m*n,M,hB,hb,Nat.mul_pos hm hn,fun N hN => ?_⟩
    obtain ⟨s,hs,hb⟩ := hM N hN
    rw [sub_eq_add_neg,add_comm]
    exact ⟨s,hs,fun z => (hb z).trans (and_iff_right trivial)⟩
  choose B l M hB hb hl hloc using chart
  have := Y.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => (B y : Set Y.S))
    (fun y => (B y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hB y⟩)
  let N := s.sup M
  have hp : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,by rw [Category.assoc,hπ.2,a.projective.2]⟩
  refine ⟨N,T,a.f ≫ π,ht,hp,ampleOfCartier ⟨?_,?_⟩⟩
  · rw [sub_eq_add_neg]
    exact cartier_add (cartier_nat hf _) hE.1
  intro U y hu
  obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  obtain ⟨f,hf,hf'⟩ := hloc z N (Finset.le_sup hz)
  refine ⟨l z,f,B z,hl z,?_,hy,hb z,fun w => ?_⟩
  · exact hf.imp_right fun h P _ => h P trivial
  · have hh : (a.f ≫ π) w = (a.f ≫ π) y := T.toSpec.homeomorph.injective (Subsingleton.elim _ _)
    rw [hf',hh,and_iff_right hu]

private theorem pushSection (a : Modification Y X) (hx : IsNormal X.S)
    (h : PullFrames a H F) (he : 0 ≤ E)
    {n d : ℕ} {s : Y.F} (hs : IsSection (n • F - d • E) ⊤ 1 s) :
    IsSection (n • H) ⊤ 1 (a.pull.symm s) := by
  by_cases hs0 : s = 0
  · exact Or.inl (by rw [hs0,map_zero])
  have hs' := (map_ne_zero_iff _ a.pull.symm.injective).mpr hs0
  rw [unroundedSectionTest _ _ _ _ hs0] at hs
  rw [unroundedSectionTest _ _ _ _ hs']
  intro P _
  obtain ⟨y,hy⟩ := Resolution.surjective a P.val
  have hy' : Order.coheight (a.f y) = 1 := by rw [hy,P.property]
  let Q : Prime Y := ⟨y,Resolution.coheight_one a hx y hy'⟩
  have hord (t : X.F) : ord Q (a.pull t) = ord P t := by
    change Y.S.ord (a.pull t) y = _
    rw [Resolution.ord_pull a hx y hy',hy];rfl
  obtain ⟨V,f,hV,_,h1,h2⟩ := h P.val
  have hQ : F Q = H P := by
    rw [h2 Q (by change a.f y ∈ V; rw [hy]; exact hV),h1 _ hV,hord]
  have hz := hs Q trivial
  rw [← hord,RingEquiv.apply_symm_apply,Finsupp.smul_apply,← hQ,← Finsupp.smul_apply]
  simp only [Finsupp.sub_apply,Nat.cast_one,one_mul] at hz ⊢
  exact hz.trans (add_le_add_right (sub_le_self _ ((show 0 ≤ d • E from nsmul_nonneg he _) Q)) _)

def pushedSystem (a : Modification Y X) (F E : Divisor Y) (n d : ℕ) (g : X.F)
    (z : X.S) : Set (X.S.presheaf.stalk z) :=
  { r | ∃ s : Y.F, IsSection (n • F - d • E) ⊤ 1 s ∧
      algebraMap _ X.S.functionField r = g^n * a.pull.symm s }

private theorem sectionCoefficient (hx : IsNormal X.S) {z : X.S} {u : X.F}
    (hg : LocalEquation H z g) (hu : IsSection H ⊤ 1 u) :
    ∃ r : X.S.presheaf.stalk z, algebraMap _ X.S.functionField r = g*u := by
  by_cases hu0 : u = 0
  · exact ⟨0,by simp [hu0]⟩
  obtain ⟨V,hV,hg0,he⟩ := hg
  apply germ_of_order_nonneg hx hV
  intro P hP
  have hh := (unroundedSectionTest _ _ _ _ hu0).mp hu P trivial
  rw [Nat.cast_one,one_mul,he P hP,add_comm,← Int.cast_add] at hh
  rw [ord, Scheme.ord_mul hg0 hu0]
  exact_mod_cast hh

set_option maxHeartbeats 800000 in
private theorem systemFibre (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : PullFrames a H F) (he : 0 ≤ E) (hframe : PointFrames a x E)
    {n d : ℕ} (hfree : Free (n • F - d • E)) (hg : LocalEquation H x g)
    (hpg : ∀ y : Y.S, a.f y = x → LocalEquation F y (a.pull g))
    (y : Y.S) (hyx : a.f y = x) :
    ∃ b : Y.S.presheaf.stalk y, b ≠ 0 ∧
      ((IsLocalRing.maximalIdeal (X.S.presheaf.stalk (a.f y)))^d).map (a.f.stalkMap y).hom =
        Ideal.span {b} ∧
      (Ideal.span (pushedSystem a F E n d g (a.f y))).map (a.f.stalkMap y).hom =
        Ideal.span {b} := by
  subst x
  let φ := (a.f.stalkMap y).hom
  let ρ := algebraMap (Y.S.presheaf.stalk y) Y.S.functionField
  obtain ⟨b,hb,hb',hmap,_⟩ := hframe y
  let L := n • F - d • E
  let t := (a.pull g)^n * ((ρ b)^d)⁻¹
  have ht : LocalEquation L y t := frame_mul (frame_power (hpg _ rfl) n)
    (frame_inv (frame_power hb' d))
  have hprod (r : X.S.presheaf.stalk (a.f y)) (s : Y.F)
      (hr : algebraMap _ X.S.functionField r = g^n * a.pull.symm s)
      (v : Y.S.presheaf.stalk y) (hv : ρ v = t*s) : φ r = b^d * v := by
    apply (IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField)
    change ρ (φ r) = ρ (b^d*v)
    rw [← show a.pull (algebraMap _ X.S.functionField r) = ρ (φ r) from Resolution.stalk_comm a y r,
      hr,map_mul,map_pow,RingEquiv.apply_symm_apply,map_mul,map_pow,hv]
    have hb' : ρ b ≠ 0 := Scheme.algebraMap_functionField_ne_zero hb
    unfold t
    field_simp
  refine ⟨b^d,pow_ne_zero d hb,?_,le_antisymm ?_ ?_⟩
  · rw [Ideal.map_pow,hmap rfl,Ideal.span_singleton_pow]
  · rw [Ideal.map_le_iff_le_comap,Ideal.span_le]
    rintro r ⟨s,hs,hr⟩
    obtain ⟨v,hv⟩ := sectionCoefficient hy ht hs
    exact Ideal.mem_span_singleton.mpr ⟨v,hprod r s hr v hv⟩
  obtain ⟨s,hs,hgen⟩ := hfree y
  obtain ⟨r,hr⟩ := sectionCoefficient hx (frame_power hg n) (pushSection a hx h he hs)
  obtain ⟨v,hv,hv'⟩ := ratio_unit hy ht (generatorFrame hgen)
  rw [div_inv_eq_mul] at hv'
  rw [← Ideal.span_singleton_mul_right_unit hv,← hprod r s hr v hv',Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨s,hs,hr⟩)

theorem jetsOfFree [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AbsAmple H) (hh : Cartier H) {D : Divisor X} {f : X.F} (hf : LocalEquation D x f)
    (hc : IsClosed ({x} : Set X.S)) (r : ℚ) (hr : 0 < r)
    (a : Modification Y X) (hy : IsNormal Y.S) (h : PullFrames a H F)
    (he : 0 ≤ E) (hframe : PointFrames a x E)
    (n d : ℕ) (hn : 0 < n) (hnd : (n : ℚ)*r < d) (hfree : Free (n • F - d • E)) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ u, LocalEquation (D + m • H) x u ∧
      ∀ t : X.S.presheaf.stalk x, ∃ (s : X.F) (v : X.S.presheaf.stalk x),
        IsSection (D + m • H) ⊤ 1 s ∧ algebraMap _ X.S.functionField v = u*s ∧
        v-t ∈ IsLocalRing.maximalIdeal _ ^ (⌊(m : ℚ)*r⌋₊ + b) := by
  obtain ⟨V,g,hV,hg,hg',hpg⟩ := h x
  have h1 : LocalEquation H x g := ⟨V,hV,hg,hg'⟩
  have h2 : ∀ y : Y.S, a.f y = x → LocalEquation F y (a.pull g) :=
    fun y hy => ⟨a.f ⁻¹ᵁ V,show a.f y ∈ V from hy.symm ▸ hV,
      (map_ne_zero_iff _ a.pull.injective).mpr hg,hpg⟩
  let S := pushedSystem a F E n d g
  have h3 : S x ⊆ coefficients x (n • H) (g^n) := by
    rintro _ ⟨s,hs,hr⟩
    exact ⟨a.pull.symm s,pushSection a hx h he hs,hr⟩
  apply jetsByReduction hx hp ha hh hf h1 hc r hr n d hn hnd (S x) h3 _ b
  exact reductionOver a x d S (systemFibre a hx hy h he hframe hfree h1 h2)

end BCHM.BB
end

/-! The exceptional intersection is the order at the centre.
From the point slope obtain free systems on the normalized blowup. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB
open Session1 Bounded.Generation
variable {k : Type u} [Field k] {X Y : Variety k} {H : Divisor X}
    {F E : Divisor Y} {x : X.S}

private theorem orderGreatest (C : Curve Y) (P : Prime C.T) (t : C.T.S.presheaf.stalk P.val)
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

private theorem pullDegreeVertical [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (C : Curve Y) (hv : C.Vertical a.f) (h : RestrictsCartier a.f H F) :
    degree C F = 0 := by
  have hr : RestrictsCartier (C.f ≫ a.f) H 0 := by
    obtain ⟨t,ht⟩ := frames_of_cartier h.1 ((C.f ≫ a.f) (genericPoint C.T.S))
    refine ⟨h.1, (restrict_zero C.f).2.1,t,1,ht,one_ne_zero,fun P =>
      ⟨t,1,?_,?_,one_ne_zero,by simp [ord]⟩⟩
    · rw [show (C.f ≫ a.f) P.val = (C.f ≫ a.f) (genericPoint C.T.S) from hv _ _]
      exact ht
    · refine ⟨1,?_,map_one ((C.f ≫ a.f).stalkMap _).hom⟩
      rw [map_one,div_self ht.choose_spec.2.1]
  rw [curveDegree hy C (restrictCartierThrough hx h hr)]
  simp

abbrev pushCurve (a : Modification Y X) (C : Curve Y) (h : ¬ C.Vertical a.f) : Curve X where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := C.f ≫ a.f
  overK := by rw [Category.assoc,a.projective.2,C.overK]
  nonconstant := by unfold Curve.Vertical at h; push Not at h;exact h

private theorem pullDegree [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (C : Curve Y) (hv : ¬ C.Vertical a.f) (h : RestrictsCartier a.f H F) :
    degree C F = degree (pushCurve a C hv) H := by
  obtain ⟨D,hd⟩ := restrictCartier_exists hx (pushCurve a C hv).f h.1
  rw [curveDegree hy C (restrictCartierThrough hx h hd),curveDegree hx _ hd]

set_option maxHeartbeats 1000000 in
private theorem exceptionalOrder [IsAlgClosed k] (a : Modification Y X) (hy : IsNormal Y.S)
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

private theorem scaledDegree [IsAlgClosed k] (hy : IsNormal Y.S) (C : Curve Y)
    (hF : Cartier F) (hE : Cartier E) (m d : ℕ) :
    degree C (m • F - d • E) = m * degree C F - d * degree C E := by
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,sub_eq_add_neg,
    ← neg_smul,linearDegree hy _ _ E _ (realSmul (realCartier hF) _) (realCartier hE),
    degree_smul hy _ (realCartier hF),neg_mul,sub_eq_add_neg]

private theorem nefBySlope [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (ha : AbsAmple H) (hh : Cartier H)
    (hf : Cartier F) (hp : PullFrames a H F)
    (hcl : IsClosed ({x} : Set X.S)) (hE : Cartier E) (h : PointFrames a x E)
    (N : ℕ) (hN : AbsAmple (N • F - E))
    (c : ℝ) (hc : ∀ (C : Curve X) (m : ℕ), NV.Meets C x → NV.pointOrder C x m →
      c*m ≤ degree C H) (m d : ℕ) (hd : (d : ℝ) ≤ m*c) :
    AbsNef (m • F - d • E) := by
  have hres := pullRestriction a hx hh hf hp
  refine ⟨realCartier (cartier_sub (cartier_nat hf _) (cartier_nat hE _)),fun C => ?_⟩
  rw [scaledDegree hy C hf hE]
  by_cases hv : C.Vertical a.f
  · have hz := pullDegreeVertical a hx hy C hv hres
    have h1 := positiveAmple hy hN C
    rw [← one_smul ℕ E,scaledDegree hy C hf hE,hz,mul_zero,Nat.cast_one,one_mul] at h1
    rw [hz,mul_zero]
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
  rw [pullDegree a hx hy C hv hres]
  obtain ⟨e,he,he',he0⟩ := exceptionalOrder a hy hcl hE h C hv
  have h2 : c*e ≤ degree (pushCurve a C hv) H := by
    by_cases hmem : NV.Meets (pushCurve a C hv) x
    · exact hc _ _ hmem he
    rw [he0 hmem,Nat.cast_zero,mul_zero]
    exact (positiveAmple hx ha _).le
  rw [he',sub_nonneg]
  exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg e)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))

theorem freeBySlope [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (ha : AbsAmple H) (hh : Cartier H)
    (hf : Cartier F) (hp : PullFrames a H F)
    (hcl : IsClosed ({x} : Set X.S)) (hE : Cartier E) (h : PointFrames a x E)
    (hrel : AmpleCartier a.f (-E)) (r : ℚ) (hr : 0 < r)
    (c : ℝ) (hlt : (r : ℝ) < c)
    (hc : ∀ (C : Curve X) (m : ℕ), NV.Meets C x → NV.pointOrder C x m →
      c*m ≤ degree C H) :
    ∃ n d : ℕ, 0 < n ∧ (n : ℚ)*r < d ∧ Free (n • F - d • E) := by
  obtain ⟨N,hN⟩ := absolutePolar a hx hy ha hh hf hp hrel
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc' := hr'.trans hlt
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (N*(r : ℝ)/(c-r)))
  have hm0 : 0 < m := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hm)
  have hm1 := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right _ _).trans_lt hm)
  let d := ⌊(m : ℝ)*c⌋₊
  have hd : (d : ℝ) ≤ m*c := Nat.floor_le (by positivity)
  have hlt' : ((N+m : ℕ) : ℚ)*r < (d+1 : ℕ) := by
    have hlt : ((N+m : ℕ) : ℝ)*r < (d+1 : ℕ) := by
      push_cast
      linarith only [hm1,show (m : ℝ)*c < d+1 from Nat.lt_floor_add_one _]
    exact_mod_cast hlt
  have hn := nefBySlope a hx hy ha hh hf hp hcl hE h N hN c hc m d hd
  have hp' : AbsAmple ((N+m) • F - (d+1) • E) := by
    rw [add_smul,add_smul,one_smul,
      show N • F + m • F - (d • E + E) = (N • F - E) + (m • F - d • E) by abel]
    obtain ⟨T,π,hT,hπ,hA⟩ := hN
    exact ⟨T,π,hT,hπ,ampleAddNef π hπ hy _ _ hA
      ((nefCurveCriterion π hπ hy _ hn.1).mpr (fun C _ => hn.2 C))⟩
  have hcart := cartier_sub (cartier_nat hf (N+m)) (cartier_nat hE (d+1))
  have hc0 := (restrict_zero a.f).2.1
  obtain ⟨l,hl,hfree⟩ := ((eventually_gt_atTop 0).and (eventualFree hy hp' hcart hc0)).exists
  refine ⟨l*(N+m),l*(d+1),Nat.mul_pos hl (by omega),?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact mul_lt_mul_of_pos_left hlt' (Nat.cast_pos.mpr hl)
  rw [sub_zero,smul_sub,← mul_smul,← mul_smul] at hfree
  exact hfree

end BCHM.BB
end
