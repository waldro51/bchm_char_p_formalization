module

public import BCHM.Session5.DesSlope
public import BCHM.Session5.InFrame
import BCHM.Session1.ChartClearing
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session1.RealDegree
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The spaces of sections seen on a prime divisor. We keep a rational
frame fixed at the generic point, so multiplication is strictly compatible
in all degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter Module
open scoped Classical Topology Pointwise
universe u
namespace BCHM.NV.Increment
open BB Session1 GeneralFibre
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S}
  {H : Divisor X} {G : Divisor Y} {t : X.F} {m : ℕ} {x : X.S}

lemma powerFrame (h : LocalEquation H x t) (m : ℕ) : LocalEquation (m • H) x (t^m) := by
  obtain ⟨O,ho,ht,he⟩ := h
  refine ⟨O,ho,pow_ne_zero _ ht,fun P hP => ?_⟩
  rw [Finsupp.smul_apply,nsmul_eq_mul,he P hP,ord,ord,Scheme.ord_pow]
  push_cast
  rfl

private lemma scalarRestricts (hk : f ≫ X.toSpec = Y.toSpec) (c : k) :
    RestrictsFunction f (algebraMap k X.F c) (algebraMap k Y.F c) := by
  let η := genericPoint Y.S
  let a := (Scheme.ΓSpecIso (.of k)).inv c
  refine ⟨X.S.presheaf.germ ⊤ (f η) trivial (X.toSpec.appTop a),
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _,?_⟩
  refine (f.germ_stalkMap_apply ⊤ η (Opens.mem_top _) (X.toSpec.appTop a)).trans ?_
  change _ = Y.S.germToFunctionField ⊤ (Y.toSpec.appTop a)
  rw [← hk,Scheme.Hom.comp_appTop]
  rfl

lemma powerRestricts {s : Y.F} (h : RestrictsFunction f t s) (m : ℕ) :
    RestrictsFunction f (t^m) (s^m) := by
  induction m with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ m ih => rw [pow_succ,pow_succ];exact restrict_mul ih h

lemma sections_eq (hx : IsNormal X.S) (H : Divisor X) (m : ℕ) :
    sections H m = sectionSpace hx (m • H) := by
  rw [← section_scale]
  unfold sections
  exact Submodule.span_eq (sectionSpace hx (m • H))

lemma scaled_section {z : X.F} :
    IsSection (m • H) ⊤ 1 z ↔ IsSection H ⊤ m z := by
  simp only [IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]

lemma sliceMap (hx : IsNormal X.S) (hk : f ≫ X.toSpec = Y.toSpec)
    (ht : LocalEquation H (f (genericPoint Y.S)) t) (m : ℕ) :
    ∃ φ : sectionSpace hx (m • H) →ₗ[k] Y.F, ∀ s,
      RestrictsFunction f (t^m*s.val) (φ s) := by
  have h (s : sectionSpace hx (m • H)) : ∃ z : Y.F, RestrictsFunction f (t^m*s.val) z := by
    obtain ⟨a,ha⟩ := multiplyGerm hx (Opens.mem_top _) (powerFrame ht m)
      (scaled_section.mp s.property)
    exact ⟨_,a,ha,rfl⟩
  choose φ hφ using h
  refine ⟨⟨⟨φ,?_⟩,?_⟩,hφ⟩
  · intro x y
    apply restrict_unique (hφ (x+y))
    obtain ⟨u,hu,hu'⟩ := hφ x
    obtain ⟨v,hv,hv'⟩ := hφ y
    exact ⟨u+v,by rw [map_add,hu,hv,Submodule.coe_add,mul_add],by
      erw [map_add,hu',hv']⟩
  intro c x
  change φ (c • x) = c • φ x
  apply restrict_unique (hφ _)
  rw [Submodule.coe_smul_of_tower,Algebra.smul_def,Algebra.smul_def,mul_left_comm]
  exact restrict_mul (scalarRestricts hk c) (hφ x)

def images (f : Y.S ⟶ X.S) (hk : f ≫ X.toSpec = Y.toSpec)
    (hx : IsNormal X.S) (ht : LocalEquation H (f (genericPoint Y.S)) t)
    (m : ℕ) : Submodule k Y.F := LinearMap.range (sliceMap hx hk ht m).choose

lemma mem_images {hk : f ≫ X.toSpec = Y.toSpec} {hx : IsNormal X.S}
    {ht : LocalEquation H (f (genericPoint Y.S)) t} {z : Y.F} :
    z ∈ images f hk hx ht m ↔ ∃ s, IsSection H ⊤ m s ∧ RestrictsFunction f (t^m*s) z := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s,scaled_section.mp s.property,(sliceMap hx hk ht m).choose_spec s⟩
  rintro ⟨s,hs,hz⟩
  exact ⟨⟨s,scaled_section.mpr hs⟩,restrict_unique ((sliceMap hx hk ht m).choose_spec _) hz⟩

variable {hk : f ≫ X.toSpec = Y.toSpec} {hx : IsNormal X.S}
  {ht : LocalEquation H (f (genericPoint Y.S)) t}

lemma images_mul {j : ℕ} {y z : Y.F} (hy : y ∈ images f hk hx ht m)
    (hz : z ∈ images f hk hx ht j) :
    y*z ∈ images f hk hx ht (m+j) := by
  obtain ⟨s,hs,hs'⟩ := mem_images.mp hy
  obtain ⟨u,hu,hu'⟩ := mem_images.mp hz
  refine mem_images.mpr ⟨s*u,sectionMul H ⊤ _ _ _ _ hs hu,?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact restrict_mul hs' hu'

lemma images_fg (hp : IsHProjective X.toSpec) :
    (images f hk hx ht m).FG := by
  have := finiteSections hx hp (m • H)
  unfold images
  exact Module.Finite.iff_fg.mp inferInstance

lemma images_section (h : InFrame f H t G) : images f hk hx ht m ≤ sections G m := by
  intro z hz
  obtain ⟨s,hs,hs'⟩ := mem_images.mp hz
  apply Submodule.subset_span
  change IsSection G ⊤ m z
  by_cases hn : z = 0
  · exact Or.inl hn
  refine (unroundedSectionTest _ _ _ _ hn).mpr fun Q _ => ?_
  obtain ⟨a,ha⟩ := frames_of_cartier h.1 (f Q.val)
  obtain ⟨b,hb,hb',he⟩ := h.2.2.2 Q a ha
  have hh := restrict_mul (powerRestricts hb m) hs'
  obtain ⟨g,hg,t0,_⟩ := h.2.2.1
  rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ t0)] at hh
  obtain ⟨u,hu⟩ := multiplyGerm hx (Opens.mem_top _) (powerFrame ha m) hs
  have hr := restrict_germ f Q.val u
  rw [hu] at hr
  have he' := restrict_unique hr hh
  have hu' : f.stalkMap Q.val u ≠ 0 := by
    intro hh
    rw [hh,map_zero] at he'
    exact mul_ne_zero (pow_ne_zero _ hb') hn he'.symm
  have hpos := Scheme.ord_algebraMap_nonneg hu'
  rw [he',Scheme.ord_mul (pow_ne_zero m hb') hn,Scheme.ord_pow,add_comm] at hpos
  rw [he]
  unfold ord
  exact_mod_cast hpos

lemma images_generator (h : InFrame f H t G) {s : X.F}
    (hs : IsSection H ⊤ 1 s) (y : Y.S) (he : GeneratesAt H 1 s (f y)) :
    ∃ z ∈ images f hk hx ht 1, RestrictsFunction f (t*s) z ∧ GeneratesAt G 1 z y := by
  obtain ⟨O,ho,hu⟩ := inverseFrame he
  have hη : f (genericPoint Y.S) ∈ O :=
    ((genericPoint_specializes y).map f.continuous).mem_open O.isOpen ho
  obtain ⟨z,hz,hz'⟩ := restrict_ratio hx (f := f) ⟨O,hη,hu⟩ h.2.2.1
  obtain ⟨V,hV,_,hv⟩ := h.order hx (inverseFrame he) hz hz'
  have hr : RestrictsFunction f (t*s) z⁻¹ := by
    simpa [div_eq_mul_inv,mul_comm] using restrict_inv hz hz'
  exact ⟨z⁻¹,mem_images.mpr ⟨s,hs,by rwa [pow_one]⟩,hr,inv_ne_zero hz',V,hV,fun Q hQ =>
    by simp [hv Q hQ,ord]⟩

lemma images_generated (h : InFrame f H t G) (ha : AffineSystem H) (y : Y.S) :
    ∃ z ∈ images f hk hx ht 1, GeneratesAt G 1 z y := by
  obtain ⟨s,O,ho,_,hs,_,hg⟩ := ha.2 (f y)
  obtain ⟨z,hz,_,hgen⟩ := images_generator (hk := hk) (hx := hx) (ht := ht)
    h hs y ((hg _).mp ho)
  exact ⟨z,hz,hgen⟩

end BCHM.NV.Increment
end

/-! The kernel is the one-step loss of sections. Every rational
function on the normalized prime is a quotient of two restricted
sections of the same degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter Module
open scoped Classical Topology Pointwise
universe u
namespace BCHM.NV.Increment
open BB Session1 GeneralFibre
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S}
  {H : Divisor X} {G : Divisor Y} {t : X.F} {m : ℕ} {P : Prime X}
  {hk : f ≫ X.toSpec = Y.toSpec} {hx : IsNormal X.S}
  {ht : LocalEquation H (f (genericPoint Y.S)) t}

lemma zero_order (hx : IsNormal X.S) (hP : f (genericPoint Y.S) = P.val)
    {a : X.F} {z : Y.F} (ha : a ≠ 0) (h : RestrictsFunction f a z) :
    z = 0 ↔ 1 ≤ ord P a := by
  obtain ⟨u,rfl,rfl⟩ := h
  have hu : u ≠ 0 := fun h => ha (by rw [h,map_zero])
  let p := (f.stalkMap (genericPoint Y.S)).hom
  have hu' : p u = 0 ↔ u ∈ IsLocalRing.maximalIdeal _ := by
    change p u = 0 ↔ ¬IsUnit u
    rw [← isUnit_map_iff p u]
    change p u = 0 ↔ ¬IsUnit (p u : Y.F)
    rw [isUnit_iff_ne_zero,not_not]
  refine hu'.trans ?_
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (f (genericPoint Y.S))) := by
    rw [hP];exact primeStalkDVR hx P
  unfold ord
  rw [← hP]
  exact Scheme.mem_maximalIdeal_iff_one_le_ord hu

lemma vanishing (hx : IsNormal X.S) (hP : f (genericPoint Y.S) = P.val)
    (ht : LocalEquation H (f (genericPoint Y.S)) t)
    {a : X.F} {z : Y.F} (ha : IsSection H ⊤ m a) (h : RestrictsFunction f (t^m*a) z) :
    z = 0 ↔ IsSection (m • H - P.divisor) ⊤ 1 a := by
  by_cases hn : a = 0
  · have h' : RestrictsFunction f (t^m*a) 0 := ⟨0,by simp [hn],map_zero _⟩
    exact iff_of_true (restrict_unique h h') (Or.inl hn)
  obtain ⟨O,ho,ht,he⟩ := powerFrame ht m
  have hp : P.val ∈ O := hP ▸ ho
  have e : z = 0 ↔ (1:ℝ) ≤ ord P a + (m • H) P := by
    rw [zero_order hx hP (mul_ne_zero ht hn) h,he P hp,ord,Scheme.ord_mul ht hn,add_comm]
    exact_mod_cast Iff.rfl
  rw [e,sectionOrder hn]
  constructor
  · intro hu Q
    by_cases hq : Q = P
    · rw [hq,Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same];linarith
    rw [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_of_ne hq,sub_zero]
    exact (sectionOrder hn).mp (scaled_section.mpr ha) Q
  intro h
  specialize h P
  rw [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same] at h
  linarith

lemma images_rank (hp : IsHProjective X.toSpec) (hP : f (genericPoint Y.S) = P.val) :
    (finrank k (images f hk hx ht m) : ℝ) = defect P.divisor (m • H - P.divisor) := by
  let A := sectionSpace hx (m • H)
  let B := sectionSpace hx (m • H - P.divisor)
  have ha : B ≤ A := by
    intro z hz
    by_cases hn : z = 0
    · exact Or.inl hn
    apply (sectionOrder hn).mpr
    intro Q
    have h := (sectionOrder (D := m • H - P.divisor) hn).mp hz Q
    rw [Finsupp.sub_apply] at h
    have : 0 ≤ P.divisor Q := by simp [Prime.divisor,Finsupp.single_apply];split <;> norm_num
    linarith
  let φ := (sliceMap hx hk ht m).choose
  have hker : LinearMap.ker φ = B.comap A.subtype := by
    ext z
    exact vanishing hx hP ht (scaled_section.mp z.property) ((sliceMap hx hk ht m).choose_spec z)
  have := finiteSections hx hp (m • H)
  have h := φ.finrank_range_add_finrank_ker
  rw [hker,(Submodule.comapSubtypeEquivOfLe ha).finrank_eq] at h
  unfold defect
  rw [sub_add_cancel,hZero_eq hx,hZero_eq hx,eq_sub_iff_add_eq]
  exact_mod_cast h

lemma images_quotient (hP : f (genericPoint Y.S) = P.val)
    (hs : Function.Surjective (f.stalkMap (genericPoint Y.S)))
    (ha : AffineSystem H) (y : Y.F) : ∃ (m : ℕ) (w : Y.F), w ≠ 0 ∧
    w ∈ images f hk hx ht m ∧ w*y ∈ images f hk hx ht m := by
  by_cases hy : y = 0
  · exact ⟨0,1,one_ne_zero,mem_images.mpr ⟨1,Or.inr (by simp [ord]),1,by simp,map_one _⟩,
      by simp [hy]⟩
  obtain ⟨u,hu⟩ := hs y
  have hu' : u ≠ 0 := fun h => hy (by rw [← hu,h,map_zero])
  let a := algebraMap _ X.S.functionField u
  have hn : a ≠ 0 := Scheme.algebraMap_functionField_ne_zero hu'
  have h₁ : 0 ≤ ord P a := by
    unfold ord
    rw [← hP]
    exact Scheme.ord_algebraMap_nonneg hu'
  obtain ⟨D,hD,_⟩ := principalExists a hn
  let T := D ⊓ 0
  have hT (Q) : T Q = min (ord Q a : ℝ) 0 := by
    change min (D Q) 0 = _
    rw [hD.2]
  have hT' : IntegralDiv T := fun Q => ⟨min (ord Q a) 0,by simp [hT]⟩
  obtain ⟨m,hm⟩ := ready.twist hx ha hT' {P}
  obtain ⟨s,hs',hss,he⟩ := hm P (Finset.mem_singleton_self P)
  have hs₁ : IsSection H ⊤ m s := by
    apply scaled_section.mp
    apply (sectionOrder hs').mpr
    intro Q
    have h := (sectionOrder hs').mp hss Q
    rw [Finsupp.add_apply,hT] at h
    linarith [min_le_right (ord Q a : ℝ) 0]
  have hs₂ : IsSection H ⊤ m (s*a) := by
    apply scaled_section.mp
    apply (sectionOrder (mul_ne_zero hs' hn)).mpr
    intro Q
    have h := (sectionOrder hs').mp hss Q
    rw [Finsupp.add_apply,hT] at h
    rw [ord,Scheme.ord_mul hs' hn,Int.cast_add]
    unfold ord at h
    linarith [min_le_left (Scheme.ord a Q.val : ℝ) 0]
  obtain ⟨v,hv⟩ := multiplyGerm hx (Opens.mem_top _) (powerFrame ht m) hs₁
  let w := f.stalkMap (genericPoint Y.S) v
  have hr : RestrictsFunction f (t^m*s) w := ⟨v,hv,rfl⟩
  refine ⟨m,w,fun hw => ?_,mem_images.mpr ⟨s,hs₁,hr⟩,mem_images.mpr ⟨s*a,hs₂,?_⟩⟩
  · have hz := (sectionOrder hs').mp ((vanishing hx hP ht hs₁ hr).mp hw) P
    rw [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same] at hz
    rw [Finsupp.add_apply,hT,min_eq_right (by exact_mod_cast h₁),add_zero] at he
    linarith
  rw [← mul_assoc]
  exact restrict_mul hr ⟨u,rfl,hu⟩

lemma images_clear (hP : f (genericPoint Y.S) = P.val)
    (hs : Function.Surjective (f.stalkMap (genericPoint Y.S)))
    (ha : AffineSystem H) (T : Submodule k Y.F) (hT : T.FG) :
    ∃ (b : ℕ) (w : Y.F), w ≠ 0 ∧ ∀ y ∈ T, w*y ∈ images f hk hx ht b := by
  obtain ⟨S,rfl⟩ := hT
  suffices h : ∃ (b : ℕ) (w : Y.F), w ≠ 0 ∧ w ∈ images f hk hx ht b ∧
      ∀ y ∈ S, w*y ∈ images f hk hx ht b by
    obtain ⟨b,w,hw,_,hy⟩ := h
    refine ⟨b,w,hw,fun y h => ?_⟩
    induction h using Submodule.span_induction with
    | mem y h => exact hy y h
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add];exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm];exact Submodule.smul_mem _ _ hx
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,mem_images.mpr ⟨1,Or.inr (by simp [ord]),1,by simp,map_one _⟩,
      by simp⟩
  | @insert y S hy ih =>
    obtain ⟨b,w,hw,hw',h⟩ := ih
    obtain ⟨m,v,hv,hv',h'⟩ := images_quotient (hk := hk) (hx := hx) (ht := ht) hP hs ha y
    refine ⟨b+m,w*v,mul_ne_zero hw hv,images_mul hw' hv',fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hZ
    · rw [mul_assoc];exact images_mul hw' h'
    rw [mul_right_comm];exact images_mul (h _ hZ) hv'

end BCHM.NV.Increment
end

/-! Eventual multiplication on the normalized prime bounds all of its
sections by the restricted system, with a fixed shift of the grading. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter Module
open scoped Classical Topology Pointwise
universe u
namespace BCHM.NV.Increment
open BB Session1 GeneralFibre
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S}
  {H : Divisor X} {G : Divisor Y} {t : X.F} {n : ℕ} {P : Prime X}

lemma lowerRanks {K : Type u} [Field K] [Algebra k K] (U V : ℕ → Submodule k K)
    {M b : ℕ} {w : K} (hw : w ≠ 0) (hU : ∀ m, (U m).FG)
    (hM : ∀ m ≥ M, V (m+1) ≤ U 1 * V m)
    (hm : ∀ z ∈ V M, w*z ∈ U b)
    (hmul : ∀ m, ∀ y ∈ U m, ∀ z ∈ U 1, y*z ∈ U (m+1))
    (m : ℕ) (hmb : b ≤ m) :
    finrank k (V (m-b+M)) ≤ finrank k (U m) := by
  have hw' (m : ℕ) : ∀ y ∈ V (m+M), w*y ∈ U (m+b) := by
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      rw [Nat.succ_add,Nat.succ_add]
      intro y hy
      refine Submodule.mul_induction_on (C := fun z => w*z ∈ U (m+b+1))
        (hM _ (Nat.le_add_left M m) hy) ?_ ?_
      · intro a ha z hz
        rw [mul_left_comm,mul_comm a]
        exact hmul _ _ (ih _ hz) _ ha
      intro a z ha hz
      rw [mul_add]
      exact add_mem ha hz
  let φ := LinearMap.codRestrict (U m)
    ((LinearMap.mulLeft k w).comp (V (m-b+M)).subtype)
    (fun z => by
      change w*z.val ∈ U m
      simpa only [Nat.sub_add_cancel hmb] using hw' (m-b) z.val z.property)
  have := Module.Finite.of_fg (hU m)
  exact LinearMap.finrank_le_finrank_of_injective (f := φ) (fun _ _ he =>
    Subtype.ext (mul_left_cancel₀ hw (congrArg Subtype.val he)))

set_option maxHeartbeats 600000 in
lemma primeDegree (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hy : IsNormal Y.S) (hq : IsHProjective Y.toSpec)
    (hk : f ≫ X.toSpec = Y.toSpec) (hP : f (genericPoint Y.S) = P.val)
    (hs : Function.Surjective (f.stalkMap (genericPoint Y.S)))
    (ha : AffineSystem H) (h : InFrame f H t G) (hg : AbsAmple G)
    (J : IntersectionForm Y n) : incrementLimit H P.divisor n (J.value (fun _ => G)) := by
  let U := images f hk hx h.2.2.1
  have hU (m) : (U m).FG := images_fg hp
  have hu (m) : U m ≤ sections G m := images_section h
  obtain ⟨M,hM⟩ := linear_system_generation hy hq (hU 1) (hu 1)
    (images_generated h ha)
  have hfg (m) : (sections G m).FG := by
    rw [sections_eq hy]
    exact Module.Finite.iff_fg.mp (finiteSections hy hq _)
  obtain ⟨b,w,hw,hm⟩ := images_clear (hk := hk) (hx := hx) (ht := h.2.2.1) hP hs ha
    (sections G M) (hfg M)
  have bound := lowerRanks U (sections G) hw hU hM hm
    (fun m _ hy _ hz => images_mul (hk := hk) (hx := hx) (ht := h.2.2.1) (m := m) (j := 1) hy hz)
  let v := (J.value (fun _ => G))
  let r := fun m : ℕ => (n.factorial:ℝ) * finrank k (sections G m)
  have hv : Tendsto (fun m : ℕ => r m / (m:ℝ)^n) atTop (𝓝 v) := by
    have h' := J.normalized _ h.2.1 hg
    have hh (m) : hZero (m • G) = finrank k (sections G m) := by
      rw [← section_scale];rfl
    simp_rw [hh] at h'
    exact h'
  have hu' : Tendsto (fun m : ℕ => (n.factorial:ℝ) *
      defect P.divisor (m • H - P.divisor)/(m:ℝ)^n) atTop (𝓝 v) := by
    have hl := growth_translate (f := fun m => r (m+M)) (shifted (f := r) hv M) b
    refine hl.squeeze' hv ?_ ?_
    · filter_upwards [eventually_ge_atTop b] with m hm
      rw [← images_rank (hk := hk) (hx := hx) (ht := h.2.2.1) hp hP]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bound m hm))
        (by positivity)) (by positivity)
    filter_upwards with m
    rw [← images_rank (hk := hk) (hx := hx) (ht := h.2.2.1) hp hP]
    have := Module.Finite.of_fg (hfg m)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Submodule.finrank_mono (hu m))) (by positivity))
      (by positivity)
  have hi : IntegralDiv P.divisor := by
    intro Q
    by_cases hq : Q = P
    · exact ⟨1,by simp [Prime.divisor,hq]⟩
    exact ⟨0,by simp [Prime.divisor,hq]⟩
  obtain ⟨c,hc,hc'⟩ := ready.perturb hx ha hi {P}
  let g := fun m : ℕ => (n.factorial : ℝ) * defect P.divisor (m • H - P.divisor)
  refine (growth_translate (f := g) hu' c).squeeze' (shifted (f := g) hu' c) ?_ ?_
  · filter_upwards [eventually_ge_atTop c] with m hm
    have hle := single_le hx hp hc (Finset.mem_singleton_self P) ((m-c) • H - P.divisor)
    rw [sub_eq_add_neg,add_add_add_comm,neg_add_cancel,add_zero,← add_smul,Nat.sub_add_cancel hm] at hle
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
  filter_upwards with m
  have hle := single_le hx hp hc' (Finset.mem_singleton_self P) (m • H)
  rw [← add_assoc,← add_smul,← sub_eq_add_neg] at hle
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)

end BCHM.NV.Increment
end
