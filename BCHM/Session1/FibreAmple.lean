module
public import BCHM.Session1.FibreWeil
import BCHM.Session1.IntegralChange
import BCHM.Session1.FrameRelations
import BCHM.Session1.Linear
import BCHM.Session1.CurveBounds
import BCHM.Session1.ProjectiveAmple
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective

/-! Relative positivity on the normalized fibre. Pulling back affine
nonvanishing opens works because the map to the total space is affine.
The frame computation extends the one for vertical curves to every power. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Generic
open Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k}
  {T : Variety Ω} {π : X.S ⟶ U.S} {F : Normalized π T}
  {D E : Divisor X} {G H : Divisor T}

private theorem sectionFramePower {m : ℕ} (hx : IsNormal X.S) {U : X.S.Opens} {x : X.S} (hxU : x ∈ U)
    {s a : X.F} (hs : s ≠ 0) (hs' : IsSection D U m s) (ha : LocalEquation D x a) :
    ∃ v : X.S.presheaf.stalk x, algebraMap _ X.S.functionField v = s*a^m ∧
      (IsUnit v ↔ GeneratesAt D m s x) := by
  obtain ⟨V, hv, ha, he⟩ := ha
  let W := U ⊓ V
  have hW : x ∈ W := ⟨hxU,hv⟩
  have : Nonempty W := ⟨⟨x,hW⟩⟩
  have eqn (P : Prime X) (hP : P.val ∈ W) :
      (ord P s : ℝ) + (↑m : ℝ)*D P = (ord P (s*a^m) : ℝ) := by
    rw [he P hP.2, ord, ord, ord, Scheme.ord_mul hs (pow_ne_zero _ ha),
      Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  obtain ⟨z, hz, _⟩ := regularInCodimensionOne hx W (s*a^m) (fun P hP => by
    have hh := (unroundedSectionTest D U _ _ hs).mp hs' P hP.1
    rw [eqn P hP] at hh
    exact_mod_cast hh)
  have hh := (X.S.algebraMap_germ_eq_germToFunctionField hW z).trans hz
  refine ⟨_, hh, ?_, ?_⟩
  · intro hu
    refine ⟨hs, X.S.basicOpen z, (X.S.mem_basicOpen z x hW).mpr hu, fun P hP => ?_⟩
    have hw := X.S.basicOpen_le z hP
    rw [eqn P hw, ← hz, ord]
    exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,hw⟩ : W) hP
  · rintro ⟨_, B, hb, hg⟩
    obtain ⟨v, hu, h'⟩ := germ_unit_of_order_zero hx (V := W ⊓ B) ⟨hW,hb⟩ _
      (mul_ne_zero hs (pow_ne_zero _ ha)) (fun P hP => by
        have h := hg P hP.2
        rw [eqn P hP.1] at h
        exact_mod_cast h)
    rwa [FaithfulSMul.algebraMap_injective _ _ (hh.trans h'.symm)]


private lemma field_affine (p : Spec (.of Ω) ⟶ U.S) : IsAffineHom p := by
  rw [isAffineHom_iff]
  intro V _
  by_cases h : Nonempty (p ⁻¹ᵁ V)
  · obtain ⟨x,hx⟩ := Classical.arbitrary (p ⁻¹ᵁ V)
    rw [show p ⁻¹ᵁ V = ⊤ from top_unique fun y _ => (Subsingleton.elim x y) ▸ hx]
    exact isAffineOpen_top _
  · rw [show p ⁻¹ᵁ V = ⊥ from bot_unique fun y hy => (h ⟨⟨y,hy⟩⟩).elim]
    exact isAffineOpen_bot _

lemma Normalized.affine (F : Normalized π T) : IsAffineHom F.map := by
  have := F.finite
  have := field_affine (point U F.i)
  have hj : IsAffineHom F.j := inferInstance
  have hp : IsAffineHom (pullback.fst π (point U F.i)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback π (point U F.i)).flip
      (field_affine (point U F.i))
  unfold Normalized.map
  infer_instance

lemma FieldMap.Weil.section (h : F.totalMap.Weil D G) {V : X.S.Opens}
    {s : X.F} {m : ℕ} (hs : s ≠ 0) (hs' : IsSection D V m s) :
    IsSection G (F.map ⁻¹ᵁ V) m (F.incl s) := by
  refine (unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr hs)).mpr fun Q hQ => ?_
  obtain ⟨P,e,hP,he⟩ := h Q
  have hv : P.val ∈ V := hP.2.1 ▸ (show F.totalMap.f Q.val ∈ V from hQ)
  have hnn := (unroundedSectionTest _ _ _ _ hs).mp hs' P hv
  change 0 ≤ (ord Q (F.totalMap.i s) : ℝ) + _ * G Q
  rw [he,hP.2.2 _ hs,Int.cast_mul,Int.cast_natCast,mul_left_comm (m : ℝ),← mul_add]
  exact mul_nonneg (Nat.cast_nonneg _) hnn

lemma FieldMap.Weil.generates (h : F.totalMap.Weil D G) (hx : IsNormal X.S)
    (hd : Cartier D) {V : X.S.Opens} {x : T.S} (hv : F.map x ∈ V)
    {s : X.F} {m : ℕ} (hs : s ≠ 0) (hs' : IsSection D V m s) :
    GeneratesAt G m (F.incl s) x ↔ GeneratesAt D m s (F.map x) := by
  obtain ⟨t,ht⟩ := frames_of_cartier hd (F.map x)
  obtain ⟨u,hu,eu⟩ := sectionFramePower hx hv hs hs' ht
  obtain ⟨v,hv',ev⟩ := sectionFramePower F.normal (U := F.map ⁻¹ᵁ V) (x := x)
    hv ((map_ne_zero _).mpr hs) (h.section hs hs') (h.equation ht)
  have he : F.map.stalkMap x u = v := by
    apply FaithfulSMul.algebraMap_injective _ T.S.functionField
    rw [compatible_stalk (f := F.map) (i := F.incl) F.generic, hu,map_mul,map_pow,hv']
  rw [← eu,← ev,← he]
  exact isUnit_map_iff (F.map.stalkMap x).hom _

def fibreBase (Ω : Type u) [Field Ω] : Variety Ω where
  S := Spec (.of Ω)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

abbrev toBase (T : Variety Ω) : T.S ⟶ (fibreBase Ω).S := T.toSpec

theorem FieldMap.Weil.ampleCartier (h : F.totalMap.Weil D G) (hx : IsNormal X.S)
    (ha : AmpleCartier π D) : AmpleCartier (toBase T) G := by
  have := F.affine
  refine ⟨h.cartier ha.1,fun W x hxW => ?_⟩
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π (F.map x) ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m,s,A,hm,hs,hxA,ha',he⟩ := ha.2 ⟨V,hV⟩ (F.map x) hv
  have hs0 := ((he _).mp hxA).2.1
  have hv' (y : T.S) : π (F.map y) ∈ V := by rw [F.constant y x]; exact hv
  refine ⟨m,F.incl s,F.map ⁻¹ᵁ A,hm,?_,hxA,ha'.preimage _,fun y => ?_⟩
  · rcases h.section hs0 hs with hz|hs'
    · exact Or.inl hz
    exact Or.inr fun Q _ => hs' Q (hv' _)
  have hw : toBase T y ∈ W.1 := by
    rw [show toBase T y = toBase T x from Subsingleton.elim (T.toSpec y) (T.toSpec x)]
    exact hxW
  change F.map y ∈ A ↔ _
  rw [he, and_iff_right (hv' y),and_iff_right hw,
    h.generates hx ha.1 (V := π ⁻¹ᵁ V) (x := y) (hv' y) hs0 hs]

variable {L : Divisor X →ₗ[ℝ] Divisor T}

lemma Normalized.projective (F : Normalized π T) : ProjectiveOver (toBase T) :=
  ⟨F.proj, Category.comp_id _⟩

lemma Normalized.real (hw : ∀ A, F.totalMap.Weil A (L A)) (hd : RCartier D) :
    RCartier (L D) := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  exact ⟨n,c,fun i => L (A i),fun i => (hw _).cartier (hA i),by simp [map_sum]⟩

lemma Normalized.ample (hw : ∀ A, F.totalMap.Weil A (L A)) (hx : IsNormal X.S)
    (hd : Ample π D) : Ample (toBase T) (L D) := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  exact ⟨n,c,fun i => L (A i),fun i => ⟨(hA i).1,(hw _).ampleCartier hx (hA i).2⟩,
    by simp [map_sum]⟩

lemma Normalized.absolute (hw : ∀ A, F.totalMap.Weil A (L A)) (hx : IsNormal X.S)
    (hd : Ample π D) : AbsAmple (L D) :=
  ⟨_,_,show IsIso (𝟙 (Spec (.of Ω))) from inferInstance,F.projective,
    Normalized.ample hw hx hd⟩

lemma Normalized.big (hw : ∀ A, F.totalMap.Weil A (L A)) (hx : IsNormal X.S)
    (hd : Big π D) : AbsBig (L D) := by
  obtain ⟨A,ha,h⟩ := hd
  exact ⟨_,Normalized.absolute hw hx ha,(hw _).mono (hw _) h⟩

lemma Normalized.nef [IsAlgClosed Ω] (hw : ∀ A, F.totalMap.Weil A (L A))
    (hx : IsNormal X.S) (hπ : ProjectiveOver π) (hd : Nef π D) : AbsNef (L D) := by
  refine ⟨Normalized.real hw hd.1,fun C => ?_⟩
  have hv : C.Vertical (toBase T) := fun x y => Subsingleton.elim (T.toSpec _) (T.toSpec _)
  have pos (B : Divisor T) (hb : Ample (toBase T) B) : 0 < degree C B := by
    obtain ⟨n,c,A,hA,rfl⟩ := hb
    rw [degree_sum F.normal C _ _ (fun i => realSmul (realCartier (hA i).2.1) (c i))]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    rw [degree_smul F.normal C (realCartier (hA i).2.1)]
    exact mul_pos (hA i).1 (ample_degree F.normal (hA i).2 hv)
  by_contra! hn
  obtain ⟨A,ha,_⟩ := effectiveAmple hx hπ
  have hp := pos _ (Normalized.ample hw hx (ampleOfCartier ha))
  let t := -degree C (L D) / degree C (L A)
  have ht : 0 < t := div_pos (neg_pos.mpr hn) hp
  have hc := pos _ (Normalized.ample hw hx (hd.2 _ (ampleOfCartier ha) t ht))
  rw [map_add,map_smul,linearDegree F.normal C _ _ _ (Normalized.real hw hd.1)
    (realCartier ((hw _).cartier ha.1)),show t * degree C (L A) = -degree C (L D) from
    div_mul_cancel₀ _ hp.ne', add_neg_cancel] at hc
  exact lt_irrefl _ hc

end BCHM.Generic
end
