module

public import BCHM.Session1.SystemsIncidenceTaylor
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session2.DilutionChoice
import BCHM.Session4.FibreDimensions
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Algebra.BigOperators.Fin

/-! A polynomial on the affine line with freely generating coefficients
has order at most its degree along all boundary strata. Scaling the
constant coefficient lets the divisor miss any prescribed finite set. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open Session1 Dilution
variable {k : Type u} [Field k] {X : Variety k} {d l p : ℕ} {D H : Divisor X}
attribute [local instance] Variety.scalars

def polynomial (X : Variety k) (s : Fin (l+1) → X.F) : (line X).F :=
  ∑ i, dominantFunctionFieldMap (proj X) (s i) * coordField X ^ i.val

def evalAt (X : Variety k) (y : (line X).S)
    (v : Fin (l+1) → X.S.presheaf.stalk (proj X y)) : (line X).S.presheaf.stalk y :=
  ∑ i, (proj X).stalkMap y (v i) * coordAt X y ^ i.val

theorem eval_frame {s : Fin (l+1) → X.F} {y : (line X).S} {t : X.F}
    (v : Fin (l+1) → X.S.presheaf.stalk (proj X y))
    (hv : ∀ i, algebraMap (X.S.presheaf.stalk (proj X y)) X.S.functionField (v i) = s i * t) :
    algebraMap ((line X).S.presheaf.stalk y) (line X).S.functionField (evalAt X y v) =
      polynomial X s * dominantFunctionFieldMap (proj X) t := by
  simp only [evalAt,polynomial,map_sum,map_mul,map_pow,coord_germ,← Graphs.dominant_stalk,
    hv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem unit_avoids (x : X.S) {a : X.S.presheaf.stalk x} (hu : IsUnit a)
    (he : LocalEquation H x (algebraMap _ X.S.functionField a)) : x ∉ support H := by
  obtain ⟨V,hx,_,ht⟩ := he
  intro h
  obtain ⟨P,hp,hP⟩ := Set.mem_iUnion₂.mp h
  have hs : P.val ⤳ x := specializes_iff_mem_closure.mpr hP
  have e : algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
      (X.S.presheaf.stalkSpecializes hs a) = algebraMap _ X.S.functionField a := by
    obtain ⟨W,hw,b,rfl⟩ := X.S.presheaf.exists_germ_eq a
    have : Nonempty W := ⟨⟨_,hw⟩⟩
    rw [← CommRingCat.comp_apply,TopCat.Presheaf.germ_stalkSpecializes,
      X.S.algebraMap_germ_eq_germToFunctionField hw,
      X.S.algebraMap_germ_eq_germToFunctionField (hs.mem_open W.isOpen hw)]
  exact Finsupp.mem_support_iff.mp hp (by
    rw [ht _ (hs.mem_open V.isOpen hx),← e,ord,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (X.S.presheaf.stalkSpecializes hs).hom),
      Int.cast_zero])

theorem generates_of_avoids {s : X.F} (hp : Principal (H-D) s)
    {x : X.S} (hx : x ∉ support H) : GeneratesAt D 1 s x := by
  have hc : IsClosed (support H) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨hp.1,⟨_,hc.isOpen_compl⟩,hx,fun P hP => ?_⟩
  have hn : H P = 0 := Finsupp.notMem_support_iff.mp fun h =>
    hP (Set.mem_iUnion₂.mpr ⟨P,h,subset_closure (Set.mem_singleton _)⟩)
  rw [← hp.2,Finsupp.sub_apply,hn,Nat.cast_one,one_mul,sub_add_cancel]

def Family (M : FreeSystem X) (s : Fin (l+1) → X.F) : Prop :=
  (∀ i, s i ∈ M.V ∧ s i ≠ 0) ∧ ∀ x : X.S, ∃ i, GeneratesAt M.D 1 (s i) x

theorem chooseFamily [IsAlgClosed k] (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = d)
    (hl : d ≤ l) (M : FreeSystem X) (S : Finset X.S) :
    ∃ s : Fin (l+1) → X.F, Family M s ∧ ∀ x ∈ S, GeneratesAt M.D 1 (s 0) x := by
  let p (_ : Fin (l+1)) (H : Divisor X) :=
    (∃ s ∈ M.V, Principal (H-M.D) s) ∧ ∀ x ∈ S, x ∉ support H
  have hv (i : Fin (l+1)) (T : Finset X.S) :
      ∃ H, p i H ∧ ∀ x ∈ T, x ∉ support H := by
    obtain ⟨H,_,hs,ha⟩ := avoidFinite hx M.D M.cartier M.V M.sections M.free (S ∪ T)
    exact ⟨H,⟨hs,fun x h => ha _ (Finset.mem_union_left _ h)⟩,
      fun x h => ha _ (Finset.mem_union_right _ h)⟩
  obtain ⟨H,hs,ha⟩ := boundedIncidence hd p hv
  choose s hm hp using fun i => (hs i).1
  refine ⟨s,⟨fun i => ⟨hm i,(hp i).1⟩,fun x => ?_⟩,fun x h =>
    generates_of_avoids (hp _) ((hs _).2 _ h)⟩
  by_contra! hn
  have h := ha x
  have hh (i) : x ∈ support (H i) :=
    by_contra fun he => hn i (generates_of_avoids (hp i) he)
  simp [hh] at h
  omega

theorem Family.frames {M : FreeSystem X} {s : Fin (l+1) → X.F} (h : Family M s)
    (hx : IsNormal X.S) (x : X.S) {t : X.F} (ht : LocalEquation M.D x t) :
    ∃ v : Fin (l+1) → X.S.presheaf.stalk x,
      (∀ i, algebraMap _ X.S.functionField (v i) = s i * t) ∧
      (∀ i, IsUnit (v i) ↔ GeneratesAt M.D 1 (s i) x) ∧ ∃ i, IsUnit (v i) := by
  choose v hv hu using fun i => framed_section hx (Opens.mem_top x)
    (h.1 i).2 (M.sections _ (h.1 i).1) ht
  obtain ⟨i,hi⟩ := h.2 x
  exact ⟨v,fun i => by simpa only [pow_one] using hv i,hu,i,(hu i).mpr hi⟩


def vary {R : Type u} [CommRing R] [Algebra k R]
    (c : k) (v : Fin (l+1) → R) (i : Fin (l+1)) : R :=
  if i = 0 then algebraMap k R c * v i else v i

theorem vary_unit {R : Type u} [CommRing R] [Algebra k R]
    {c : k} (hc : c ≠ 0) {v : Fin (l+1) → R} {i} (hi : IsUnit (v i)) :
    IsUnit (vary c v i) := by
  unfold vary
  split
  · exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k R)).mul hi
  exact hi

theorem vary_frame {s : Fin (l+1) → X.F} {x : X.S} {t : X.F}
    {v : Fin (l+1) → X.S.presheaf.stalk x}
    (hv : ∀ i, algebraMap _ X.S.functionField (v i) = s i * t)
    (c : k) :
    letI := X.stalkScalars x
    ∀ i, algebraMap _ X.S.functionField (vary c v i) = vary c s i * t := by
  let := X.stalkScalars x
  have he : algebraMap _ X.S.functionField (algebraMap k (X.S.presheaf.stalk x) c) =
      algebraMap k X.F c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
  intro i
  simp only [vary]
  split <;> simp only [map_mul,hv,he,mul_assoc]

private theorem bad_unique (y : (line X).S)
    (v : Fin (l+1) → X.S.presheaf.stalk (proj X y)) (hv : IsUnit (v 0)) :
    letI := X.stalkScalars (proj X y)
    Set.Subsingleton {c : k | ¬IsUnit (evalAt X y (vary c v))} := by
  let := X.stalkScalars (proj X y)
  rintro c hc d hd
  by_contra h
  let R := (line X).S.presheaf.stalk y
  have hm : evalAt X y (vary c v) - evalAt X y (vary d v) ∈ maximalIdeal R :=
    (maximalIdeal R).sub_mem hc hd
  have he : evalAt X y (vary c v) - evalAt X y (vary d v) =
      (proj X).stalkMap y (algebraMap k (X.S.presheaf.stalk (proj X y)) (c-d) * v 0) := by
    simp only [evalAt,Fin.sum_univ_succ,vary,Fin.succ_ne_zero,if_false,if_true,
      Fin.val_zero,pow_zero,mul_one,add_sub_add_right_eq_sub,map_mul,map_sub,sub_mul]
  rw [he] at hm
  exact hm ((((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map _).mul hv).map
    ((proj X).stalkMap y).hom)

/-- Choose the scalar using only the generators in degree zero of
the polynomial. The other coefficients still generate away from their zeros. -/
private theorem choose_scale [IsAlgClosed k] (hx : IsNormal X.S)
    (M : FreeSystem X) (S : Finset (line X).S)
    (s : Fin (l+1) → X.F) (h : Family M s)
    (ha : ∀ y ∈ S, GeneratesAt M.D 1 (s 0) (proj X y)) :
    ∃ c : k, c ≠ 0 ∧ ∀ y : (line X).S,
      ∃ (t : X.F) (a : Fin (l+1) → X.S.presheaf.stalk (proj X y)),
        LocalEquation M.D (proj X y) t ∧
        (∀ i, algebraMap _ X.S.functionField (a i) = vary c s i * t) ∧
        (∃ i, IsUnit (a i)) ∧ (y ∈ S → IsUnit (evalAt X y a)) := by
  choose t ht using fun y : (line X).S => frames_of_cartier M.cartier (proj X y)
  choose v hv hu hg using fun y => h.frames hx _ (ht y)
  let bad (y : (line X).S) : Set k :=
    letI := X.stalkScalars (proj X y)
    {c : k | ¬IsUnit (evalAt X y (vary c (v y)))}
  have hf : (⋃ y ∈ (S : Set (line X).S), bad y).Finite :=
    S.finite_toSet.biUnion (fun y hy =>
      (bad_unique y (v y) ((hu y 0).mpr (ha y hy))).finite)
  obtain ⟨c,hc⟩ := (hf.insert 0).exists_notMem
  have hc' : c ≠ 0 := fun he => hc (Or.inl he)
  refine ⟨c,hc',fun y => ?_⟩
  let := X.stalkScalars (proj X y)
  obtain ⟨i,hi⟩ := hg y
  exact ⟨t y,vary c (v y),ht y,vary_frame (hv y) c,⟨i,vary_unit hc' hi⟩,fun hy =>
    by_contra fun hn => hc (Or.inr (Set.mem_iUnion₂.mpr ⟨y,hy,hn⟩))⟩


def IncidenceMember (R : Divisor X) (M : FreeSystem X) (l : ℕ)
    (A : Divisor (line X)) : Prop :=
  Cartier A ∧ 0 ≤ A ∧ PointOrderBound (pullLinear R) A l ∧
  ∃ s : Fin (l+1) → X.F, (∀ i, s i ∈ M.V) ∧
    Principal (A-pullLinear M.D) (polynomial X s)

set_option maxHeartbeats 1000000 in
theorem chooseMember [IsAlgClosed k] [CharP k p] [IsNormal (line X).S]
    (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = d)
    (hl : d ≤ l) (hn : l < p) {R : Divisor X} (hR : ∀ x, SNCAt R x)
    (M : FreeSystem X) (S : Finset (line X).S) :
    ∃ A, IncidenceMember R M l A ∧ ∀ x ∈ S, x ∉ support A := by
  obtain ⟨s,hs,ha⟩ := chooseFamily hx hd hl M (S.image (proj X))
  obtain ⟨c,hc,h⟩ := choose_scale hx M S s hs
    (fun y hy => ha _ (Finset.mem_image_of_mem _ hy))
  choose t a ht he hi hu using h
  let g := polynomial X (vary c s)
  let τ := dominantFunctionFieldMap (proj X)
  have H (y) : algebraMap ((line X).S.presheaf.stalk y) (line X).S.functionField
      (evalAt X y (a y)) = g * τ (t y) := eval_frame _ (he y)
  have hg : g ≠ 0 := by
    let y := genericPoint (line X).S
    have hz : evalAt X y (a y) ≠ 0 :=
      fun eq => order_bound hx hR hn (a y) (hi y) (by unfold evalAt at eq; rw [eq]; exact zero_mem _)
    intro he
    exact Scheme.algebraMap_functionField_ne_zero hz ((H y).trans (by rw [he,zero_mul]))
  obtain ⟨G,hG,_⟩ := principalExists g hg
  let A := G + pullLinear M.D
  have ha' (y : (line X).S) : LocalEquation A y
      (algebraMap ((line X).S.presheaf.stalk y) (line X).S.functionField (evalAt X y (a y))) := by
    rw [H]
    obtain ⟨W,hw,hw'⟩ := ht y
    exact frame_mul (D := G) ⟨⊤,trivial,hg,fun P _ => hG.2 P⟩
      ⟨proj X ⁻¹ᵁ W,hw,equation_proj hx hw'⟩
  refine ⟨A,⟨cartier_of_frames fun y => ⟨_,ha' y⟩,fun P => ?_,
    fun y _ => ⟨evalAt X y (a y),ha' y,order_bound hx hR hn (a y) (hi y)⟩,
    vary c s,fun i => ?_,?_⟩,fun y hy => unit_avoids y (hu y hy) (ha' y)⟩
  · obtain ⟨W,hw,h0,hP⟩ := ha' P.val
    have := primeStalkDVR (inferInstance : IsNormal (line X).S) P
    have hne : evalAt X P.val (a P.val) ≠ 0 := fun hz => h0 (by rw [hz,map_zero])
    rw [hP P hw,Finsupp.zero_apply,ord]
    exact_mod_cast Scheme.ord_algebraMap_nonneg hne
  · unfold vary
    split
    · rw [← Algebra.smul_def]
      exact M.V.smul_mem _ (hs.1 i).1
    exact (hs.1 i).1
  · simpa only [A,add_sub_cancel_right] using hG

end BCHM.Bounded.Incidence
end
