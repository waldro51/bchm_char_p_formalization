module
public import BCHM.Session5.DesExceptionSign
public import BCHM.Session1.BBSections
public import BCHM.Session5.MovVariation
import BCHM.Session5.Generation
import BCHM.Session1.RealDegree
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Compare the growth of sections upon adding an effective divisor.
Multiplication by a section avoiding its components induces an injection
between the quotients of the two pairs of spaces of sections. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open BB Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

lemma finiteSections (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) : Module.Finite k (sectionSpace hx D) := by
  let V : (specBase k).S.affineOpens := ⟨⊤,isAffineOpen_top (Spec (.of k))⟩
  let f : X.S ⟶ (specBase k).S := X.toSpec
  have hf : ProjectiveOver (X := X) (U := specBase k) f := overSpec X hp
  have : Nonempty (f ⁻¹ᵁ V.val) := ⟨⟨genericPoint X.S,trivial⟩⟩
  obtain ⟨n,G,_,hg⟩ := (Residues.generation hf hx V (Residues.frameZero D _) 1).1
  have hf := Module.Finite.span_of_finite k (Set.finite_range G)
  apply Module.Finite.of_injective (Submodule.inclusion
    (show sectionSpace hx D ≤ Submodule.span k (Set.range G) from ?_))
    (Submodule.inclusion_injective _)
  intro t ht
  obtain ⟨a,rfl⟩ := hg t ht
  refine Submodule.sum_mem _ (fun i _ => ?_)
  let b := (Scheme.ΓSpecIso (.of k)).hom (a i)
  have hb : (Scheme.ΓSpecIso (.of k)).inv b = a i :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm_apply_apply (a i)
  have h := Submodule.smul_mem (Submodule.span k (Set.range G)) b
    (Submodule.subset_span (Set.mem_range_self i))
  rw [Algebra.smul_def] at h
  change X.S.germToFunctionField ⊤ (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv b)) * G i ∈ _ at h
  rw [hb] at h
  exact h

lemma hZero_eq (hx : IsNormal X.S) (D : Divisor X) :
    hZero D = Module.finrank k (sectionSpace hx D) := by
  unfold hZero
  rw [show {t : X.F | IsSection D ⊤ 1 t} = (sectionSpace hx D : Set X.F) from rfl,
    Submodule.span_eq]

lemma sectionOrder {D : Divisor X} {s : X.F} (hs : s ≠ 0) :
    IsSection D ⊤ 1 s ↔ ∀ P, 0 ≤ (ord P s : ℝ) + D P := by
  simpa using unroundedSectionTest D ⊤ 1 s hs

lemma avoiding [Infinite k] (hx : IsNormal X.S) {B : Divisor X} (hb : Cartier B)
    (hg : ∀ x : X.S, ∃ t, IsSection B ⊤ 1 t ∧ GeneratesAt B 1 t x) (S : Finset (Prime X)) :
    ∃ s, s ≠ 0 ∧ IsSection B ⊤ 1 s ∧ ∀ P ∈ S, (ord P s : ℝ) + B P = 0 := by
  let M := sectionSpace hx B
  let W : Option S → Submodule k M
    | none => ⊥
    | some P => (sectionSpace hx (B-P.val.divisor)).comap M.subtype
  have hw : ∀ i, W i ≠ ⊤ := by
    intro i h
    have ht (t : X.F) (hs : IsSection B ⊤ 1 t) : (⟨t,hs⟩ : M) ∈ W i :=
      by rw [h]; exact Submodule.mem_top
    cases i with
    | none =>
      obtain ⟨t,hs,h₀,_⟩ := hg (genericPoint X.S)
      exact h₀ (congrArg Subtype.val ((Submodule.mem_bot k).mp (ht t hs)))
    | some P =>
      obtain ⟨t,hs,h₀,V,hv,hu⟩ := hg P.val.val
      have hl := (sectionOrder (D := B-P.val.divisor) h₀).mp (ht t hs) P.val
      have h' := hu P.val hv
      simp only [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same] at hl
      rw [Nat.cast_one,one_mul] at h'
      linarith
  obtain ⟨s,hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hw
  have hn : s.val ≠ 0 := fun h => hs none ((Submodule.mem_bot k).mpr (Subtype.ext h))
  refine ⟨s,hn,s.property,fun P hp => ?_⟩
  have h : ∀ Q, 0 ≤ (ord Q s.val : ℝ) + B Q := (sectionOrder hn).mp s.property
  refine le_antisymm (not_lt.mp fun hpos => hs (some ⟨P,hp⟩) ?_) (h P)
  change IsSection (B-P.divisor) ⊤ 1 s.val
  refine (sectionOrder hn).mpr (fun Q => ?_)
  rw [Finsupp.sub_apply,Prime.divisor]
  by_cases he : Q = P
  · subst Q
    obtain ⟨a,ha⟩ := coeff_integer hb P
    rw [Finsupp.single_eq_same,ha]
    rw [ha] at hpos
    have hh : 0 < ord P s.val + a := by exact_mod_cast hpos
    have : 0 ≤ ord P s.val + (a-1) := by omega
    exact_mod_cast this
  rw [Finsupp.single_eq_of_ne he,sub_zero]
  exact h Q

lemma grow (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (A : Divisor X) {B E : Divisor X} (he : 0 ≤ E) {s : X.F} (hs : s ≠ 0)
    (hf : IsSection B ⊤ 1 s) (ha : ∀ P ∈ E.support, (ord P s : ℝ) + B P = 0) :
    hZero (A+E) + hZero (A+B) ≤ hZero (A+B+E) + hZero A := by
  let T : X.F ≃ₗ[k] X.F := Units.mulLeftLinearEquiv k X.F (Units.mk0 s hs)
  let L := sectionSpace hx (A+E)
  let R := sectionSpace hx (A+B)
  have : Module.Finite k L := finiteSections hx hp _
  have : Module.Finite k R := finiteSections hx hp _
  have : Module.Finite k (sectionSpace hx (A+B+E)) := finiteSections hx hp _
  have : Module.Finite k (sectionSpace hx A) := finiteSections hx hp _
  have h₁ : L.map T.toLinearMap ⊔ R ≤ sectionSpace hx (A+B+E) := by
    apply sup_le
    · rintro _ ⟨x,hx,rfl⟩
      change IsSection _ ⊤ 1 (s*x)
      by_cases h : x = 0
      · exact Or.inl (by simp [h])
      refine (sectionOrder (mul_ne_zero hs h)).mpr (fun P => ?_)
      have hu := (sectionOrder (D := A+E) h).mp hx P
      have hv := (sectionOrder hs).mp hf P
      simp only [ord,Scheme.ord_mul hs h,Int.cast_add,Finsupp.add_apply] at *
      linarith
    intro x h
    by_cases hz : x = 0
    · exact Or.inl hz
    refine (sectionOrder hz).mpr (fun P => ?_)
    rw [Finsupp.add_apply,← add_assoc]
    exact add_nonneg ((sectionOrder (D := A+B) hz).mp h P) (he P)
  have h₂ : L.map T.toLinearMap ⊓ R ≤ (sectionSpace hx A).map T.toLinearMap := by
    rintro _ ⟨⟨x,hu,rfl⟩,hv⟩
    refine ⟨x,?_,rfl⟩
    by_cases h : x = 0
    · exact Or.inl h
    refine (sectionOrder h).mpr (fun P => ?_)
    by_cases hP : P ∈ E.support
    · have h' := (sectionOrder (D := A+B) (mul_ne_zero hs h)).mp hv P
      have heq := ha P hP
      simp only [ord,Scheme.ord_mul hs h,Int.cast_add,Finsupp.add_apply] at *
      linarith
    have hu' := (sectionOrder (D := A+E) h).mp hu P
    rwa [Finsupp.add_apply,Finsupp.notMem_support_iff.mp hP,add_zero] at hu'
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (L.map T.toLinearMap) R
  have hl := Nat.add_le_add (Submodule.finrank_mono h₁) (Submodule.finrank_mono h₂)
  rw [hd,T.finrank_map_eq,T.finrank_map_eq] at hl
  simp only [hZero_eq hx]
  exact hl

end BCHM.NV.Increment
end

/-! Compare increments at a prime under a fixed twist. The correcting
section may depend on the prime, so the argument works over any field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open BB Session1
variable {k : Type u} [Field k] {X : Variety k}
variable {H E F T B D : Divisor X} {P : Prime X} {S : Finset (Prime X)}

def ready (B : Divisor X) (S : Finset (Prime X)) : Prop :=
  ∀ P ∈ S, ∃ z, z ≠ 0 ∧ IsSection B ⊤ 1 z ∧ (ord P z : ℝ) + B P = 0

lemma ready.zero : ready (0 : Divisor X) S := fun _ _ =>
  ⟨1,one_ne_zero,(sectionOrder one_ne_zero).mpr (by simp [ord]),by simp [ord]⟩

lemma ready.add (h : ready B S) (h' : ready D S) : ready (B+D) S := by
  intro P hP
  obtain ⟨x,hx,hb,he⟩ := h P hP
  obtain ⟨y,hy,hd,he'⟩ := h' P hP
  have e (Q : Prime X) : (ord Q (x*y) : ℝ) + (B+D) Q =
      (ord Q x + B Q) + (ord Q y + D Q) := by
    simp only [ord, Scheme.ord_mul hx hy, Int.cast_add, Finsupp.add_apply, add_add_add_comm]
  refine ⟨_,mul_ne_zero hx hy,(sectionOrder (mul_ne_zero hx hy)).mpr (fun Q => ?_),?_⟩
  · rw [e]; exact add_nonneg ((sectionOrder hx).mp hb Q) ((sectionOrder hy).mp hd Q)
  rw [e,he,he',add_zero]

lemma ready.nat (h : ready B S) (m : ℕ) : ready (m • B) S := by
  induction m with
  | zero => rw [zero_smul];exact ready.zero
  | succ m ih => rw [succ_nsmul];exact ih.add h

lemma ready.affine (h : AffineSystem H) : ready H S := by
  intro P _
  obtain ⟨s,U,hu,hs,hg,_,hU⟩ := h.2 P.val
  obtain ⟨_,W,hw,e⟩ := (hU _).mp hu
  exact ⟨s,hs,hg,by simpa using e P hw⟩

lemma ready.twist (hx : IsNormal X.S) (h : AffineSystem H) (ht : IntegralDiv T)
    (S : Finset (Prime X)) : ∃ b : ℕ, ready (b • H + T) S := by
  let U := S ∪ T.support
  choose z hz using ht
  let m := ∑ P ∈ U, (z P).natAbs
  have hb (P) (hp : P ∈ U) : (z P).natAbs ≤ m :=
    Finset.single_le_sum (f := fun P => (z P).natAbs) (fun _ _ => Nat.zero_le _) hp
  obtain ⟨N,_,hN⟩ := Growth.allMatches hx h U
  refine ⟨N*m,fun P hp => ?_⟩
  have hp' : P ∈ U := Finset.mem_union_left _ hp
  obtain ⟨t,ht,hv,hw⟩ := hN P hp' m (-(z P)) (by rw [Int.natAbs_neg];exact hb P hp')
  have he : (ord P t : ℝ) + ((N*m) • H + T) P = 0 := by
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,← add_assoc,hv,hz P,Int.cast_neg,
      neg_add_cancel]
  refine ⟨t,ht,(sectionOrder ht).mpr (fun Q => ?_),he⟩
  by_cases hq : Q = P
  · rw [hq,he]
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,← add_assoc]
  specialize hw Q hq
  by_cases hqu : Q ∈ U
  · rw [ite_eq_left hqu] at hw
    rw [hz]
    have hm := hb Q hqu
    have hml : -(m:ℝ) ≤ z Q := by exact_mod_cast (show -(m:ℤ) ≤ z Q by omega)
    linarith
  have hzero := Finsupp.notMem_support_iff.mp
    (show Q ∉ T.support from fun a => hqu (Finset.mem_union_right _ a))
  rw [ite_eq_right hqu] at hw
  rwa [hzero,add_zero]

def defect (E A : Divisor X) : ℝ := hZero (A+E) - (hZero A : ℝ)

lemma single_le (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) (h : ready B S)
    (hP : P ∈ S) (A : Divisor X) : defect P.divisor A ≤ defect P.divisor (A+B) := by
  obtain ⟨s,hs,hb,he⟩ := h P hP
  have hle := grow hx hp A (E := P.divisor)
    (by intro Q; simp [Prime.divisor,Finsupp.single_apply]; split <;> norm_num) hs hb
    (by intro Q hQ
        by_cases hqp : Q = P
        · exact hqp.symm ▸ he
        exact (Finsupp.mem_support_iff.mp hQ (Finsupp.single_eq_of_ne hqp)).elim)
  unfold defect
  have hle' : (hZero (A + P.divisor) : ℝ) + hZero (A + B) ≤
      hZero (A + B + P.divisor) + (hZero A : ℝ) := by exact_mod_cast hle
  linarith only [hle']

lemma defect_add (E F A : Divisor X) :
    defect (E+F) A = defect E A + defect F (A+E) := by
  unfold defect
  rw [← add_assoc]
  ring

lemma nonnegList (h : 0 ≤ D) (hi : IntegralDiv D) :
    ∃ L : List (Prime X), (L.map Prime.divisor).sum = D ∧ ∀ P ∈ L, P ∈ D.support := by
  choose z hz using hi
  let g := fun P => (z P).toNat
  have he (P) : (g P : ℝ) = D P := by
    have hz' : 0 ≤ z P := by exact_mod_cast (show 0 ≤ (z P : ℝ) from hz P ▸ h P)
    rw [hz]
    exact_mod_cast Int.toNat_of_nonneg hz'
  have expand (S : Finset (Prime X)) :
      ∃ L : List (Prime X), (L.map Prime.divisor).sum = ∑ P ∈ S, g P • P.divisor ∧
        ∀ P ∈ L, P ∈ S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp⟩
    | @insert P S hP ih =>
      obtain ⟨L,hl,hl'⟩ := ih
      refine ⟨List.replicate (g P) P ++ L,by simp [hl,Finset.sum_insert hP],?_⟩
      intro Q hQ
      rcases List.mem_append.mp hQ with hq|hq
      · exact Finset.mem_insert.mpr (Or.inl (List.mem_replicate.mp hq).2)
      exact Finset.mem_insert.mpr (Or.inr (hl' Q hq))
  obtain ⟨L,hl,hL⟩ := expand D.support
  refine ⟨L,hl.trans ?_,hL⟩
  ext Q
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single Q]
  · simp [Prime.divisor,he,nsmul_eq_mul]
  · intro P _ hq
    rw [Finsupp.smul_apply,Prime.divisor,Finsupp.single_eq_of_ne hq.symm,smul_zero]
  intro hq
  simp [Prime.divisor,nsmul_eq_mul,he,Finsupp.notMem_support_iff.mp hq]

lemma defect_le (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) (h : ready B S)
    (hi : IntegralDiv E) (he : 0 ≤ E) (hs : E.support ⊆ S) (A : Divisor X) :
    defect E A ≤ defect E (A+B) := by
  obtain ⟨L,rfl,hL⟩ := nonnegList he hi
  have h₀ (P) (hP : P ∈ L) := hs (hL P hP)
  clear hi he hs hL
  induction L generalizing A with
  | nil => simp [defect]
  | cons P L ih =>
    simp only [List.map_cons,List.sum_cons,defect_add,add_right_comm A B P.divisor]
    exact add_le_add (single_le hx hp h (h₀ P List.mem_cons_self) A)
      (ih _ (fun Q hQ => h₀ Q (List.mem_cons_of_mem _ hQ)))

end BCHM.NV.Increment
end
