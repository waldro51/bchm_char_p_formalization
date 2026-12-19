module

public import BCHM.Session3.GStepsFloorLocal
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Gluing the affine Frobenius extension. A common exponent is
obtained on a finite cover. Sections over an arbitrary affine base
open are obtained by clearing poles with a function on that open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.FloorLifts
open BPF Comparison Session1
variable {k : Type u} [Field k] {X U : Variety k} {D E : Divisor X}
    {π : X.S ⟶ U.S} {m : ℕ} {O : X.S.Opens}

theorem OverOpen.power (h : OverOpen D O m) {N : ℕ} (hd : m ∣ N) :
    OverOpen D O N := by
  obtain ⟨q,rfl⟩ := hd
  intro x hx
  obtain ⟨s,hs,hs',V,hV,hg⟩ := h x hx
  refine ⟨s^q,sectionOn.mpr (fun y hy => ?_),pow_ne_zero _ hs',V,hV,fun P hp => ?_⟩
  · rw [mul_comm,mul_smul]
    exact localPow (sectionOn.mp hs y hy) q
  · rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
      mul_comm (m:ℝ),mul_assoc,← mul_add]
    exact mul_eq_zero_of_right _ (hg P hp)

private theorem extend_to_affine (hx : IsNormal X.S) (A V : U.S.affineOpens)
    (hh : OverOpen D (π ⁻¹ᵁ A.val) m) (x : X.S) (ha : π x ∈ A.val)
    (hv : π x ∈ V.val) :
    ∃ t : X.F, IsSection (m • D) (π ⁻¹ᵁ V.val) 1 t ∧ GeneratesAt (m • D) 1 t x := by
  obtain ⟨q,hq,hxq⟩ := V.property.exists_basicOpen_le (V := A.val) ⟨π x,ha⟩ hv
  let W := X.S.basicOpen (π.app V.val q)
  have hxW : x ∈ W := by rw [show W = _ from (π.preimage_basicOpen q).symm]; exact hxq
  have hsub : W ≤ π ⁻¹ᵁ A.val := by
    rw [show W = _ from (π.preimage_basicOpen q).symm]
    exact π.preimage_mono hq
  obtain ⟨g,hg,hzero,hpos⟩ := basic_boundary hx _ x hxW
  obtain ⟨f,hf,hf',B,hB,hb⟩ := hh x ha
  obtain ⟨r,hr⟩ := clear_poles (V := W) (W := π ⁻¹ᵁ V.val) (m • D) 0 f g hf' hg
    (fun P hp => (sectionOn.mp hf _ (hsub hp)).resolve_left hf' P (specializes_refl _))
    (fun P hp => by simp [hzero P hp])
    (fun P hp hn => by simp only [Finsupp.zero_apply,add_zero]; exact_mod_cast hpos P hp hn)
  have hn := mul_ne_zero hf' (pow_ne_zero r hg)
  refine ⟨f*g^r,?_,hn,W ⊓ B,⟨hxW,hB⟩,fun P hp => ?_⟩
  · rw [unroundedSectionTest _ _ _ _ hn]
    simpa only [smul_zero,add_zero,Nat.cast_one,one_mul] using hr
  · have he : Scheme.ord g P.val = 0 := hzero P hp.1
    rw [ord,Scheme.ord_mul hf' (pow_ne_zero _ hg),Scheme.ord_pow,he,mul_zero,add_zero,
      Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul]
    exact hb P hp.2

theorem glue (hx : IsNormal X.S) (hd : QCartier D)
    (h : ∀ A : U.S.affineOpens, ((π ⁻¹ᵁ A.val) : Set X.S).Nonempty →
      ∃ m : ℕ, 0 < m ∧ OverOpen D (π ⁻¹ᵁ A.val) m) : SemiampleQ π D := by
  have := X.compact
  choose A ha hA _ using fun x : X.S =>
    exists_isAffineOpen_mem_and_subset (Opens.mem_top (π x))
  let V (x : X.S) : U.S.affineOpens := ⟨A x,ha x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((π ⁻¹ᵁ (V x).val) : Set X.S)) (fun x => (π ⁻¹ᵁ (V x).val).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hA x⟩)
  choose m hm hg using fun i : s => h (V i) ⟨i.val,hA i⟩
  obtain ⟨d,hd,hD⟩ := hd
  let N := (∏ i, m i)*d
  refine ⟨N,mul_pos (Finset.prod_pos fun i _ => hm i) hd,by
    rw [show N = (∏ i, m i) * d from rfl,mul_smul]; exact cartierNat hD _,fun W x hx' => ?_⟩
  obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  let j : s := ⟨i,hi⟩
  have hj : m j ∣ N := dvd_mul_of_dvd_left
    (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) _
  exact extend_to_affine hx (V i) W ((hg j).power hj) x hi' hx'

theorem relative_extension [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hd : QCartier D) (hn : Nef π D) (he : QCartier E) (he' : 0 ≤ E)
    (ha : Ample π (D-E)) (S : Prime X) (hS : support E = S.locus)
    (h : SemiOn π D S.locus) (extend : Extension k) : SemiampleQ π D :=
  glue hx hd (local_extension hx hπ hd hn he he' ha S hS h extend)

end BCHM.Graphs.FloorLifts
end
