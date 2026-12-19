module

public import BCHM.Session2.LatticeDivisor
import BCHM.Session2.Prescribe
import BCHM.Session2.LocalOrders
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Extend generators from a reduced divisor. Frobenius gives compatibility
to the fixed order needed to apply the first cohomology vanishing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Extension
open Lattice Frobenius
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {D E : Divisor X}
    {f b : X.F}

theorem unitOrder {s : X.S.presheaf.stalk x} (hs : IsUnit s) :
    ∃ W : X.S.Opens, x ∈ W ∧ ∀ P : Prime X, P.val ∈ W →
      ord P (algebraMap (X.S.presheaf.stalk x) X.S.functionField s) = 0 := by
  obtain ⟨U,hu,t,he⟩ := X.S.presheaf.exists_germ_eq s
  have : Nonempty U := ⟨⟨x,hu⟩⟩
  refine ⟨X.S.basicOpen t,(X.S.mem_basicOpen _ _ hu).mpr (he.symm ▸ hs),fun P hp => ?_⟩
  rw [← he,X.S.algebraMap_germ_eq_germToFunctionField hu]
  exact Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,X.S.basicOpen_le t hp⟩ hp

/-- A correction vanishing on the divisor preserves generation on it. -/
theorem correct (hx : IsNormal X.S) (he : 0 ≤ E) (hm : x ∈ support E)
    (hf : GeneratesAt D 1 f x) (hb : Local (D-E) x b) : GeneratesAt D 1 (f-b) x := by
  by_cases h0 : b = 0
  · simpa [h0] using hf
  obtain ⟨a,ha⟩ := regFromEquation hx (localMono (sub_le_self _ he) hb) _ (eqnGen hf)
  obtain ⟨hf,U,hu,h⟩ := hf
  have hn : ¬ IsUnit a := by
    intro hh
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hm
    have hpos : 0 < E P := lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm
    have hp : P.val ⤳ x := specializes_iff_mem_closure.mpr hxP
    obtain ⟨W,hw,ho⟩ := unitOrder (X := X) hh
    have heq := ho P (hp.mem_open W.isOpen hw)
    rw [ha,ord,Scheme.ord_mul h0 (inv_ne_zero hf),Scheme.ord_inv] at heq
    have h1 := h P (hp.mem_open U.isOpen hu)
    have h2 := hb.resolve_left h0 P hp
    rw [Finsupp.sub_apply] at h2
    rw [Nat.cast_one,one_mul] at h1
    have h3 : (ord P b : ℝ) + -(ord P f : ℝ) = 0 := by exact_mod_cast heq
    linarith
  have hs := (IsLocalRing.isUnit_or_isUnit_one_sub_self a).resolve_left hn
  have heq : algebraMap (X.S.presheaf.stalk x) X.S.functionField (1-a) = (f-b)*f⁻¹ := by
    rw [map_sub,map_one,ha,sub_mul,mul_inv_cancel₀ hf]
  have hne : f-b ≠ 0 := fun hz => Scheme.algebraMap_functionField_ne_zero hs.ne_zero
    (by rw [heq,hz,zero_mul])
  obtain ⟨W,hw,ho⟩ := unitOrder (X := X) hs
  refine ⟨hne,U ⊓ W,⟨hu,hw⟩,fun P hp => ?_⟩
  have hz := ho P hp.2
  rw [heq,ord,Scheme.ord_mul hne (inv_ne_zero hf),Scheme.ord_inv,← sub_eq_add_neg,
    sub_eq_zero] at hz
  rw [show ord P (f-b) = ord P f from hz]
  exact h P hp.1

theorem power {m : ℕ} (hf : GeneratesAt D m f x) (q : ℕ) :
    GeneratesAt (q • (m • D)) 1 (f^q) x := by
  obtain ⟨hf,V,hv,h⟩ := hf
  refine ⟨pow_ne_zero _ hf,V,hv,fun P hp => ?_⟩
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul,ord,
    Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,← mul_add]
  exact mul_eq_zero_of_right _ (h P hp)

/-- It is enough to test the compatibility on the generic points of
the components. The Cartier index makes the order jump integral. -/
theorem highOrder {p r : ℕ} [Fact p.Prime] [CharP X.F p]
    (hx : IsNormal X.S) (hc : Cartier D) (hE : ∀ P, E P ≤ (p^r : ℕ))
    (hf : Local D x f) (hb : Local D x b)
    (h : ∀ P : Prime X, P.val ⤳ x → E P ≠ 0 → Vanishes D P.val (f-b)) :
    Local ((p^r : ℕ) • D - E) x (f^(p^r) - b^(p^r)) := by
  rw [← sub_pow_char_pow]
  by_cases h0 : f-b = 0
  · exact .inl (by rw [h0,zero_pow (pow_pos (Fact.out : p.Prime).pos r).ne'])
  refine .inr fun P hp => ?_
  rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,Scheme.ord_pow,Int.cast_mul,
    Int.cast_natCast,← add_sub_assoc,← mul_add,sub_nonneg]
  change E P ≤ ((p^r : ℕ) : ℝ) * ((ord P (f-b) : ℝ) + D P)
  by_cases hP : E P = 0
  · rw [hP]
    exact mul_nonneg (Nat.cast_nonneg _) ((localSub hx hf hb).resolve_left h0 P hp)
  obtain ⟨Q,hq,hpos⟩ := (h P hp hP).resolve_left h0
  obtain rfl := samePrime hq
  obtain ⟨z,hz⟩ := integralOfCartier hc Q
  rw [hz,← Int.cast_add,Int.cast_pos] at hpos
  rw [hz,← Int.cast_add]
  exact (hE Q).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast (show 1 ≤ ord Q (f-b)+z from hpos)))

theorem lift {p r : ℕ} [Fact p.Prime] [CharP X.F p] (hx : IsNormal X.S)
    (he : 0 ≤ E) (hE : ∀ P, E P ≤ (p^r : ℕ)) (hc : Cartier D)
    (hcart : Cartier ((p^r : ℕ) • D-E))
    (hz : H1Zero (divisorial hx 0) ((p^r : ℕ) • D-E)) (hxE : x ∈ support E)
    {I : Type u} (V : I → X.S.Opens) (a : I → X.F)
    (hcvr : ∀ y ∈ support E, ∃ i, y ∈ V i) (hs : ∀ i, On D (V i) (a i))
    (hv : ∀ i j y, y ∈ support E → y ∈ V i → y ∈ V j → Vanishes D y (a i - a j))
    (i : I) (hi : x ∈ V i) (hg : GeneratesAt D 1 (a i) x) :
    ∃ t ∈ Sections ((p^r : ℕ) • D), GeneratesAt ((p^r : ℕ) • D) 1 t x := by
  let q := p^r
  have localData (y : X.S) : ∃ (W : X.S.affineOpens) (s : X.F), y ∈ W.val ∧ On D W.val s ∧
      ∀ P : Prime X, P.val ∈ W.val → E P ≠ 0 → ∃ j, P.val ∈ V j ∧ s = a j := by
    by_cases hy : y ∈ support E
    · obtain ⟨j,hj⟩ := hcvr y hy
      obtain ⟨W,hw,hy',hle⟩ := exists_isAffineOpen_mem_and_subset hj
      exact ⟨⟨W,hw⟩,a j,hy',fun z hz' => hs j z (hle hz'),fun _ h _ => ⟨j,hle h,rfl⟩⟩
    have hcl : IsClosed (support E) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    let U : X.S.Opens := ⟨_,hcl.isOpen_compl⟩
    obtain ⟨W,hw,hy',hle⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ U from hy)
    exact ⟨⟨W,hw⟩,0,hy',fun _ _ => .inl rfl,fun P h hp => False.elim
      (hle h (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hp,subset_closure rfl⟩))⟩
  choose W s hw hu ht using localData
  have := X.compact
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover
    (fun y => ((W y).val : Set X.S)) (fun y => (W y).val.isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hw y⟩)
  let e := (Fintype.equivFin J).symm
  let U j := W (e j).val
  let b j := (s (e j).val)^q
  have hcov (z : X.S) : ∃ j, z ∈ (U j).val := by
    obtain ⟨y,hy,hzy⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ z))
    exact ⟨e.symm ⟨y,hy⟩,by simpa [U]⟩
  have hker (z : X.S) (v : Fin 1 → X.F) :
      Twist (divisorial hx 0) (q • D-E) z v ↔ Local (q • D-E) z (v 0) := by
    rw [divisorial_twist hx hcart,zero_add]
  have hdiff (j l) (z : X.S) (hj : z ∈ (U j).val) (hl : z ∈ (U l).val) :
      Local (q • D-E) z (b l - b j) := by
    apply highOrder hx hc hE (hu _ _ hl) (hu _ _ hj)
    intro P hp hp'
    obtain ⟨m,hm,hm'⟩ := ht _ P (hp.mem_open (U l).val.isOpen hl) hp'
    obtain ⟨n,hn,hn'⟩ := ht _ P (hp.mem_open (U j).val.isOpen hj) hp'
    rw [hm',hn']
    exact hv m n _ (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hp',subset_closure rfl⟩) hm hn
  obtain ⟨c,hc',heq⟩ := hz _ U (fun _ => ⟨⟨_,hw _⟩⟩) hcov
    (fun j l _ => b l - b j) (fun j l z hj hl => (hker z _).mpr (hdiff j l z hj hl))
    (fun _ _ _ => by funext l; simp only [Pi.add_apply]; abel)
  obtain ⟨j,hj⟩ := hcov x
  refine ⟨b j-c j 0,fun y => ?_,?_⟩
  · obtain ⟨l,hl⟩ := hcov y
    have he' : b l - b j = c l 0 - c j 0 := congrFun (heq j l) 0
    rw [show b j - c j 0 = b l - c l 0 by
      calc
        _ = b l - c l 0 - (b l - b j) + (c l 0 - c j 0) := by abel
        _ = _ := by rw [he']; abel]
    exact localSub hx (localPow (hu _ _ hl) q) (localMono (sub_le_self _ he)
      ((hker y _).mp (hc' l y hl)))
  · have hd : Local (q • D-E) x ((a i)^q - b j) := by
      apply highOrder hx hc hE (hs i _ hi) (hu _ _ hj)
      intro P hp hp'
      obtain ⟨l,hl,hl'⟩ := ht _ P (hp.mem_open (U j).val.isOpen hj) hp'
      rw [hl']
      exact hv i l _ (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hp',subset_closure rfl⟩)
        (hp.mem_open (V i).isOpen hi) hl
    have hb := localAdd hx hd ((hker x _).mp (hc' j x hj))
    have hg' := power hg q
    rw [one_smul] at hg'
    have gen := correct hx he hxE hg' hb
    rwa [show (a i)^q - ((a i)^q - b j + c j 0) = b j - c j 0 by abel] at gen

end BCHM.Comparison.Extension
end
