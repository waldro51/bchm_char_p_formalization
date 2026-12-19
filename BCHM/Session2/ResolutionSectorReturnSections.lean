module

public import BCHM.Session2.ResolutionReturn
public import BCHM.Session2.ResolutionSectorReturnGraph
import BCHM.Session3.GStepsCenter
import BCHM.Session3.ValShift
import BCHM.Session2.Sections
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Descent of sections from the last sector model, over the finite
chart of the pencil. Matching valuations have the same centre on the
normalized graph, even though this base extracts a prime. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart
variable {k : Type u} [Field k] {X Y W V : Variety k}
  {m : ℕ} {F : Fan m} {R U : FanModel F W}

theorem changeFrame [IsAffine W.S] (f : Modification X W) (g : Modification X V)
    (d : ℕ) (hd : 0 < d) (H : Divisor X) (hm : SemiampleQ f.f H)
    {t : X.F} {L : Divisor X} (ht : Principal L t) :
    SemiampleQ g.f ((d:ℝ)⁻¹ • H - L) := by
  obtain ⟨r,hr,hc,hg⟩ := hm
  refine ⟨r*d,Nat.mul_pos hr hd,?_⟩
  have hmul : d • ((d:ℝ)⁻¹ • H) = H := by
    rw [← Nat.cast_smul_eq_nsmul ℝ d,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'),one_smul]
  rw [smul_sub,mul_smul,hmul]
  constructor
  · have hL : Cartier L := fun _ => ⟨⊤,t,trivial,ht.1,fun Q _ => ht.2 Q⟩
    simpa [sub_eq_add_neg] using cartierAdd hc (cartierInt (cartierNat hL (r*d)) (-1))
  intro O x _
  obtain ⟨u,hsec,hu,A,hx,he⟩ := hg ⟨⊤,isAffineOpen_top _⟩ x trivial
  have h (P : Prime X) :
      (ord P (u * t ^ (r*d)) : ℝ) + (1:ℕ) * (r • H - (r*d) • L) P =
      (ord P u : ℝ) + (1:ℕ) * (r • H) P := by
    rw [ord,Scheme.ord_mul hu (pow_ne_zero _ ht.1),Scheme.ord_pow,
      Finsupp.sub_apply]
    simp only [Finsupp.smul_apply,ht.2,nsmul_eq_mul,Nat.cast_one,one_mul,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,ord]
    ring
  have he' := mul_ne_zero hu (pow_ne_zero (r*d) ht.1)
  refine ⟨_,(unroundedSectionTest _ _ _ _ he').mpr ?_,he',A,hx,fun P hP =>
    (h P).trans (he P hP)⟩
  intro P _
  rw [h]
  exact (unroundedSectionTest _ _ _ _ hu).mp hsec P trivial

private theorem sameCentre {a : Modification X V} {b : Modification Y V}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {P : Prime X} {Q : Prime Y}
    (h : ∀ t, ord P (a.pull t) = ord Q (b.pull t)) : a.f P.val = b.f Q.val := by
  let v : V.F → ℝ := fun t => ord P (a.pull t)
  have hv : Graphs.Divisorial V v := ⟨X,hx,a,P,1,one_pos,fun _ => (one_mul _).symm⟩
  apply hv.center_unique (Graphs.Center.downstairs a
    (Graphs.center_of_prime_order hx P one_pos ?_)) (Graphs.Center.downstairs b
      (Graphs.center_of_prime_order hy Q one_pos ?_))
  · intro t
    simp [v]
  · intro t
    simp [v,h]

theorem compareOver {a : Modification R.Y V} {b : Modification U.Y V} {c : Modification V W}
    (ha : a.f ≫ c.f = R.f.f) (hb : b.f ≫ c.f = U.f.f)
    (hr : IsNormal R.Y.S) (hu : IsNormal U.Y.S) (tr : Tracks R U)
    {A : Divisor R.Y} {B : Divisor U.Y} {O : Set V.S}
    (he : ∀ (P : Prime R.Y) (Q : Prime U.Y), Match R U P Q → b.f Q.val ∈ O → A P = B Q)
    (Z : V.S.Opens) (hZ : (Z : Set V.S) ⊆ O) (n : ℕ) (s : V.F) :
    IsSection A (a.f ⁻¹ᵁ Z) n (a.pull s) ↔ IsSection B (b.f ⁻¹ᵁ Z) n (b.pull s) := by
  by_cases h : s = 0
  · simp [IsSection,h]
  have ho {P : Prime R.Y} {Q : Prime U.Y} (h : Match R U P Q) (t : V.F) :
      ord P (a.pull t) = ord Q (b.pull t) := by
    obtain ⟨z,rfl⟩ := c.pull.surjective t
    rw [Modification.pull_comp c a R.f ha,Modification.pull_comp c b U.f hb,h.valuation]
  rw [unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr h),
    unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr h)]
  constructor
  · intro H Q hQ
    obtain ⟨P,hP⟩ := tr.back Q
    have h₁ : a.f P.val = b.f Q.val := sameCentre hr hu (ho hP)
    rw [← ho hP,← he P Q hP (hZ hQ)]
    exact H P (show a.f P.val ∈ Z by rw [h₁]; exact hQ)
  · intro H P hP
    obtain ⟨Q,hQ⟩ := tr.forth P
    have h₁ : a.f P.val = b.f Q.val := sameCentre hr hu (ho hQ)
    have h₂ : b.f Q.val ∈ Z := by rw [← h₁]; exact hP
    rw [ho hQ,he P Q hQ (hZ h₂)]
    exact H Q h₂

end BCHM.Comparison.Sector
end
