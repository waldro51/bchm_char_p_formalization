module

public import BCHM.Session1.KleimanPicard
public import BCHM.Session1.KleimanTwist
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Numerical estimates before the induction on dimension. All the
divisors in the argument are integral. The estimates do not use the
finite-dimensionality of the space of numerical classes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
variable {k : Type u} [Field k] {X : Variety k} {D H T G : Divisor X}

theorem base_iso (k : Type u) [Field k] : IsIso (base k).toSpec := inferInstanceAs (IsIso (𝟙 _))

theorem ample_of_power (hd : Cartier D) (h : BB.WithAffinePower D) :
    AmpleCartier (toBase X) D := by
  obtain ⟨m,hm,_,hf⟩ := h
  refine ⟨hd,fun V x hx => ?_⟩
  obtain ⟨s,U,hx',hs,hs',hu,hg⟩ := hf x
  have hv (y : X.S) : X.toSpec y ∈ V.val := by
    rw [Subsingleton.elim (X.toSpec y) (X.toSpec x)]
    exact hx
  refine ⟨m,s,U,hm,(unroundedSectionTest _ _ _ _ hs).mpr ?_,hx',hu,fun y => ?_⟩
  · intro P _
    simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using
      (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial
  rw [hg]
  erw [and_iff_right (hv y)]
  simp only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]

theorem ample_of_system (h : BB.AffineSystem D) : AmpleCartier (toBase X) D :=
  ample_of_power h.1 ⟨1,one_pos,by rwa [one_smul]⟩

theorem ample_root (hd : Cartier D) {n : ℕ} (hn : 0 < n)
    (h : AmpleCartier (toBase X) (n • D)) : AmpleCartier (toBase X) D := by
  obtain ⟨m,hm,h⟩ := BB.affinePower (base_iso k) h
  exact ample_of_power hd ⟨m*n,Nat.mul_pos hm hn,by rwa [mul_smul]⟩

theorem multiple_equivalent (h : LinEq D H) (n : ℕ) : LinEq (n • D) (n • H) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t^n,pow_ne_zero _ ht,fun P => ?_⟩
  have hp := he P
  rw [Finsupp.sub_apply] at hp
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,← mul_sub,hp]
  simp [ord]

theorem equivalent_system (hd : BB.AffineSystem D) (hh : Cartier H)
    (h : LinEq D H) : BB.AffineSystem H := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨hh,fun x => ?_⟩
  obtain ⟨s,U,hx,hs,hs',hu,hg⟩ := hd.2 x
  have e (P : Prime X) : (ord P (s*t) : ℝ) + (↑(1:ℕ) : ℝ)*H P =
      (ord P s : ℝ) + (↑(1:ℕ) : ℝ)*D P := by
    rw [ord,Scheme.ord_mul hs ht,Int.cast_add]
    have hP := he P
    rw [Finsupp.sub_apply] at hP
    simp only [Nat.cast_one,one_mul,ord] at hP ⊢
    linarith
  refine ⟨s*t,U,hx,mul_ne_zero hs ht,?_,hu,fun y => (hg y).trans ?_⟩
  · exact (unroundedSectionTest _ _ _ _ (mul_ne_zero hs ht)).mpr fun P hp =>
      ((unroundedSectionTest _ _ _ _ hs).mp hs' P hp).trans_eq (e P).symm
  simp only [GeneratesAt,and_iff_right hs,and_iff_right (mul_ne_zero hs ht),e]

theorem equivalent_ample (hd : AmpleCartier (toBase X) D) (hh : Cartier H)
    (h : LinEq D H) : AmpleCartier (toBase X) H := by
  obtain ⟨m,hm,hs⟩ := BB.affinePower (base_iso k) hd
  exact ample_of_power hh ⟨m,hm,equivalent_system hs (multiple_cartier H hh m)
    (multiple_equivalent h m)⟩

end BCHM.Session1.Kleiman
end