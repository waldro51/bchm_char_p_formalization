module

public import BCHM.Session3.TransitionLocalization
public import BCHM.Session3.ZeroSlopes
import BCHM.Session4.ExPullback
import BCHM.Session5.Vertices
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Local expressions modulo the original negative prime. A prescribed
regular section away from the prime remains such after clearing the
denominators of its local expression by one base function. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 Session5 Session3.Zero
variable {k : Type u} [Field k] {X W : Variety k}
  {a : Modification X W} {D : Prime W} {S : Prime X} {K B : Divisor X}

theorem clear_off_prime (hw : IsNormal W.S) (D : Prime W)
    (b : Γ(W.S,⊤)) (hb : b ≠ 0) (t : W.F) (ht : t ≠ 0)
    (h : ∀ P : Prime W, P ≠ D → P.val ∈ W.S.basicOpen b → 0 ≤ ord P t) :
    ∃ u : W.F, (∃ n : ℕ, u = (W.S.germToFunctionField ⊤ b)^n * t) ∧ u ≠ 0 ∧ (∀ P : Prime W, P ≠ D → 0 ≤ ord P u) ∧
      (∀ P : Prime W, P.val ∈ W.S.basicOpen b → ord P u = ord P t) ∧
      ∀ P : Prime W, P.val ∉ W.S.basicOpen b → 0 < ord P u := by
  let r := W.S.germToFunctionField ⊤
  have hb' : r b ≠ 0 := (map_ne_zero_iff _ (W.S.germToFunctionField_injective ⊤)).mpr hb
  let A := (finiteOrderSupport (X := W) t).toFinset
  let n := 1 + ∑ P ∈ A, (-ord P t).toNat
  have hbound (P : Prime W) : -ord P t < (n:ℤ) := by
    have hsum : (-ord P t).toNat ≤ ∑ Q ∈ A, (-ord Q t).toNat := by
      by_cases hP : ord P t = 0
      · simp [hP]
      exact Finset.single_le_sum (f := fun Q => (-ord Q t).toNat) (fun _ _ => Nat.zero_le _)
        (show P ∈ A from (finiteOrderSupport (X := W) t).mem_toFinset.mpr hP)
    unfold n
    omega
  let u := r b ^ n * t
  have he (P : Prime W) : ord P u = (n:ℤ)*ord P (r b) + ord P t := by
    unfold u
    rw [ord,Scheme.ord_mul (pow_ne_zero n hb') ht,Scheme.ord_pow]
    rfl
  have eq (P : Prime W) (hP : P.val ∈ W.S.basicOpen b) : ord P u = ord P t := by
    have h0 : ord P (r b) = 0 :=
      Scheme.ord_eq_zero_of_mem_basicOpen (U := ⊤) ⟨P.val,trivial⟩ hP
    rw [he,h0,mul_zero,zero_add]
  have pos (P : Prime W) (hP : P.val ∉ W.S.basicOpen b) : 0 < ord P u := by
    have := primeStalkDVR hw P
    have h1 : 1 ≤ ord P (r b) :=
      (Scheme.one_le_ord_iff_notMem_basicOpen (U := ⊤) ⟨P.val,trivial⟩ hb).mpr hP
    rw [he]
    have h2 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg n)
    linarith only [h2,hbound P]
  refine ⟨u,⟨n,rfl⟩,mul_ne_zero (pow_ne_zero _ hb') ht,fun P hp => ?_,eq,pos⟩
  by_cases hP : P.val ∈ W.S.basicOpen b
  · exact (h P hp hP).trans_eq (eq P hP).symm
  exact (pos P hP).le

variable [IsAlgClosed k]

/-- Relative rank one and descent give an expression for an arbitrary
rational divisor, with no sign condition on its degree. -/
theorem relation_mod_floor (ha : NegativeFloor a K S B)
    (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    {M : Divisor X} (hr : RationalDiv M) :
    ∃ q : ℚ, Descends a.f (M - (q:ℝ) • S.divisor) := by
  obtain ⟨hf,hplt,_,_,_,_,_,hrank,hneg,_⟩ := ha
  have hx := hplt.1.2.1.1
  obtain ⟨C,_,hC,hzero⟩ := negative_test a hx hf hrank
  obtain ⟨r,hr'⟩ := ratDegree hx hf hr C
  obtain ⟨s,hs⟩ := ratDegree hx hf (rat_prime S) C
  have hs' := hC _ hneg
  refine ⟨r/s,hdesc _ (qcOfRat hf (rat_sub hr (rat_scale (rat_prime S) _))) (hzero _ ?_)⟩
  have rc := realCartierOfFactorial hf
  rw [degreeSub hx C (rc _) (rc _),degree_smul hx C (rc _),Rat.cast_div,← hr',← hs,
    div_mul_cancel₀ _ hs'.ne,sub_self]

/-- At a point of the old base choose a principal neighbourhood and a
global function in the complement algebra with the prescribed orders on it. -/
theorem local_floor_equation (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    {M : Divisor X} {L : Divisor W} (hr : RationalDiv M) (hp : PushesTo a M L)
    (hl : 0 ≤ L) (w : W.S) :
    ∃ (b : Γ(W.S,⊤)) (t : X.F) (m : ℕ), w ∈ W.S.basicOpen b ∧ t ≠ 0 ∧
      t ∈ Complement a D ∧ 0 < m ∧
      (∀ P : Prime W, P ≠ D → P.val ∈ W.S.basicOpen b →
        (ord P (a.pull.symm t) : ℝ) = (m:ℝ)*L P) ∧
      ∀ P : Prime W, P.val ∉ W.S.basicOpen b → 0 < ord P (a.pull.symm t) := by
  have hx := ha.2.1.1.2.1.1
  have hW := ha.2.2.2.2.2.2.1.2.1
  obtain ⟨q,m,hm,_,I,V,f,hV,hf,_⟩ := relation_mod_floor ha hdesc hr
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hV.ge (Opens.mem_top w))
  obtain ⟨b,hb,hb'⟩ := (isAffineOpen_top W.S).exists_basicOpen_le (⟨w,hi⟩ : V i) trivial
  have hb0 : b ≠ 0 := fun e => by simp [e] at hb'
  let u := a.pull.symm (f i)
  have hu : u ≠ 0 := (map_ne_zero _).mpr (hf i).1
  have hval (P : Prime W) (hP : P ≠ D) (h : P.val ∈ W.S.basicOpen b) :
      (ord P u : ℝ) = (m:ℝ)*L P := by
    obtain ⟨Q,hQ⟩ := (a.primeOver hW P).exists
    have hne : S ≠ Q := fun e => hP (Subtype.ext (hQ.symm.trans
      ((congrArg (fun R : Prime X => a.f R.val) e.symm).trans he)))
    have hi' : Q.val ∈ a.f ⁻¹ᵁ V i := by
      change a.f Q.val ∈ V i
      rw [hQ]
      exact hb h
    rw [← a.ord_pull hW hx Q P hQ,show a.pull u = f i from a.pull.apply_symm_apply _,
      ← (hf i).2 Q hi']
    simp [Finsupp.nsmul_apply,nsmul_eq_mul,hp P Q hQ,Prime.divisor,hne]
  obtain ⟨z,_,hz,hmz,heq,hpos⟩ := clear_off_prime hW D b hb0 u hu (fun P hP h => by
    have hn : 0 ≤ (ord P u : ℝ) := (hval P hP h).symm ▸ mul_nonneg (Nat.cast_nonneg _) (hl P)
    exact_mod_cast hn)
  refine ⟨b,a.pull z,m,hb',(map_ne_zero _).mpr hz,.inr ?_,hm,?_,?_⟩
  · simpa only [RingEquiv.symm_apply_apply] using hmz
  · intro P hP h
    rw [RingEquiv.symm_apply_apply,heq P h,hval P hP h]
  · simpa only [RingEquiv.symm_apply_apply] using hpos

theorem lost_prime_equation (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (P : Prime W) (hne : P ≠ D) (w : W.S) :
    ∃ (b : Γ(W.S,⊤)) (t : X.F), w ∈ W.S.basicOpen b ∧ t ≠ 0 ∧
      t ∈ Complement a D ∧ 0 < ord P (a.pull.symm t) ∧
      (∀ Q : Prime W, Q ≠ D → Q ≠ P → Q.val ∈ W.S.basicOpen b → ord Q (a.pull.symm t) = 0) ∧
      ∀ Q : Prime W, Q.val ∉ W.S.basicOpen b → 0 < ord Q (a.pull.symm t) := by
  have hW := ha.2.2.2.2.2.2.1.2.1
  obtain ⟨R,hR⟩ := (a.primeOver hW P).exists
  have hp : PushesTo a R.divisor P.divisor := by
    intro Q J hJ
    have hiff : R = J ↔ P = Q := by
      refine ⟨fun h => Subtype.ext (hR.symm.trans
        ((congrArg (fun T : Prime X => a.f T.val) h).trans hJ)),fun e => ?_⟩
      subst Q
      exact (a.primeOver hW P).unique hR hJ
    simp [Prime.divisor,Finsupp.single_apply,hiff]
  have hnon : 0 ≤ P.divisor := by
    intro Q
    simp [Prime.divisor,Finsupp.single_apply];split_ifs <;> simp
  obtain ⟨b,t,m,hb,ht,hc,hm,hval,hpos⟩ :=
    local_floor_equation hw ha he hdesc (rat_prime R) hp hnon w
  refine ⟨b,t,hb,ht,hc,?_,(fun Q hQ hQ' hv => ?_),hpos⟩
  · by_cases h : P.val ∈ W.S.basicOpen b
    · have e : (ord P (a.pull.symm t) : ℝ) = (m:ℝ) := by simpa [Prime.divisor] using hval P hne h
      exact_mod_cast (show (0:ℝ) < ord P (a.pull.symm t) by rw [e];exact_mod_cast hm)
    exact hpos P h
  · have e := hval Q hQ hv
    simpa [Prime.divisor,hQ'.symm] using e

end BCHM.Graphs
end
