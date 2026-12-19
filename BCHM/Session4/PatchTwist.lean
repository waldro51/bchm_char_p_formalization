module

public import BCHM.Session4.PatchMatch
public import BCHM.Session4.PatchResidue
public import BCHM.Session4.ExPullback
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y U W : Variety k}
    {V : W.S.Opens} {G F E : Divisor W} {q s : W.F}

/-- In the chosen frame for the weight, twisting the denominator is
exactly the change of the Cartier divisor. -/
theorem twistSection (hq : q ≠ 0)
    (h : ∀ P : Prime W, P.val ∈ V → G P = F P + (ord P q : ℝ)) (d : ℕ) :
    IsSection (d • G) V 1 s ↔ IsSection (d • F) V 1 (s*q^d) := by
  by_cases hs : s = 0
  · simp [hs,IsSection]
  rw [sectionOrders hs,sectionOrders (mul_ne_zero hs (pow_ne_zero _ hq))]
  refine forall_congr' fun P => forall_congr' fun hp => ?_
  rw [Finsupp.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,nsmul_eq_mul,h P hp,
    ord,ord,ord,Scheme.ord_mul hs (pow_ne_zero _ hq),Scheme.ord_pow,
    Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [mul_add,add_comm ((d : ℝ) * F P),← add_assoc]

theorem untwistSection (hq : q ≠ 0)
    (h : ∀ P : Prime W, P.val ∈ V → G P = F P + (ord P q : ℝ)) (d : ℕ)
    (hs : IsSection (d • F) V 1 s) : IsSection (d • G) V 1 (s/q^d) := by
  apply (twistSection hq h d).mpr
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ hq)]

theorem twistError (hq : q ≠ 0)
    (h : ∀ P : Prime W, P.val ∈ V → G P = F P + (ord P q : ℝ)) (d : ℕ)
    (hs : IsSection (d • (G-E)) V 1 s) : IsSection (d • (F-E)) V 1 (s*q^d) := by
  have he (P : Prime W) (hp : P.val ∈ V) :
      (G-E) P = (F-E) P + (ord P q : ℝ) := by
    rw [Finsupp.sub_apply,Finsupp.sub_apply,h P hp]
    ring
  exact (twistSection hq he d).mp hs

theorem pullFrameOrder (hx : IsNormal X.S) (hw : IsNormal W.S) (r : Modification W X)
    {M : Divisor X} (hm : Cartier M) (h : PullsTo r M F) (P : Prime W)
    {a : X.F} (ha : LocalEquation M (r.f P.val) a) :
    F P = (ord P (r.pull a) : ℝ) := by
  obtain ⟨V,hV,ha0,he⟩ := ha
  have hcoeff : PullbackCoeff r M P (ord P (r.pull a) : ℝ) := by
    refine ⟨V,1,fun _ => 1,fun _ => a,hV,fun _ => ha0,?_,by simp⟩
    intro Q hQ
    simpa using he Q hQ
  obtain ⟨_,_,hu⟩ := pullbackCoeffUnique hx hw r P M (Session1.realCartier hm)
  exact (hu _ (h P)).trans (hu _ hcoeff).symm

theorem nearTwistOrder (hx : IsNormal X.S) (hw : IsNormal W.S) (r : Modification W X)
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} (A : LocalStart R)
    {V : A.U.S.Opens} {u : X.F} {d : ℕ} {H : Divisor X}
    (hu : ∀ x ∈ A.f ⁻¹ᵁ V, LocalEquation (d • L) (A.i x) u)
    (hf : Cartier (d • H)) (hF : PullsTo r (d • H) F) (n : ℕ)
    (hg : Cartier (d • (H+n • L))) (hG : PullsTo r (d • (H+n • L)) G)
    (P : Prime W) (hp : P.val ∈ nearFibre A r V) :
    G P = F P + (ord P (r.pull (u^n)) : ℝ) := by
  obtain ⟨x,hx',he⟩ := (nearMem A r V _).mp hp
  have hloc : LocalEquation (d • L) (r.f P.val) u := he ▸ hu x hx'
  obtain ⟨O,a,ho,ha,ha'⟩ := hf (r.f P.val)
  have h₁ : LocalEquation (d • H) (r.f P.val) a := ⟨O,ho,ha,ha'⟩
  have h₂ : LocalEquation (d • (H+n • L)) (r.f P.val) (a*u^n) := by
    rw [smul_add,smul_comm d n]
    exact frameAdd h₁ (framePower hloc n)
  obtain ⟨_,_,hu0,_⟩ := hloc
  rw [pullFrameOrder hx hw r hg hG P h₂,pullFrameOrder hx hw r hf hF P h₁,
    map_mul,ord,Scheme.ord_mul ((map_ne_zero _).mpr ha)
      ((map_ne_zero _).mpr (pow_ne_zero n hu0)),Int.cast_add]
  rfl

end BCHM.BPF.Patch
end
