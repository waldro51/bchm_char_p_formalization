module

public import BCHM.Session1.KleimanCount
public import BCHM.Session1.KleimanLower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply the secant bound to an ample system T and a free system H.
The fixed-divisor comparison measures the change on adding qaH to mT
by the change on adding qdT. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {T H D : Divisor X}

lemma natCartier (h : Cartier H) (m : ℕ) : Cartier (m • H) := by
  intro x
  obtain ⟨V,f,hx,hf,hV⟩ := h x
  exact ⟨V,f^m,hx,pow_ne_zero _ hf,fun P hp => by simp [hV P hp,ord,nsmul_eq_mul]⟩

lemma subCartier (hd : Cartier D) (hh : Cartier H) : Cartier (D-H) := by
  rw [sub_eq_add_neg]
  exact cartier_add hd (cartier_neg hh)

lemma monotone_size (hx : IsNormal X.S) (hf : FiniteSpaces X) (ht : Cartier T)
    (he : 0 ≤ T) : Monotone (fun m : ℕ => size (m • T)) := by
  intro i j hij
  have := hf _ (natCartier ht j)
  apply Submodule.finrank_mono
  intro t h
  by_cases h0 : t = 0
  · rw [h0];exact zero_mem _
  apply (mem hx h0).mpr
  intro P
  exact ((mem hx h0).mp h P).trans (add_le_add le_rfl
    ((show i • T ≤ j • T from nsmul_le_nsmul_left he hij) P))

lemma convex_forward (hx : IsNormal X.S) (hf : FiniteSpaces X)
    (ht : Cartier T) (h : Pencil T) (d t : ℕ) :
    2*size ((t+d) • T) ≤ size (t • T) + size ((t+d+d) • T) := by
  have hh := pencil_second_difference hx hf (natCartier ht (t+d)) (natCartier ht d)
    (h.multiple d)
  rw [show (t+d) • T - d • T = t • T by rw [add_nsmul,add_sub_cancel_right],add_comm (size _)] at hh
  simpa only [add_nsmul] using hh

lemma convex_back (hx : IsNormal X.S) (hf : FiniteSpaces X)
    (hd : Cartier D) (hh : Cartier H) (h : Pencil H) (l : ℕ) :
    (l+1)*size D ≤ size (D-l • H)+l*size (D+H) := by
  let Z (i : ℕ) := size (D-i • H)
  have he : Z 0 = size D := by simp [Z]
  rw [← he]
  change _ ≤ Z l + _
  refine convex_steps Z (size (D+H)) ?_ ?_ l
  · rw [he,show Z 1 = size (D-H) by simp [Z],add_comm (size _)]
    exact pencil_second_difference hx hf hd hh h
  intro j
  have hi := pencil_second_difference hx hf (subCartier hd (natCartier hh (j+1))) hh h
  rw [show D-(j+1) • H+H = D-j • H by rw [succ_nsmul,← sub_sub,sub_add_cancel],
    show D-(j+1) • H-H = D-(j+2) • H by rw [sub_sub,← succ_nsmul],
    add_comm (size _)] at hi
  exact hi

theorem subtract_sections (hx : IsNormal X.S) (hf : FiniteSpaces X)
    (hu : IsIso U.toSpec) (ht : AmpleCartier π T) (pt : Pencil T)
    (hh : Cartier H) (ph : Pencil H)
    {n : ℕ} (hn : 2 ≤ n) (hdim : topologicalKrullDim X.S = n)
    {d a r c q : ℕ} (hd : 0 < d) (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) (hq : 0 < q)
    (hgap : (2*(2^(n+1)+1))*d*c < r*a)
    (hhi : ∃ R, ∀ᶠ m : ℕ in atTop, size (m • T) ≤ R*m^n)
    (hfix : ∀ᶠ m : ℕ in atTop, size ((m+1) • T+(q*a) • H) + size ((m+q*d) • T) ≤
      size ((m+1+q*d) • T) + size (m • T+(q*a) • H)) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : X.F, z ≠ 0 ∧
      IsSection (m • (r • T - c • H) - (q*a) • H) ⊤ 1 z := by
  let A (m : ℕ) := size (m • T)
  let B (m : ℕ) := size (m • T+(q*a) • H)
  obtain ⟨b,hb,hl⟩ := sections_lower hf hu ht hdim
  have hlo : ∀ C : ℕ, ∀ᶠ m in atTop, C*m ≤ A m := by
    refine lower_of_multiple (monotone_size hx hf ht.1 pt.1) hb hn (fun m => ?_)
    change _ ≤ size ((m*b) • T)
    rw [size,scale_space]
    exact hl m
  obtain ⟨j,hj,hj'⟩ := survives A B n d a r c q hd ha hr hc hq hgap hhi hlo
    (convex_forward hx hf ht.1 pt (q*d)) hfix
  let m := r*a*(q*d)*j
  let l := j*d*c+1
  have hv := convex_back hx hf (natCartier ht.1 m) (natCartier hh (q*a))
    (ph.multiple (q*a)) l
  have hp : 0 < size (m • T-l • (q*a) • H) := by
    change l*B m < (l+1)*A m at hj'
    change (l+1)*A m ≤ _ + l*B m at hv
    exact Nat.pos_of_ne_zero fun e => by rw [e,zero_add] at hv; exact hj'.not_ge hv
  let M := a*(q*d)*j
  have he : m • T-l • (q*a) • H = M • (r • T - c • H) - (q*a) • H := by
    rw [smul_sub,smul_smul,smul_smul,smul_smul,sub_sub,← add_nsmul]
    rw [show m = M*r by unfold M m;ring,show l*(q*a) = M*c+q*a by unfold M l;ring]
  rw [he] at hp
  refine ⟨M,by unfold M; positivity,?_⟩
  by_contra! hn'
  have hz : sections (M • (r • T - c • H) - (q*a) • H) 1 = ⊥ :=
    eq_bot_iff.mpr (Submodule.span_le.mpr fun z hz => by
      apply (Submodule.mem_bot k).mpr
      exact Classical.byContradiction fun h => hn' z h hz)
  rw [size,hz,finrank_bot] at hp
  exact hp.false

end BCHM.Session1.Kleiman
end
