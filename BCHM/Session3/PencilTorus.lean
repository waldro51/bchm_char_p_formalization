module
public import BCHM.Session3.PencilRestore
import BCHM.Session3.GraphSlope
import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Failure of finite generation on the torus gives an affine window
of failure for the full crepant transform. Neither original axis reaches
this window. The exceptional component is anti-ample there. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {g : Pencil J}
  {p : ℕ} {B : Divisor X}

theorem anti_slope (a : Modification X W) (hx : IsNormal X.S) (hf : QFactorial X)
    {P G : Divisor X} (ha : Ample a.f (-P)) {q : ℚ} (hq : 0 < q)
    (he : QPrincipal (G-(q:ℝ) • P)) : Ample a.f (-G) := by
  apply qprincipal_ample _ a.projective hx hf (scale ha (Rat.cast_pos.mpr hq))
  rw [smul_neg,show -G - -((q:ℝ) • P) = -(G-(q:ℝ) • P) by abel]
  simpa using qprincipal_scale he (-1)

theorem Full.rational (H : Full g B) (h : Prepared p D B) : RationalDiv H.G := by
  intro Q
  by_cases he : Q = g.E
  · subst Q; exact ⟨1,by simp [H.one]⟩
  obtain ⟨P,_,eq⟩ := H.strict Q he
  rw [eq]
  exact h.data.rat P

theorem Full.window (H : Full g B) (h : Prepared p D B) (hg : g.Properties)
    (hf : ¬ LocalFG g.f.f g.P g.torus) :
    ∃ V : Window g.f H.K H.G, Set.range V.j ⊆ g.torus := by
  have hy := g.gx.1
  have hv := g.gw.1
  obtain ⟨q,hq,he⟩ := H.slope
  obtain ⟨m,hm,hM⟩ := qcOfRat hg.1 (ratAdd (ratOfCanonical H.canonical) (H.rational h))
  obtain ⟨A,ha,hA⟩ := Resolution.push_integral g.f hv _ hM
  obtain ⟨F,hF,_⟩ := pushforwardUnique g.f hv hy g.P
  have hint : IntegralDiv F := by
    intro P
    obtain ⟨Q,hQ⟩ := (g.f.primeOver hv P).exists
    rw [← hF P Q hQ]
    exact hg.2.2.2.2.1 Q
  have ht := shift_base g.f hy hv hA hF he
  have hi : Open.divisor (Y := g.V) (𝟙 g.V.S) A = A := by
    ext P; exact congrArg A (Subtype.ext rfl)
  have hshift := show QCartier (Open.divisor (Y := g.V) (𝟙 g.V.S) A -
      ((m:ℝ)*(q:ℝ)) • F) from by rw [hi];exact ht
  by_contra hh
  apply hf
  intro V hn hs
  refine local_generation g.f hy hv H.K H.G hm ha hA g.f hy hg.2.1 (𝟙 g.V.S)
    (Category.id_comp _) hint hF (mul_pos (Nat.cast_pos.mpr hm) (Rat.cast_pos.mpr hq))
    hshift (V.val : Set g.V.S) ?_ V (Set.Subset.refl _)
  intro x hx hf'
  obtain ⟨Z,_,hz⟩ := Reduction.window hg.2.2.2.1 x hf' V.val hx
  exact hh ⟨Z,hz.trans hs⟩

theorem no_axes (hg : g.Properties) (Q : Prime g.Y) (ht : g.f.f Q.val ∈ g.torus) :
    g.r.f Q.val ≠ D.S.val ∧ g.r.f Q.val ≠ D.A.val := by
  let z := g.s.pull (D.f.pull.symm J.μ)
  have hmu : g.f.pull z = g.r.pull J.μ := by
    unfold z
    rw [Modification.pull_comp g.s g.f (Resolution.compose D.f g.r) g.comm,
      ← Modification.pull_comp D.f g.r _ rfl,D.f.pull.apply_symm_apply]
  have nonneg (t : g.V.F) (h : Reg (g.f.f Q.val) t) :
      0 ≤ (ord Q (g.f.pull t) : ℝ) := by
    obtain ⟨v,rfl⟩ := h
    exact g.f.pull_germ_nonneg Q (specializes_refl _) v
  have h0 : (ord Q (g.r.pull J.μ) : ℝ) = 0 := by
    rw [← hmu]
    refine le_antisymm ?_ (nonneg z ht.1)
    have h := nonneg z⁻¹ ht.2
    simpa only [map_inv₀,ord,Scheme.ord_inv,Int.cast_neg,neg_nonneg] using h
  obtain ⟨_,_,_,_,_,_,_,S,A,hS,hA,_,_,he,_⟩ := hg
  have hne : S ≠ A := fun e => D.distinct (Subtype.ext
    (hS.symm.trans ((congrArg (fun P : Prime g.Y => g.r.f P.val) e).trans hA)))
  rw [← he.2,Finsupp.sub_apply] at h0
  constructor
  · intro hq
    obtain rfl := (g.r.primeOver D.dlt.1.2.1.1 D.S).unique hS hq
    have := J.pos.1.ne'
    simp [Prime.divisor,hne.symm,this] at h0
  · intro hq
    obtain rfl := (g.r.primeOver D.dlt.1.2.1.1 D.A).unique hA hq
    have := J.pos.2.ne'
    simp [Prime.divisor,hne,this] at h0

theorem anti_exceptional (H : Full g B) (hg : g.Properties)
    (V : Window g.f H.K H.G) (ht : Set.range V.j ⊆ g.torus) :
    Ample V.b.f (Open.divisor V.i (-g.E.divisor)) := by
  have hh := hg.2.2.2.2.2.1
  obtain ⟨S,A,hS,_,hT,_⟩ := hg.2.2.2.2.2.2.2
  have he : QPrincipal (D.S.divisor-(↑(1:ℚ):ℝ) • D.S.divisor) := by
    refine ⟨1,1,one_pos,one_ne_zero,fun P => ?_⟩
    simp [ord]
  have hT' := pull_slope g _ _ hT 1 he
  have hneg := anti_slope g.f g.gx.1 hg.1 hh one_pos hT'
  have hzero : Open.divisor V.i S.divisor = 0 := by
    ext P
    have hm : g.f.f (V.i P.val) ∈ Set.range V.j := by
      change V.i P.val ∈ g.f.f ⁻¹' Set.range V.j
      rw [← V.image]
      exact Set.mem_range_self _
    have hn : S ≠ Open.prime V.i P := fun e => (no_axes hg (Open.prime V.i P) (ht hm)).1
      ((congrArg (fun Q : Prime g.Y => g.r.f Q.val) e.symm).trans hS)
    simp [Prime.divisor,hn]
  have hp := Open.ample V.i V.j V.comm V.image hneg
  have hEq : Open.divisor V.i (-(S.divisor+J.a • g.E.divisor)) =
      J.a • Open.divisor V.i (-g.E.divisor) := by
    rw [show Open.divisor V.i (-(S.divisor+J.a • g.E.divisor)) =
      -(Open.divisor V.i S.divisor+J.a • Open.divisor V.i g.E.divisor) by ext; rfl,hzero,zero_add]
    ext P
    simp [Open.coeff]
  rw [hEq] at hp
  have hj : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hj
  have hpos : 0 < (J.a:ℝ) := Nat.cast_pos.mpr ha
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hp
  simpa only [inv_smul_smul₀ hpos.ne'] using scale hp (inv_pos.mpr hpos)

end BCHM.Graphs.Reduction
end
