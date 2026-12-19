module

public import BCHM.Session2.Sections
import BCHM.Session1.Linear
import BCHM.Session1.SystemsTwists
import BCHM.Session3.GStepsSupport
public import BCHM.Session3.AmpleModels
public import BCHM.Session2.ResolutionProduct
import BCHM.Divisors

/-! Affine nonvanishing opens of an ample Cartier multiple descend through a
normal modification carrying the same polarization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {W X Y Z : Variety k}

private theorem principalPull (a : Modification W X) {D : Divisor X} {T : Divisor W}
    {u : X.F} (h : Principal D u) (ht : Principal T (a.pull u)) : PullsTo a D T := by
  have he : EquationOn D ⊤ u := ⟨h.1, fun P _ => h.2 P⟩
  intro E
  rw [ht.2]
  exact he.pullCoeff a E trivial

private theorem addPrincipalIndex {D J : Divisor X} {v : X.F} (h : QCartier D)
    (hj : Principal J v) (s : ℕ) : QCartier (J + s • D) := by
  obtain ⟨m, hm, hc⟩ := h
  have hJ : Cartier J := fun _ => ⟨⊤, v, trivial, hj.1, fun P _ => hj.2 P⟩
  refine ⟨m, hm, ?_⟩
  rw [smul_add, smul_comm m s]
  exact cartierAdd (cartierNat hJ _) (cartierNat hc _)

private theorem outsideSupport {D : Divisor X} {x : X.S} {V : X.S.Opens} (hv : x ∈ V)
    (h : ∀ P : Prime X, P.val ∈ V → D P = 0) : x ∉ support D := by
  intro hx
  obtain ⟨P, hp, he⟩ := Set.mem_iUnion₂.mp hx
  exact Finsupp.mem_support_iff.mp hp (h P
    ((specializes_iff_mem_closure.mpr he).mem_open V.isOpen hv))

theorem factorPolarization (a : Modification W X) (b : Modification W Y)
    (hw : IsNormal W.S) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (π : Y.S ⟶ Z.S) (hz : IsAffine Z.S) {D : Divisor X} {G : Divisor Y} {L : Divisor W}
    (hd : QCartier D) (hg : QCartier G) (ha : Ample π G)
    (hl : PullsTo a D L) (hr : PullsTo b G L) :
    ∃ f : X.S ⟶ Y.S, a.f ≫ f = b.f := by
  obtain ⟨l, _, h⟩ := Session3.Models.ampleMultiple (Bounded.rationalOfQCartier hg) ha
  apply Session3.Models.descend_graph a b.f hx
  intro x
  obtain ⟨w, rfl⟩ := Graphs.modification_surj a x
  obtain ⟨m, u, V, _, hs, hv, hv', hV⟩ := h.2 ⟨⊤, isAffineOpen_top _⟩ (b.f w) trivial
  obtain ⟨hu, O, ho, hO⟩ := ((hV _).mp hv).2
  let v := a.pull.symm (b.pull u)
  obtain ⟨J, hj, _⟩ := principalExists v ((map_ne_zero _).mpr ((map_ne_zero _).mpr hu))
  obtain ⟨K, hk, _⟩ := principalExists u hu
  obtain ⟨T, ht, _⟩ := principalExists (b.pull u) ((map_ne_zero _).mpr hu)
  have hap : PullsTo a J T := principalPull a hj (by simpa [v] using ht)
  have hbp := principalPull b hk ht
  let s := m*l
  have hp : PullsTo a (J+s • D) (T+s • L) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullbackLinear a _ _ _ _ hap hl (s : ℝ)
  have hq : PullsTo b (K+s • G) (T+s • L) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullbackLinear b _ _ _ _ hbp hr (s : ℝ)
  have he (Q : Prime Y) : (K+s • G) Q = (ord Q u : ℝ) + m * (l • G) Q := by
    rw [Finsupp.add_apply, hk.2, show s = m*l from rfl, mul_smul, Finsupp.smul_apply,
      nsmul_eq_mul]
  have heY : 0 ≤ K+s • G := by
    intro Q
    rw [Finsupp.zero_apply, he]
    exact (unroundedSectionTest _ _ _ _ hu).mp hs Q trivial
  have heX : 0 ≤ J+s • D := by
    intro P
    obtain ⟨E, he', _⟩ := a.primeOver hx P
    rw [Finsupp.zero_apply, ← hp.pushesTo hx hw P E he']
    exact (hq E).nonneg hy heY
  have heq : a.f ⁻¹' support (J+s • D) = b.f ⁻¹' support (K+s • G) :=
    (Graphs.pull_support_eq hx hw (addPrincipalIndex hd hj _) heX hp).symm.trans
      (Graphs.pull_support_eq hy hw (addPrincipalIndex hg hk _) heY hq)
  let U : X.S.Opens := ⟨(support (J+s • D))ᶜ, (Graphs.support_closed _).isOpen_compl⟩
  have hmem (z : W.S) : a.f z ∈ U ↔ b.f z ∉ support (K+s • G) := by
    change z ∉ a.f ⁻¹' support (J+s • D) ↔ _
    rw [heq]
    rfl
  refine ⟨U, V, (hmem w).mpr (outsideSupport ho (fun P hP => (he P).trans (hO P hP))),
    hv', fun z hz' => ?_⟩
  apply (hV _).mpr
  refine ⟨trivial, hu, ⟨(support (K+s • G))ᶜ, (Graphs.support_closed _).isOpen_compl⟩,
    (hmem z).mp hz', fun Q hQ => ?_⟩
  rw [← he]
  exact by_contra fun hne => hQ (Graphs.support_of_coeff hne)

variable {n : ℕ} {A : Setup k n}

theorem Target.onGraph (T : Target A) (c : Modification W T.V) (s : A.S.F) :
    (Resolution.compose T.π c).pull (T.transport s) = c.pull (T.r.pull s) := by
  change c.pull (T.π.pull (T.π.pull.symm (T.r.pull s))) = _
  rw [RingEquiv.apply_symm_apply]

end BCHM.Comparison
end
end
