module

public import BCHM.Types.Bounded
public import BCHM.Intersection
public import BCHM.Session1.BoundedMixed
public import BCHM.Session1.SystemsOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed degrees and fixed components on a common graph -/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

/-! ## Numerical and discrepancy calculations used in the descent -/

-- @proof bir:boundP | 1465 | hard
/-- On the common graph, replacing nef factors by a multiple of P which
dominates H up to rational linear equivalence bounds the mixed degree by
the corresponding multiple of the top degree of P. -/
theorem boundedMixedDegree {f c : ℕ} (h : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (f+1)) (P H : Divisor X)
    (hP : NefByPerturbation P) (hH : NefByPerturbation H) (hc : 0 < c)
    (he : ∃ (n : ℕ) (D : Divisor X), 0 < n ∧ 0 ≤ D ∧ LinEq (n • (c • P - H)) D)
    (C : ℝ) (hC : I.value (fun _ => P) ≤ C) :
    I.value (Fin.cons P (fun _ => H)) ≤ (c : ℝ)^f * C := by
  obtain ⟨n,D,hn,hd,he⟩ := he
  let A (s : Finset (Fin f)) : Fin (f+1) → Divisor X :=
    Fin.cons P (fun i => if i ∈ s then H else P)
  have ha (s : Finset (Fin f)) (i : Fin (f+1)) : NefByPerturbation (A s i) := by
    cases i using Fin.cases with
    | zero => exact hP
    | succ i =>
      simp only [A,Fin.cons_succ]
      split <;> assumption
  have step (s : Finset (Fin f)) (i : Fin f) (hi : i ∉ s) :
      I.value (A (insert i s)) ≤ (c : ℝ) * I.value (A s) := by
    let g := fun J => I.value (Function.update (A s) i.succ J)
    have hl (B G : Divisor X) (t : ℝ) (hb : RCartier B) (hg : RCartier G) :
        g (B + t • G) = g B + t * g G :=
      I.linear _ _ _ _ _ (fun j => (ha s j).1) hb hg
    have hz : g 0 = 0 := by simpa using (hl 0 0 1 Session1.realZero Session1.realZero).symm
    have mul (B : Divisor X) (hb : RCartier B) (a : ℕ) :
        g (a • B) = (a : ℝ) * g B := by
      simpa only [hz,zero_add,Nat.cast_smul_eq_nsmul] using hl 0 B a Session1.realZero hb
    have hb : RCartier (c • P) := by
      simpa only [Nat.cast_smul_eq_nsmul] using Session1.realSmul hP.1 (c : ℝ)
    have hj := Session1.realSub hb hH.1
    have hk : RCartier (n • (c • P - H)) := by
      simpa only [Nat.cast_smul_eq_nsmul] using Session1.realSmul hj (n : ℝ)
    have hge : 0 ≤ g (n • (c • P - H)) :=
      Comparison.mixed_nonnegative h hp I (A s) (ha s) i.succ _ D hk hd he
    rw [mul _ hj] at hge
    have hn' := nonneg_of_mul_nonneg_right hge (Nat.cast_pos.mpr hn)
    have hdiff := hl (c • P) H (-1) hb hH.1
    rw [neg_one_smul,← sub_eq_add_neg,mul _ hP.1,neg_one_mul,← sub_eq_add_neg] at hdiff
    rw [hdiff] at hn'
    have h0 : g P = I.value (A s) := by
      have hh : A s i.succ = P := by simp [A,hi]
      exact congrArg I.value (hh ▸ Function.update_eq_self i.succ (A s))
    have h1 : g H = I.value (A (insert i s)) := by
      apply congrArg I.value
      funext j
      cases j using Fin.cases with
      | zero => simp [A,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero _))]
      | succ j =>
        by_cases hj : j = i
        · subst j; simp [A]
        simp [A,hj]
    rwa [h0,h1,sub_nonneg] at hn'
  have bound (s : Finset (Fin f)) : I.value (A s) ≤ (c : ℝ)^s.card * C := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : A ∅ = fun _ => P := by
        funext i
        cases i using Fin.cases <;> simp [A]
      simpa [h0] using hC
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact (step s i hi).trans (mul_le_mul_of_nonneg_left ih (Nat.cast_pos.mpr hc).le)
  simpa only [A,Finset.mem_univ,ite_true,Finset.card_univ,Fintype.card_fin] using bound Finset.univ

open BCHM.Session1

private theorem constantOrder {a : k} (ha : a ≠ 0) (P : Prime X) :
    ord P (algebraMap k X.F a) = 0 := by
  let g := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop).hom
  exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map g)
    (show P.val ∈ (⊤ : X.S.Opens) from trivial)

/-- The order bound is stable under arbitrary linear combinations over the
new field of constants. -/
private theorem spanOrder (hx : IsNormal X.S) (S : Set X.F) (P : Prime X) (v : ℝ)
    (h : ∀ s ∈ S, s ≠ 0 → v ≤ (ord P s : ℝ)) (s : X.F)
    (hs : s ∈ Submodule.span k S) : s ≠ 0 → v ≤ (ord P s : ℝ) := by
  induction hs using Submodule.span_induction with
  | mem x hx => exact h _ hx
  | zero => exact fun h => (h rfl).elim
  | add x y _ _ hx' hy' =>
    intro hne
    by_cases h₁ : x = 0
    · rw [h₁,zero_add] at hne ⊢; exact hy' hne
    by_cases h₂ : y = 0
    · rw [h₂,add_zero] at hne ⊢; exact hx' hne
    have := primeStalkDVR hx P
    apply (le_min (hx' h₁) (hy' h₂)).trans
    exact_mod_cast Scheme.ord_add (x := P.val) hne
  | smul a x _ ih =>
    rw [Algebra.smul_def]
    intro hne
    obtain ⟨ha,hx⟩ := mul_ne_zero_iff.mp hne
    have h₀ := constantOrder (show a ≠ 0 from fun h => ha (by simp [h])) P
    unfold ord at *
    rw [Scheme.ord_mul ha hx, h₀, zero_add]
    exact ih hx

private theorem principalReal {D : Divisor X} {x : X.F} (h : Principal D x) : RCartier D :=
  realCartier (fun _ => ⟨⊤, x, trivial, h.1, fun P _ => h.2 P⟩)

-- @proof bir:crepant | 1495 | hard
/-- On a model over the parameter field whose prime orders are displayed on
the total-space graph, crepant pullback gives the restricted hyperplane identity.
Every nonzero restricted section has effective divisor after subtracting
its degree times the crepant canonical trace. -/
theorem restrictedCrepant {L : Type u} [Field L] {W : Variety L}
    (K : Divisor X) (hx : IsNormal X.S) (hK : QCartier K)
    (hw : IsNormal W.S) (τ : X.F ≃+* W.F) (a : Modification Y X)
    (hy : IsNormal Y.S) (e : Prime W → Prime Y)
    (ho : ∀ E : Prime W, ∀ z : X.F, z ≠ 0 → ord E (τ z) = ord (e E) (a.pull z))
    (M Γ : Divisor W) (hp : ∀ E : Prime W, PullbackCoeff a K (e E) ((M+Γ) E))
    (r : ℕ) (f₀ : X.F) (hf : f₀ ≠ 0) (hsec : f₀ ∈ complete (-K) r)
    (G : Divisor X) (hg : Principal (G + r • K) f₀)
    (P : Divisor W) (hP : ∀ E, PullbackCoeff a G (e E) (P E)) :
    Principal (r • (M+Γ) + P) (τ f₀) ∧ 0 ≤ P ∧
      ∀ j : ℕ, ∀ z ∈ RestrictedSeries K τ j, z ≠ 0 →
        ∀ E : Prime W, (j : ℝ) * (M+Γ) E ≤ (ord E z : ℝ) := by
  have hsec' (j : ℕ) (x : X.F) (hx' : x ∈ complete (-K) j) (hne : x ≠ 0)
      (E : Prime W) : (j : ℝ) * (M+Γ) E ≤ (ord E (τ x) : ℝ) := by
    obtain ⟨Z, hZ, _⟩ := principalExists x hne
    have he : 0 ≤ Z + (-(j : ℝ)) • K := by
      intro P
      have hi := (unroundedSectionTest _ _ _ _ hne).mp hx' P trivial
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.zero_apply,
        smul_eq_mul, hZ.2, neg_mul, mul_neg] at hi ⊢
      exact hi
    have hc := realAdd (principalReal hZ) (realSmul (qCartierReal hK) (-(j : ℝ)))
    have hn := coeffNonneg hx hy hc he (coeffLinear (coeffPrincipal hZ) (hp E) (-(j : ℝ)))
    rw [ho E x hne]
    linarith
  have hpr : Principal (r • (M+Γ) + P) (τ f₀) := by
    refine ⟨(map_ne_zero_iff τ τ.injective).mpr hf,fun E => ?_⟩
    have hc := coeffLinear (hP E) (hp E) (r : ℝ)
    rw [Nat.cast_smul_eq_nsmul] at hc
    have he := (pullbackCoeffUnique hx hy a (e E) _ (principalReal hg)).unique hc
      (coeffPrincipal hg)
    rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, ho E f₀ hf, add_comm]
    exact he
  refine ⟨hpr, ?_, ?_⟩
  · intro E
    have h := hpr.2 E
    rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at h
    rw [Finsupp.zero_apply]
    linarith only [h, hsec' r f₀ hsec hf E]
  · intro j z hz hne E
    apply spanOrder hw (τ '' complete (-K) j) E _ _ z hz hne
    rintro _ ⟨x,hx',rfl⟩ hx0
    exact hsec' j x hx' ((map_ne_zero_iff τ τ.injective).mp hx0) E

-- @proof bir:fixed | 1516 | hard
/-- A logarithmic adjoint section missing the generic point of an exceptional
prime yields a lower bound for the fixed part at that prime in terms of the
bare log discrepancy. -/
theorem fixedOrder [IsAlgClosed k] (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (K G : Divisor X) (hK : QCartier K) (hG : QCartier G)
    (L P M : Divisor Y) (hl : PushesTo a L K) (he : IsCanonical L)
    (hp : PullsTo a G P) (hm : M ≤ P)
    (E : Prime Y) (hex : Order.coheight (a.f E.val) ≠ 1)
    (d : ℝ) (hd : PullbackCoeff a K E (1 + L E - d))
    (m : ℕ) (z : Y.F) (hz : IsSection (L + E.divisor + m • M) ⊤ 1 z)
    (hne : z ≠ 0) (hmiss : (L + E.divisor + m • M) E + (ord E z : ℝ) = 0)
    (hi : IntegralDiv M) : d ≤ (m : ℝ) * (P-M) E := by
  obtain ⟨x,rfl⟩ := a.pull.surjective z
  obtain ⟨Z,hZ,_⟩ := principalExists x ((map_ne_zero_iff a.pull a.pull.injective).mp hne)
  have hc := realAdd (realAdd (qCartierReal hK) (realSmul (qCartierReal hG) (m : ℝ)))
    (principalReal hZ)
  have heff : 0 ≤ K + (m : ℝ) • G + Z := by
    intro Q
    obtain ⟨T,hT,_⟩ := a.primeOver hx Q
    have ht : T ≠ E := fun h => hex (by rw [← h,hT]; exact Q.property)
    have hdiv : E.divisor T = 0 := by simp [Prime.divisor, Ne.symm ht]
    have hsec := (unroundedSectionTest _ _ _ _ hne).mp hz T trivial
    have hV := coeffSource hx hy (principalReal hZ) (coeffPrincipal (a := a) (E := T) hZ) Q hT
    have hG' := coeffSource hx hy (qCartierReal hG) (hp T) Q hT
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul,
      Finsupp.zero_apply, Nat.cast_one, hdiv, hl Q T hT, hV, ← hG'] at hsec ⊢
    linarith only [hsec, mul_le_mul_of_nonneg_left (hm T) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hbound := coeffNonneg hx hy hc heff
    (coeffAdd (coeffLinear hd (hp E) (m : ℝ)) (coeffPrincipal hZ))
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul,
    Prime.divisor, Finsupp.single_eq_same] at hmiss ⊢
  linarith only [hbound,hmiss]

end BCHM.Bounded
end
end
