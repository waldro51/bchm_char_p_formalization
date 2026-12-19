module

public import BCHM.Session4.PointDegrees
public import BCHM.Session4.FibreDimensions
public import BCHM.Session3.FlipPositivity
public import BCHM.Foundations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session1 Session3.Open Session4 NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U W : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A} {D S : Divisor Y}

/-- Every curve on the new variety has a finite cover over the graph.
The degree of its weight on this cover is computed on the quotient. -/
theorem quotientCurve (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    (a : Modification Z R.W) (b : Modification Z Y)
    (hd : RCartier D) (hL : RCartier L)
    (hs : ∃ M H, PullsTo R.a L M ∧ PullsTo a M H ∧ PullsTo b D H)
    (v : Y.S ⟶ U.S) (C : Curve Y) :
    ∃ (E : Curve Z) (f : E.T.S ⟶ C.T.S) (n : ℕ), 0 < n ∧ Function.Surjective f ∧
      f ≫ C.f = E.f ≫ b.f ∧ (n : ℝ) * degree C D = mapDeg E (E.f ≫ a.f ≫ R.b) R.P := by
  have := pointSubsingleton R.point
  obtain ⟨E,f,hf,hfs,he,_⟩ := Foundations.liftCurve v b.f b.projective
    (Resolution.surjective b) C (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨n,e,hn,he',hd'⟩ := coverDegree f hfs
  have hk : f ≫ C.T.toSpec = E.T.toSpec := by
    rw [← C.overK,← Category.assoc,he,Category.assoc,b.projective.2,E.overK]
  refine ⟨E,f,n,hn,hfs,he,?_⟩
  obtain ⟨M,H,hM,hH,hD⟩ := hs
  obtain ⟨N,hN,hp⟩ := R.desc
  have hMN := samePullback R.a hx R.normal hL hM hN
  subst N
  have hr := pullRCartier R.a hx R.normal hL hM
  have h₀ := mapDegCover hz hy hy E C C.overK hk hfs n e he' hd' hd
  rw [he] at h₀
  have h₁ := mapDegPull hz hz hy E E.overK hd hD
  have h₂ := mapDegPull hz hz R.normal E E.overK hr hH
  have h₃ := mapQPull hz R.normal R.contraction.2.1 E (f := E.f ≫ a.f)
    (by rw [Category.assoc,a.projective.2,E.overK]) R.contraction.1.2 hr R.nef.1 hp
  rw [Category.assoc] at h₃
  exact h₀.symm.trans (h₁.symm.trans (h₂.trans h₃))

theorem weightCurves (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    (a : Modification Z R.W) (b : Modification Z Y)
    (hd : RCartier D) (hL : RCartier L)
    (hs : ∃ M H, PullsTo R.a L M ∧ PullsTo a M H ∧ PullsTo b D H)
    {v : Y.S ⟶ U.S} (hv : ProjectiveOver v)
    (he : b.f ⁻¹' support S = (a.f ≫ R.b) ⁻¹' {R.z}) :
    Nef v D ∧ ∀ C : Curve Y, degree C D = 0 →
      Disjoint (Set.range C.f) (support S) ∨ Set.range C.f ⊆ support S := by
  have := pointSubsingleton R.point
  have aux (C : Curve Y) : 0 ≤ degree C D ∧ (degree C D = 0 →
      Disjoint (Set.range C.f) (support S) ∨ Set.range C.f ⊆ support S) := by
    obtain ⟨E,f,n,hn,hf,hc,hdc⟩ := quotientCurve hx hy hz a b hd hL hs v C
    let g := E.f ≫ a.f ≫ R.b
    have hg : g ≫ R.Y.toSpec = E.T.toSpec := by
      simp only [g,Category.assoc,R.contraction.1.2,a.projective.2,E.overK]
    have eq (x : E.T.S) : C.f (f x) ∈ support S ↔ g x = R.z := by
      change (f ≫ C.f) x ∈ support S ↔ _
      rw [hc]
      exact Set.ext_iff.mp he (E.f x)
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    by_cases h : ∃ x y, g x ≠ g y
    · let B : Curve R.Y := ⟨E.T,E.normal,E.dim,E.proper,g,hg,h⟩
      change (n : ℝ) * degree C D = degree B R.P at hdc
      have hp := (nefCurveCriterion R.v R.projective R.contraction.2.1 _ R.nef.1).mp R.nef B
        (fun _ _ => Subsingleton.elim _ _)
      refine ⟨nonneg_of_mul_nonneg_right (hdc.symm ▸ hp) hn',fun h0 => .inl ?_⟩
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ hx
      obtain ⟨y,rfl⟩ := hf x
      have hh := R.pos B ⟨y,(eq y).mp hx⟩
      rw [h0,mul_zero] at hdc
      exact hh.ne hdc
    · push Not at h
      change (n : ℝ) * degree C D = mapDeg E g R.P at hdc
      unfold mapDeg at hdc
      rw [mapDegConst hz E h R.nef.1,csInf_singleton] at hdc
      refine ⟨((mul_eq_zero.mp hdc).resolve_left hn'.ne').ge,fun _ => ?_⟩
      by_cases h' : ∃ x, g x = R.z
      · obtain ⟨x,hx⟩ := h'
        right
        rintro _ ⟨z,rfl⟩
        obtain ⟨y,rfl⟩ := hf z
        exact (eq y).mpr ((h y x).trans hx)
      left
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,rfl⟩ hz'
      obtain ⟨y,rfl⟩ := hf z
      exact h' ⟨y,(eq y).mp hz'⟩
  exact ⟨(nefCurveCriterion v hv hy D hd).mpr (fun C _ => (aux C).1),fun C => (aux C).2⟩

theorem curveInChart (hy : IsNormal Y.S) (hx : IsNormal X.S)
    (t : X.S ⟶ Y.S) [IsOpenImmersion t] (ht : t ≫ Y.toSpec = X.toSpec)
    (C : Curve Y) (hc : Set.range C.f ⊆ Set.range t)
    (hd : RCartier D) :
    ∃ B : Curve X, Set.range (B.f ≫ t) = Set.range C.f ∧ degree B (divisor t D) = degree C D := by
  let f := IsOpenImmersion.lift t C.f hc
  have he : f ≫ t = C.f := IsOpenImmersion.lift_fac t C.f hc
  have hf : f ≫ X.toSpec = C.T.toSpec := by rw [← ht,← Category.assoc,he,C.overK]
  have hn : ∃ x y, f x ≠ f y := by
    obtain ⟨x,y,h⟩ := C.nonconstant
    refine ⟨x,y,fun h' => h ?_⟩
    rw [← he]
    exact congrArg t h'
  let B : Curve X := ⟨C.T,C.normal,C.dim,C.proper,f,hf,hn⟩
  have hh := mapDegRestriction hy hx hy C hf ht (restrict_real t hd)
  rw [he] at hh
  exact ⟨B,congrArg (fun q : C.T.S ⟶ Y.S => Set.range q) he,hh⟩

theorem negativeFibre (hy : IsNormal Y.S)
    (j : W.S ⟶ Y.S) (t : T.T.S ⟶ Y.S) [IsOpenImmersion j] [IsOpenImmersion t]
    (hj : j ≫ Y.toSpec = W.toSpec) (ht : t ≫ Y.toSpec = T.T.toSpec)
    (hout : ∀ x, t x ∉ Set.range j ↔ x ∈ support T.S)
    (hw : IsNormal W.S) (hc : Set.range j ∪ Set.range t = Set.univ)
    (hs : Set.range j = (support S)ᶜ) (he : divisor t S = T.S) (hr : RCartier S)
    (C : Curve Y) (h : Disjoint (Set.range C.f) (support S) ∨ Set.range C.f ⊆ support S) :
    degree C S ≤ 0 := by
  rcases h with h|h
  · have hi : Set.range C.f ⊆ Set.range j := by
      rw [hs]
      exact Set.disjoint_left.mp h
    obtain ⟨B,_,hb⟩ := curveInChart hy hw j hj C hi hr
    have hz : divisor j S = 0 := by
      ext P
      rw [coeff,Finsupp.zero_apply]
      apply Finsupp.notMem_support_iff.mp
      intro hp
      have hm := hs.subset (Set.mem_range_self (f := j) P.val)
      exact hm (Set.mem_iUnion₂.mpr ⟨prime j P,hp,subset_closure (Set.mem_singleton _)⟩)
    rw [← hb,hz,degreeZero hw]
  have hi : Set.range C.f ⊆ Set.range t := by
    intro y hy'
    exact (hc.symm.subset (Set.mem_univ y)).resolve_left (fun hj => (hs.subset hj) (h hy'))
  have hn := T.pair.1.1.1
  obtain ⟨B,hb,hd⟩ := curveInChart hy hn t ht C hi hr
  have hv : B.Vertical T.v := by
    have hz (x : B.T.S) : T.v (B.f x) = A.z := by
      have hm : t (B.f x) ∈ support S := by
        change (B.f ≫ t) x ∈ support S
        exact h (hb.subset (Set.mem_range_self x))
      change B.f x ∈ T.v ⁻¹' {A.z}
      rw [← T.fibre.2.2.1]
      exact (hout _).mp (fun hj => (hs.subset hj) hm)
    exact fun x y => (hz x).trans (hz y).symm
  have hneg := T.fibre.2.2.2
  have h' := (nefCurveCriterion T.v T.proper.1 hn _ hneg.1).mp hneg B hv
  rw [degreeNeg hn B (realOfQ T.fibre.1)] at h'
  rw [← hd,he]
  exact neg_nonneg.mp h'

end BCHM.BPF.Patch
end
