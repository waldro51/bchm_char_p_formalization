module
public import BCHM.GraphsSteps
public import BCHM.Numerical
public import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session3.FlipPositivity
import BCHM.Session1.BBRestriction
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

/-! A uniform list of numerical rays on all restrictions of one stage.
An ample summand restored on the original stage controls representatives
of the negative rays even when new extremal rays appear after shrinking. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3
variable {k : Type u} [Field k] {X Y W V : Variety k}

/-- A curve on an open stage, viewed on the original model. -/
def extend (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (C : Curve Y) : Curve X :=
  ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ i,
    by rw [Category.assoc,hi,C.overK],by
      obtain ⟨x,y,hxy⟩ := C.nonconstant
      exact ⟨x,y,fun h => hxy (i.isOpenEmbedding.injective h)⟩⟩

theorem vertical {π : X.S ⟶ W.S} {ρ : Y.S ⟶ V.S}
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) (he : i ≫ π = ρ ≫ j) {C : Curve Y} (hv : C.Vertical ρ) :
    (extend i hi C).Vertical π := by
  intro x y
  change (i ≫ π) (C.f x) = (i ≫ π) (C.f y)
  rw [he]
  exact congrArg j (hv x y)

variable [alg : IsAlgClosed k]
include alg

theorem degree_open (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (C : Curve Y) (D : Divisor X) (hd : RCartier D) :
    degree C (Open.divisor i D) = degree (extend i hi C) D := by
  have hres := Open.restrict_real i hd
  generalize Open.divisor i D = G at hres ⊢
  obtain ⟨n,c,A,L,h,rfl,rfl⟩ := hres
  choose F hF using fun r => Session1.restrictCartier_exists hx (extend i hi C).f (h r).1
  have h₁ : Restricts (extend i hi C).f (∑ r, c r • A r) (∑ r, c r • F r) :=
    ⟨n,c,A,F,hF,rfl,rfl⟩
  have h₂ : Restricts C.f (∑ r, c r • L r) (∑ r, c r • F r) :=
    ⟨n,c,L,F,fun r => Session1.restrictCartierThrough hx (h r) (hF r),rfl,rfl⟩
  exact (Session1.degree_value hy C h₂).trans (Session1.degree_value hx _ h₁).symm

/-- The finite set is fixed before choosing the smaller open. -/
def classes (s : Stage W) (H : Divisor s.X) (n : ℕ) (U : Set W.S) : Set (CurveClass s.X) :=
  {α | ∃ C : Curve s.X, C.Vertical s.π ∧ C.cls = α ∧ degree C H ≤ 2*((n:ℝ)-1) ∧
    ∀ x, s.π (C.f x) ∈ U}

theorem finite_classes (s : Stage W) {H : Divisor s.X} (ha : Ample s.π H)
    (n : ℕ) (U : Set W.S) : (classes s H n U).Finite := by
  refine (boundedCurveClasses s.π s.proj s.pair.1.2.1.1 H ha (2*((n:ℝ)-1))).subset ?_
  rintro _ ⟨C,hc,rfl,hd,_⟩
  exact ⟨C,hc,rfl,hd⟩

theorem classes_mono (s : Stage W) (H : Divisor s.X) (n : ℕ) {U U' : Set W.S}
    (h : U' ⊆ U) : classes s H n U' ⊆ classes s H n U := by
  rintro _ ⟨C,hc,rfl,hd,hC⟩
  exact ⟨C,hc,rfl,hd,fun x => h (hC x)⟩

structure Margin (s : Stage W) (A H : Divisor s.X) : Prop where
  pair : Dlt s.K A
  ample : Ample s.π H
  nonneg : 0 ≤ H
  fraction : H ≤ Fraction A
  degree_eq : ∀ C : Curve s.X, C.Vertical s.π → degree C (s.K+A) = degree C s.D
  retain : ∀ P, s.B P = 1 → A P = 1

theorem Margin.lower {s : Stage W} {A H : Divisor s.X} (h : Margin s A H) :
    0 ≤ A-H ∧ A-H ≤ A ∧ ∀ P, s.B P = 1 → (A-H) P = 1 := by
  refine ⟨sub_nonneg.mpr (h.fraction.trans ?_),sub_le_self _ h.nonneg,fun P hP => ?_⟩
  · intro Q
    rw [Fraction,Finsupp.filter_apply]
    split
    · exact le_rfl
    · exact h.pair.1.1 Q
  · have hh := h.fraction P
    rw [Fraction,Finsupp.filter_apply,if_neg (not_not.mpr (h.retain P hP))] at hh
    rw [Finsupp.sub_apply,h.retain P hP,le_antisymm hh (h.nonneg P),sub_zero]



/-- On an arbitrary base shrinking, a negative extremal ray seeing
a floor has a generator in the same fixed list of classes. -/
theorem Margin.generator {s : Stage W} {A H : Divisor s.X} (h : Margin s A H)
    (len : LengthOn Y) (n : ℕ)
    (ρ : Y.S ⟶ V.S) (hρ : ProjectiveOver ρ)
    (hn : topologicalKrullDim Y.S = n) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (i : Y.S ⟶ s.X.S) [IsOpenImmersion i] (hi : i ≫ s.X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) (he : i ≫ s.π = ρ ≫ j)
    (α : CurveClass Y) (hα : Extremal ρ α) (hfloor : SeesFloor (Open.divisor i s.B) α)
    (hneg : α (Open.divisor i s.D) < 0) (ha : 0 < α (Open.divisor i H)) :
    ∃ C : Curve Y, C.Vertical ρ ∧
      (extend i hi C).cls ∈ classes s H n (Set.range j) ∧
      ∃ u : ℝ, 0 < u ∧ C.cls = u • α := by
  have hx := s.pair.1.2.1.1
  have rc := realCartierOfFactorial hf
  obtain ⟨h₀,hle,hret⟩ := h.lower
  let K := Open.divisor i s.K
  let B := Open.divisor i (A-H)
  have hb : Dlt K B := Open.dlt i hi hy s.fac hf h.pair h₀ hle
  have hfl : SeesFloor B α := by
    obtain ⟨P,hP,hp⟩ := hfloor
    exact ⟨P,hret (Open.prime i P) hP,hp⟩
  have heq : α (Open.divisor i (s.K+A)) = α (Open.divisor i s.D) := by
    refine Session1.cone_eq (rc _) (rc _) ?_ hα.1
    intro C hv
    rw [degree_open hx hy i hi C _ (realCartierOfFactorial s.fac _),
      degree_open hx hy i hi C _ (realCartierOfFactorial s.fac _)]
    exact h.degree_eq _ (vertical i hi j he hv)
  have he' : Open.divisor i (s.K+A) = K+B+(1:ℝ) • Open.divisor i H := by
    ext P
    simp only [K,B,one_smul,Open.coeff,Finsupp.add_apply,Finsupp.sub_apply]
    abel
  rw [he',Session1.cone_linear hy (rc _) (rc _) _ hα.1,one_mul] at heq
  obtain ⟨C,hC,_,⟨u,hu,hce⟩,hpos,hbound⟩ :=
    len n hn hf ρ hρ K B hb α hα hfl (by linarith)
  have deg (D : Divisor Y) : degree C D = u * α D := by
    simpa [Curve.cls,rc D] using congrFun hce D
  have hpos' : 0 < u := lt_of_le_of_ne hu (by
    intro e
    rw [deg,← e,zero_mul,neg_zero] at hpos
    exact (lt_irrefl _ hpos))
  refine ⟨C,hC,⟨extend i hi C,vertical i hi j he hC,rfl,?_,?_⟩,u,hpos',hce⟩
  · rw [← degree_open hx hy i hi C H (realCartierOfFactorial s.fac _),deg]
    rw [deg] at hbound
    have hn' := mul_lt_mul_of_pos_left (heq.trans_lt hneg) hpos'
    rw [mul_add,mul_zero] at hn'
    linarith only [hbound,hn']
  · intro x
    exact ⟨ρ (C.f x),congrArg (fun a : Y.S ⟶ W.S => a (C.f x)) he.symm⟩


omit alg in
theorem lift_curve {π : X.S ⟶ W.S} {ρ : Y.S ⟶ V.S}
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) [IsOpenImmersion j] (he : i ≫ π = ρ ≫ j)
    (hr : Set.range i = π ⁻¹' Set.range j) (C : Curve X) (hv : C.Vertical π)
    (hc : ∀ x, π (C.f x) ∈ Set.range j) :
    ∃ E : Curve Y, E.Vertical ρ ∧ extend i hi E = C := by
  have hsub : Set.range C.f ⊆ Set.range i := by
    rw [hr]
    rintro _ ⟨x,rfl⟩
    exact hc x
  let g := IsOpenImmersion.lift i C.f hsub
  have hg : g ≫ i = C.f := IsOpenImmersion.lift_fac _ _ _
  have hmap (x) : i (g x) = C.f x := congrArg (fun a : C.T.S ⟶ X.S => a x) hg
  let E : Curve Y := ⟨C.T,C.normal,C.dim,C.proper,g,by
    rw [← hi,← Category.assoc,hg,C.overK],by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact ⟨x,y,fun e => hxy (by rw [← hmap x,← hmap y,e])⟩⟩
  refine ⟨E,fun x y => ?_,?_⟩
  · apply j.isOpenEmbedding.injective
    change (ρ ≫ j) (g x) = (ρ ≫ j) (g y)
    rw [← he,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hmap,hmap]
    exact hv x y
  · simp only [extend,E,hg]

theorem equal_open_classes (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (hf' : QFactorial Y)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    {C E : Curve Y} (he : (extend i hi C).cls = (extend i hi E).cls) :
    C.cls = E.cls := by
  ext D
  let G := D.embDomain (Open.prime i)
  have hG : Open.divisor i G = D := by ext P; simp [G]
  have he' := congrFun he G
  have hu : RCartier G := realCartierOfFactorial hf _
  have hd : RCartier D := realCartierOfFactorial hf' _
  have hh : degree (extend i hi C) G = degree (extend i hi E) G := by
    simpa [Curve.cls,hu] using he'
  rw [← degree_open hx hy i hi C G hu,← degree_open hx hy i hi E G hu,hG] at hh
  simpa [Curve.cls,hd] using hh


/-- Being contracted by the chosen wall is invariant under equality of
the numerical classes on the current stage. -/
theorem vertical_of_equal {Z : Variety k} {ρ : Y.S ⟶ V.S}
    (g : Modification Y Z) (q : Z.S ⟶ V.S) (hq : ProjectiveOver q) (he : g.f ≫ q = ρ)
    (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {C E : Curve Y} (hv : C.Vertical g.f) (hE : E.Vertical ρ) (h : E.cls = C.cls) :
    E.Vertical g.f := by
  obtain ⟨A,hA,_⟩ := Session1.effectiveAmple hz hq
  obtain ⟨G,hG,hG',_⟩ := pullbackExists hz hy g _ (Session1.realCartier hA.1)
  have hdeg : degree E G = degree C G := by simpa [Curve.cls,hG'] using congrFun h G
  rw [Session4.degreePullConstant g hz hy C hv (Session1.realCartier hA.1) hG] at hdeg
  by_contra hn
  simp only [Curve.Vertical,not_forall] at hn
  rw [Session4.degreePullNonconstant g hz hy E hn (Session1.realCartier hA.1) hG] at hdeg
  have hq' : (Session4.curveImage g E hn).Vertical q := by
    rw [← he] at hE
    exact hE
  exact (Session1.ample_degree hz hA hq').ne' hdeg

/-- Discarding the changing locus strictly decreases the finite set
of curve classes, without requiring a unique ray at a scaling wall. -/
theorem Margin.decrease {s : Stage W} {A H : Divisor s.X} (h : Margin s A H)
    (len : LengthOn Y) (n : ℕ)
    (ρ : Y.S ⟶ V.S) (hρ : ProjectiveOver ρ)
    (hn : topologicalKrullDim Y.S = n) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (i : Y.S ⟶ s.X.S) [IsOpenImmersion i] (hi : i ≫ s.X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) [IsOpenImmersion j] (he : i ≫ s.π = ρ ≫ j)
    (hr : Set.range i = s.π ⁻¹' Set.range j)
    (Z : Variety k) (g : Modification Y Z) (q : Z.S ⟶ V.S) (hq : ProjectiveOver q)
    (hgz : g.f ≫ q = ρ) (hz : IsNormal Z.S)
    (α : CurveClass Y) (hα : Extremal g.f α) (hfloor : SeesFloor (Open.divisor i s.B) α)
    (hneg : α (Open.divisor i s.D) < 0)
    {U : Set W.S} (hu : U ⊆ Set.range j)
    (hremove : ∀ E : Curve Y, E.Vertical g.f → ¬∀ x, j (ρ (E.f x)) ∈ U) :
    (classes s H n U).ncard < (classes s H n (Set.range j)).ncard := by
  apply Set.ncard_lt_ncard _ (finite_classes s h.ample n _)
  refine ⟨classes_mono _ _ _ hu,?_⟩
  intro hle
  have hcone : α ∈ Cone ρ := by
    rw [← hgz]
    suffices h : Cone g.f ⊆ Cone (g.f ≫ q) from h hα.1
    apply closure_mono
    rintro β ⟨m,T,r,hv,hβ⟩
    exact ⟨m,T,r,fun l => ⟨fun x y => congrArg q ((hv l).1 x y),(hv l).2⟩,hβ⟩
  have ha := Session1.ample_positive ρ hρ hy (Open.ample i j he hr h.ample) α hcone hα.2.1
  have hcomm : i ≫ s.π = g.f ≫ q ≫ j := by rw [← Category.assoc,hgz,he]
  obtain ⟨C,hg,hC',_⟩ := h.generator len n g.f g.projective hn hy hf i hi (q ≫ j)
    hcomm α hα hfloor hneg ha
  have his : Set.range (q ≫ j) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    exact ⟨q z,rfl⟩
  have hC := classes_mono s H n his hC'
  obtain ⟨F,hF,hG,_,hU⟩ := hle hC
  obtain ⟨E,hE,rfl⟩ := lift_curve i hi j he hr F hF (fun x => hu (hU x))
  have hE' := equal_open_classes s.pair.1.2.1.1 hy s.fac hf i hi hG
  apply hremove E (vertical_of_equal g q hq hgz hy hz hg hE hE')
  intro x
  have eq : j (ρ (E.f x)) = s.π ((extend i hi E).f x) :=
    congrArg (fun a : Y.S ⟶ W.S => a (E.f x)) he.symm
  rw [eq]
  exact hU x

end BCHM.Graphs.Discard
end
