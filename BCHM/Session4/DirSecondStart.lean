module

public import BCHM.Session4.DirSecondPolar
public import BCHM.Session4.DirSecondGraph
import BCHM.Session4.FaceStein
import BCHM.Session4.StageAmpleOpen
import BCHM.Session4.StagePoint
import BCHM.Session4.DirSupport
import BCHM.Session1.ProjectiveAmple
import BCHM.Session5.Vertices
import BCHM.Session5.MovContractions
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The original polarization is big on the first strict model, and
the first program loses no divisor over the punctured base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

theorem choosePolarization (hx : IsNormal X.S) (hπ : ProjectiveOver π) (M : LoweredModel A)
    {r : M.φ.Y.S ⟶ Y.S} (hr : Contraction r) (g : Modification Y A.U)
    (hcomp : r ≫ g.f = M.φ.ρ) :
    ∃ (H : Divisor X) (H₀ : Divisor A.X₀) (H₁ : Divisor A.X₁) (H₂ : Divisor M.φ.Y),
      AmpleCartier π H ∧ Cartier H₀ ∧ Ample A.f H₀ ∧
      (∀ (P : Prime X) (Q : Prime A.X₀), A.i Q.val = P.val → H P = H₀ Q) ∧
      PullsTo A.extract H₀ H₁ ∧ TransformsTo M.φ H₁ H₂ ∧
      QCartier H₂ ∧ 0 ≤ H₂ ∧ Big r H₂ := by
  have := A.openSource.1
  have := A.openBase.2.2
  obtain ⟨H,ha,he⟩ := effectiveAmple hx hπ
  let H₀ := Session3.Open.divisor A.i H
  have h₀ : Cartier H₀ := Session3.Open.cartier A.i ha.1
  have ha₀ : Ample A.f H₀ := ampleOnOpenAffine hx (pointStructureIso R.point) A.i
    (ampleOfCartier ha)
  have hX₁ := A.pair.2.1.1
  obtain ⟨H₁,h₁,hc₁⟩ := h₀.pull A.originalNormal A.extract
  have hb₁ := (birationalPositivity A.f A.original.1.1 A.originalNormal A.extract hX₁
    H₀ H₁ (realCartier h₀) h₁).1.mp (show Big A.f H₀ from ⟨_,ha₀,le_rfl⟩)
  have he₁ := effectivePullback A.extract A.originalNormal hX₁ H₀ H₁ (realCartier h₀)
    (fun P => he (Session3.Open.prime A.i P)) h₁
  obtain ⟨H₂,h₂,_⟩ := transformUnique hX₁ M.φ H₁
  have hc := NV.contractionComp (NV.contractionOfModification A.extract A.originalNormal) A.original.1
  obtain ⟨F,hF,hF'⟩ := bigTransform hc.1 hX₁ M.φ H₁ H₂ hb₁ h₂
  have hr₁ : RationalDiv H₁ := ratOfQC ⟨1,one_pos,by simpa using hc₁⟩
  refine ⟨H,H₀,H₁,H₂,ha,h₀,ha₀,?_,h₁,h₂,qcOfRat M.factorial (rationalTransform hr₁ h₂),?_,
    F,Face.ampleFactor M.φ.normal M.φ.projective hr.1 hcomp hF,hF'⟩
  · intro P Q hQ
    exact congrArg H (Subtype.ext hQ.symm : P = Session3.Open.prime A.i Q)
  · intro Q
    obtain ⟨E,hE⟩ := (M.φ.b.primeOver M.φ.normal Q).exists
    let P : Prime A.X₁ := ⟨_,M.φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    rw [h₂ E P Q rfl hE]
    exact he₁ P

theorem firstTransform (M : LoweredModel A) :
    TransformsTo M.φ A.adjoint (M.K+M.B) := by
  intro E P Q hP hQ
  rw [LocalStart.adjoint,Finsupp.add_apply,Finsupp.add_apply,
    M.canonical E P Q hP hQ,M.boundary E P Q hP hQ]

private theorem principalTransform {D : Divisor X}
    (hx : IsNormal X.S) (φ : BirationalContraction π) {G : Divisor φ.Y}
    {s : X.F} (hs : Principal D s) (ht : TransformsTo φ D G) :
    Principal G (φ.b.pull.symm (φ.a.pull s)) := by
  refine ⟨(map_ne_zero _).mpr ((map_ne_zero _).mpr hs.1),fun Q => ?_⟩
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime X := ⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩
  rw [ht E P Q rfl hE,hs.2,← φ.b.ord_pull φ.normal φ.normalW E Q hE,
    φ.b.pull.apply_symm_apply,φ.a.ord_pull hx φ.normalW E P rfl]

private theorem scaleCoeff {a : Modification Y X} {D : Divisor X} {E : Prime Y}
    {d : ℝ} (h : PullbackCoeff a D E d) (m : ℕ) :
    PullbackCoeff a (m • D) E ((m : ℝ)*d) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ,show (m:ℝ) • D = D + ((m:ℝ)-1) • D by module,
    show (m:ℝ) * d = d + ((m:ℝ)-1) * d by ring]
  exact h.add_smul h _

/-- Strict negativity precludes a lost prime away from the marked fibre.
Both adjoints there have the same principal equation on the graph. -/
theorem firstSurvives (M : LoweredModel A) (E : Prime M.φ.W)
    (hE : Order.coheight (M.φ.a.f E.val) = 1)
    (hz : M.φ.ρ (M.φ.b.f E.val) ≠ A.z) : Order.coheight (M.φ.b.f E.val) = 1 := by
  by_contra h
  obtain ⟨d,e,hd,he,hlt⟩ := M.negative.2 E hE h
  obtain ⟨m,hm,s,hs⟩ := A.trivial
  have hx := A.pair.2.1.1
  let D := A.adjoint + (1/2 : ℝ) • A.S.divisor
  let G := M.K + M.B + (1/2 : ℝ) • M.S.divisor
  have hs' : Principal (m • D) s := by
    simpa only [show D = A.K + A.S.divisor + A.Λ by unfold D LocalStart.adjoint; module,
      smul_zero,sub_zero] using hs
  have ht : TransformsTo M.φ (m • D) (m • G) := by
    intro I P Q hp hq
    simp only [D,G,Finsupp.smul_apply,Finsupp.add_apply,
      (firstTransform M) I P Q hp hq,M.marked I P Q hp hq]
  have hG := principalTransform hx M.φ hs' ht
  obtain ⟨u,hu,_⟩ := pullbackCoeffUnique hx M.φ.normalW M.φ.a E A.S.divisor
    (realCartierOfFactorial A.factorial _)
  have hpos : 0 ≤ u := by
    apply hu.nonneg hx
    intro P
    by_cases hh : A.S = P <;> simp [Prime.divisor,hh]
  have h₀ : PullbackCoeff M.φ.b M.S.divisor E 0 := by
    let V : M.φ.Y.S.Opens := ⟨(M.S.locus)ᶜ,isClosed_closure.isOpen_compl⟩
    refine ⟨V,0,Fin.elim0,Fin.elim0,?_,fun i => Fin.elim0 i,fun Q hQ => ?_,by simp⟩
    · change M.φ.b.f E.val ∉ M.S.locus
      rw [M.fibre]
      exact hz
    · have hne : M.S ≠ Q := by
        intro hq
        subst Q
        exact hQ (subset_closure (Set.mem_singleton _))
      simp [Prime.divisor,hne]
  have hA : PullbackCoeff M.φ.a D E (d + (1/2 : ℝ)*u) := hd.add_smul hu _
  have hB : PullbackCoeff M.φ.b G E e := by simpa [G] using he.add_smul h₀ (1/2 : ℝ)
  obtain ⟨J,hJ,_⟩ := principalExists (M.φ.a.pull s) ((map_ne_zero _).mpr hs'.1)
  have haJ := Directed.principal_pull M.φ.a hs' hJ
  have hbJ := Directed.principal_pull M.φ.b hG (by simpa using hJ)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hma := scaleCoeff hA m
  have hmb := scaleCoeff hB m
  have heq := (hma.unique (haJ E) hx).trans ((hbJ E).unique hmb M.φ.normal)
  linarith only [hlt,hpos,mul_left_cancel₀ hm'.ne' heq]

end BCHM.BPF.Second
end
