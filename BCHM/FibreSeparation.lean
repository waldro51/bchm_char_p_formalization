module

public import BCHM.Types.Nonvanishing
public import BCHM.Types.BasePointFree
import BCHM.Session5.MovLifts
import BCHM.Session5.MovContractions
import BCHM.Session5.MovStrict
import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Filter
open scoped Topology
variable {k : Type u} [Field k] {X Y W U V Z : Variety k}

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

private theorem verticalDegreeOpen (P : LimitProblem π ζ) (S : MovingSequence P) (i : ℕ) :
    ∃ O : X.S.Opens, (O : Set X.S).Nonempty ∧ ∀ x ∈ O, ∀ C : Curve X,
      Meets C x → C.Vertical P.f → GraphDegree (S.total i) C 0 := by
  obtain ⟨u, b, R, c, g, -, -, -, hg, hu⟩ := S.map i
  let a := (S.T i).φ.a
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := isProper_of_isProjectiveMorphism c.f c.projective.1
  have := isProper_of_isProjectiveMorphism (S.G i).a.f (S.G i).a.projective.1
  obtain ⟨O, ho, hi⟩ := isoOpenOfBirational a.f a.birational
  obtain ⟨V, hv, hj⟩ := isoOpenOfBirational (c.f ≫ a.f) (c.birational.comp a.birational)
  obtain ⟨B, hb, hk⟩ := isoOpenOfBirational (S.G i).a.f (S.G i).a.birational
  have hpb : ((P.f ⁻¹ᵁ B) : Set X.S).Nonempty := by
    obtain ⟨z, hz⟩ := hb
    obtain ⟨x, rfl⟩ := P.contraction.2.2.1 z
    exact ⟨x, hz⟩
  refine ⟨O ⊓ V ⊓ P.f ⁻¹ᵁ B, nonempty_preirreducible_inter (O ⊓ V).isOpen
    (P.f ⁻¹ᵁ B).isOpen (nonempty_preirreducible_inter O.isOpen V.isOpen ho hv) hpb, ?_⟩
  rintro x ⟨⟨hx, hx'⟩, hz⟩ C ⟨x₀, rfl⟩ hvert
  have hgen := C.f.base.hom.map_specializes
    ((genericPoint_spec C.T.S).specializes (Set.mem_univ x₀))
  obtain ⟨l, hl⟩ := liftCurveOverOpen C (c.f ≫ a.f) V (hgen.mem_open V.isOpen hx')
  refine graphDegreeOfConstant _ C (l ≫ c.f)
    ⟨(Category.assoc l c.f a.f).trans hl, O, hgen.mem_open O.isOpen hx, hi⟩ ?_
  have he (x : C.T.S) : (S.G i).a.f (g (l x)) = P.f (C.f x₀) := by
    have hcomp : l ≫ g ≫ (S.G i).a.f = C.f ≫ P.f := by
      rw [hg, ← Category.assoc c.f, ← Category.assoc l, hl]
    exact (congrArg (fun f : C.T.S ⟶ Z.S => f x) hcomp).trans (hvert x x₀)
  let j (x : C.T.S) : (S.G i).a.f ⁻¹ᵁ B :=
    ⟨g (l x), show (S.G i).a.f (g (l x)) ∈ B by rw [he]; exact hz⟩
  have hconst (x y : C.T.S) : g (l x) = g (l y) := by
    apply congrArg Subtype.val (show j x = j y from ?_)
    apply ((S.G i).a.f ∣_ B).homeomorph.injective
    apply Subtype.ext
    exact (morphismRestrict_base_coe _ _ (j x)).trans
      ((he x).trans ((he y).symm.trans (morphismRestrict_base_coe _ _ (j y)).symm))
  intro x y
  have hcomp (t : C.T.S) : (S.total i).b ((l ≫ c.f) t) = u.hom ((S.G i).b (g (l t))) :=
    congrArg (fun f : R.S ⟶ (S.T i).C.S => f (l t)) hu.symm
  exact (hcomp x).trans ((congrArg (fun t => u.hom ((S.G i).b t)) (hconst x y)).trans
    (hcomp y).symm)

-- @supports nv:quotient
-- @proof separate:vertical | 11769 | hard
/-- Every ample base map is constant on a curve through a very general point
contained in the old fibre. Its graph degrees all vanish. -/
theorem verticalDegrees [IsAlgClosed k] [Uncountable k]
    (P : LimitProblem π ζ) (S : MovingSequence P) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical P.f →
      ∀ i, GraphDegree (S.total i) C 0 := by
  choose O ho hc using verticalDegreeOpen P S
  refine ⟨fun i => (O i : Set X.S)ᶜ, fun i => ⟨(O i).isOpen.isClosed_compl, ?_⟩,
    fun x _ hx C hm hv i => hc i x (not_not.mp (hx i)) C hm hv⟩
  intro he
  obtain ⟨x, hx⟩ := ho i
  exact (he.ge (Set.mem_univ x)) hx

-- @supports nv:quotient
-- @proof separate:multisection | 11782 | research
/-- Multisections of the inverse images of a covering null family supply
null curves upstairs through very general points, moving in the old base. -/
theorem horizontalNull [IsAlgClosed k] [Uncountable k]
    (P : LimitProblem π ζ) (S : MovingSequence P) (h : NullFamily S.G) :
    VeryGeneral X fun x => ∃ C : Curve X, Meets C x ∧ ¬ C.Vertical P.f ∧
      NullCurve S.total C := by
  exact horizontalNullThrough P S h

-- @supports nv:quotient
-- @proof separate:dimension | 11776 | research
/-- A quotient contracting the old fibres and a horizontal curve through
very general points has dimension strictly smaller than the old base. -/
theorem strictDimension [IsAlgClosed k] [Uncountable k]
    (P : LimitProblem π ζ) (Q : MapGraph π) (hc : Contraction Q.b)
    (hv : VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical P.f → Contracted Q C)
    (hh : VeryGeneral X fun x => ∃ C : Curve X, Meets C x ∧ ¬ C.Vertical P.f ∧ Contracted Q C) :
    topologicalKrullDim Q.Y.S < topologicalKrullDim Z.S := by
  exact quotientSmaller P Q hc hv hh

-- @supports nv:twoFibres
-- @proof separate:transport | 12026 | hard
/-- Resolve the quotient and a birational contraction together, preserving
the Stein property of the morphism to the quotient. -/
theorem transportQuotient (Q : MapGraph π) (hc : Contraction Q.b)
    (φ : BirationalContraction π) :
    ∃ R : MapGraph φ.ρ, Transports Q φ R ∧ Contraction R.b := by
  obtain ⟨D, p, q, e, -⟩ := Resolution.graph Q.a φ.a
  obtain ⟨T, ν, ht, -⟩ := Resolution.normalization D
  let a := Resolution.compose p ν
  let b := Resolution.compose q ν
  have he : a.f ≫ Q.a.f = b.f ≫ φ.a.f := by
    change (ν.f ≫ p.f) ≫ _ = (ν.f ≫ q.f) ≫ _
    rw [Category.assoc, e, Category.assoc]
  let R : MapGraph φ.ρ := {
    W := T
    normal := ht
    a := Resolution.compose φ.b b
    Y := Q.Y
    normalY := Q.normalY
    ρ := Q.ρ
    projective := Q.projective
    b := a.f ≫ Q.b
    compatible := by
      change (a.f ≫ Q.b) ≫ Q.ρ = (b.f ≫ φ.b.f) ≫ φ.ρ
      rw [Category.assoc, Q.compatible, ← Category.assoc, he, Category.assoc,
        φ.overBase, Category.assoc] }
  refine ⟨R, ⟨T, a, b, Modification.identity T, Iso.refl _, he, ?_, ?_, ?_⟩,
    contractionComp (contractionOfModification a Q.normal) hc⟩
  · exact (Category.id_comp _).symm
  · change 𝟙 T.S ≫ (a.f ≫ Q.b) ≫ 𝟙 Q.Y.S = a.f ≫ Q.b
    simp
  · exact Category.id_comp _

private theorem scaleAmple {A : Divisor X} (h : Ample π A) {c : ℝ} (hc : 0 < c) :
    Ample π (c • A) := by
  obtain ⟨r, w, D, hw, rfl⟩ := h
  exact ⟨r, fun i => c * w i, D, fun i => ⟨mul_pos hc (hw i).1, (hw i).2⟩,
    by simp only [Finset.smul_sum, smul_smul]⟩

-- @supports separate:boundary
-- @proof separate:twoPoints | 11997 | standard
/-- Averaging the two single-point nef bounds gives the simultaneous bound.
Interpolation with a small ample subtraction reaches multiplicity n plus one. -/
theorem twoPointBound (hπ : ProjectiveOver π) (hn : IsNormal X.S)
    (Q E F : Divisor X) (n : ℕ) (hn' : 1 ≤ n)
    (hE : Nef π (Q - (8 * (n : ℝ)) • E)) (hF : Nef π (Q - (8 * (n : ℝ)) • F))
    (t : ℝ) (ht : 0 < t) (hl : t < 1) (ha : Ample π (Q - t • (E+F))) :
    Ample π (Q - ((n : ℝ)+1) • (E+F)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have hd : 0 < 8 * (n : ℝ) - 2*t := by linarith
  let r := ((n : ℝ) + 1 - t) / (8*n - 2*t)
  have hr : 0 < r := div_pos (by linarith) hd
  have he : r * (8*n - 2*t) = (n : ℝ) + 1 - t := div_mul_cancel₀ _ hd.ne'
  have hr' : 0 < 1 - 2*r := by
    apply pos_of_mul_pos_left _ hd.le
    linarith
  let c := (1 - 2*r) / r
  have hc : 0 < c := div_pos hr' hr
  have ha' := hF.2 _ ha c hc
  have h := scaleAmple (hE.2 _ ha' 1 zero_lt_one) hr
  have hrc : r * c = 1 - 2*r := mul_div_cancel₀ _ hr.ne'
  rw [one_smul, smul_add, smul_add, smul_smul, hrc] at h
  convert h using 1
  rw [show (n : ℝ) + 1 = t + r * (8*n - 2*t) by linarith]
  module

-- @supports separate:boundary
-- @proof separate:order | 12032 | standard
/-- At a place of log discrepancy at most n, an added order of n plus one
forces the crepant coefficient above the non-klt threshold. -/
theorem hitsThreshold (a : Modification W X) (K Γ H : Divisor X)
    (K' Γ' H' : Divisor W) (E : Prime W) (n : ℕ)
    (h : PullsTo a (K+Γ) (K'+Γ')) (hp : PullsTo a H H')
    (hk : IsCanonical K') (hs : PushesTo a K' K)
    (hd : 1 - Γ' E ≤ (n : ℝ)) (ho : (n : ℝ)+1 ≤ H' E) :
    ∃ d, LogDiscrepancy a K (Γ+H) E d ∧ d ≤ 0 := by
  have hsum := pullbackLinear a _ _ _ _ h hp 1 E
  simp only [one_smul, add_assoc, Finsupp.add_apply] at hsum
  refine ⟨1 - Γ' E - H' E, ⟨K', hk, hs, ?_⟩, by linarith⟩
  rw [show 1 + K' E - (1 - Γ' E - H' E) = K' E + (Γ' E + H' E) by ring]
  exact hsum

-- @supports separate:boundary
-- @proof separate:absorb | 12024 | standard
/-- The uniform bound on the error and discrepancy improvement exclude
all new coefficients at least one outside the two selected fibres. -/
theorem absorbError (g : W.S ⟶ V.S) (v w : V.S) (Γ Δ I F : Divisor W)
    (h : Δ ≤ Γ + I - F) (hi : I ≤ F)
    (hs : BPF.NonKltSet Γ ⊆ g ⁻¹' {v,w}) :
    BPF.NonKltSet Δ ⊆ g ⁻¹' {v,w} := by
  have hle : Δ ≤ Γ := h.trans (sub_le_iff_le_add.mpr (add_le_add_right hi _))
  intro x hx
  apply hs
  simp only [BPF.NonKltSet, Set.mem_iUnion] at hx ⊢
  obtain ⟨E, hE, hloc⟩ := hx
  exact ⟨E, hE.trans (hle E), hloc⟩

def FibreImage (R : MapGraph π) (v : R.Y.S) : Set X.S :=
  R.a.f '' (R.b ⁻¹' {v})

/-- A single resolved effective boundary detects both fibres, and every
component of its non-klt set lies over one of the selected points. -/
structure FibreWitness (R : MapGraph π) (v w : R.Y.S) where
  T : Variety k
  a : Modification T X
  g : T.S ⟶ R.Y.S
  graph : Resolves R a g
  K : Divisor X
  klt : KltPair K 0
  B : Divisor X
  eff : 0 ≤ B
  logRes : BPF.Resolves a B
  L : Divisor T
  Γ : Divisor T
  can : IsCanonical L
  push : PushesTo a L K
  pull : PullsTo a (K+B) (L+Γ)
  confined : BPF.NonKltSet Γ ⊆ g ⁻¹' {v,w}
  covers : ∀ z ∈ ({v,w} : Set R.Y.S),
    FibreImage R z ⊆ a.f '' (BPF.NonKltSet Γ ∩ g ⁻¹' {z})

-- @supports nv:twoFibres
-- @proof separate:disjoint | 12048 | hard
/-- A common point of the two images would give a connected geometric
non-klt fibre mapping onto two distinct closed points. -/
theorem disjointFromConnected (R : MapGraph π) (v w : R.Y.S) (hne : v ≠ w)
    (hv : IsClosed ({v} : Set R.Y.S)) (hw : IsClosed ({w} : Set R.Y.S))
    (D : FibreWitness R v w) (hc : BPF.ConnectedOver D.a.f (BPF.NonKltSet D.Γ)) :
    Disjoint (FibreImage R v) (FibreImage R w) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, ⟨hp, hpv⟩, hpx⟩ := D.covers v (by simp) hx
  obtain ⟨q, ⟨hq, hqw⟩, hqx⟩ := D.covers w (by simp) hy
  let K := AlgebraicClosure (X.S.residueField x)
  let g : Spec (CommRingCat.of K) ⟶ X.S :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.S.residueField x) K)) ≫ X.S.fromSpecResidueField x
  let y := genericPoint (Spec (CommRingCat.of K))
  have hgy : g y = x := by
    rw [show g = _ ≫ X.S.fromSpecResidueField x from rfl, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  obtain ⟨p', hp', -⟩ := Scheme.Pullback.exists_preimage_pullback p y (hpx.trans hgy.symm)
  obtain ⟨q', hq', -⟩ := Scheme.Pullback.exists_preimage_pullback q y (hqx.trans hgy.symm)
  let f := CategoryTheory.Limits.pullback.fst D.a.f g ≫ D.g
  have hconn := (hc K g).image f f.continuous.continuousOn
  obtain ⟨z, -, hzv, hzw⟩ := isPreconnected_closed_iff.mp hconn _ _ hv hw
    (by rintro _ ⟨t, ht, rfl⟩; exact D.confined ht)
    ⟨v, ⟨p', by rw [Set.mem_preimage, hp']; exact hp, by
      simp only [f, Scheme.Hom.comp_apply, hp']; exact hpv⟩, rfl⟩
    ⟨w, ⟨q', by rw [Set.mem_preimage, hq']; exact hq, by
      simp only [f, Scheme.Hom.comp_apply, hq']; exact hqw⟩, rfl⟩
  exact hne ((show z = v from hzv).symm.trans hzw)

end BCHM.NV
end
end

