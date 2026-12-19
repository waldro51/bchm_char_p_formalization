module

public import BCHM.Session4.FaceBare
public import BCHM.Session4.QuotientFrame
public import BCHM.Session4.StageEquivalence
public import BCHM.Session4.Rational
import BCHM.Session4.DirRestart
import BCHM.Session5.Vertices
import BCHM.Session5.Twists
import BCHM.Session5.Relative
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
  {S : FaceModel U} {v : ℝ}

private theorem eq_prime {P Q : Prime X} (h : P.val ∈ Q.locus) : P = Q := by
  have hl : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  by_contra hne
  have hlt : P.val < Q.val := lt_of_le_not_ge hl fun hge => hne
    (Subtype.ext ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hl)).eq)
  have hh := Order.coheight_add_one_le hlt
  rw [P.property,Q.property] at hh
  exact (by decide : ¬ (1 + 1 : ℕ∞) ≤ 1) hh

private theorem supportByPrimes {D B : Divisor X} :
    support D = FloorLocus B ↔ ∀ Q, D Q ≠ 0 ↔ B Q = 1 := by
  constructor
  · intro h Q
    constructor
    · intro hn
      have hm : Q.val ∈ support D := Set.mem_iUnion₂.mpr
        ⟨Q,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩
      rw [h] at hm
      obtain ⟨P,hp,hq⟩ := Set.mem_iUnion₂.mp hm
      rwa [eq_prime hq]
    · intro hb
      have hm : Q.val ∈ FloorLocus B := Set.mem_iUnion₂.mpr ⟨Q,hb,subset_closure rfl⟩
      rw [← h] at hm
      obtain ⟨P,hp,hq⟩ := Set.mem_iUnion₂.mp hm
      rw [eq_prime hq]
      exact Finsupp.mem_support_iff.mp hp
  · intro h
    simp only [support,FloorLocus,Finsupp.mem_support_iff,h]

namespace Bare
variable (w : Bare S v)

abbrev graph : BirationalContraction S.s.π where
  Y := w.t.X
  normal := w.t.pair.1.2.1.1
  ρ := w.t.π
  projective := w.t.proj
  W := w.W
  normalW := w.normal
  a := w.a
  b := w.b
  overBase := by rw [← w.«over».1,← w.«over».2,← Category.assoc,w.comm,Category.assoc]
  noExtraction := by
    intro E hE
    apply Resolution.coheight_one w.f w.contraction.1.2.1
    rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply]
    exact w.contraction.2.2.2 ⟨_,hE⟩

theorem primeLift (Q : Prime w.t.X) :
    ∃ (E : Prime w.W) (P : Prime S.s.X), w.a.f E.val = P.val ∧ w.b.f E.val = Q.val := by
  obtain ⟨E,hE⟩ := (w.b.primeOver w.graph.normal Q).exists
  exact ⟨E,⟨_,w.graph.noExtraction E (by rw [hE]; exact Q.property)⟩,rfl,hE⟩

theorem canonical : SameTransform w.a w.b S.s.K w.t.K := by
  obtain ⟨_,_,ha,hb⟩ := w.frame
  exact fun E P Q hp hq => (hb Q E hq).symm.trans (ha P E hp)

theorem rational {D : Divisor S.s.X} {G : Divisor w.t.X}
    (hd : RationalDiv D) (hg : SameTransform w.a w.b D G) : RationalDiv G := by
  intro Q
  obtain ⟨E,P,hp,hq⟩ := w.primeLift Q
  rw [hg E P Q hp hq]
  exact hd P

theorem locus : support w.C = FloorLocus w.t.B := by
  have hs : support S.C = FloorLocus S.s.B := S.valid.2.2.2.2.2.2.2.2.1
  refine supportByPrimes.mpr fun Q => ?_
  obtain ⟨E,P,hp,hq⟩ := w.primeLift Q
  rw [w.transform.2.2 E P Q hp hq,w.transform.1 E P Q hp hq]
  exact supportByPrimes.mp hs P

theorem floorImage : w.g.f '' FloorLocus w.t.B ⊆ w.f.f '' FloorLocus S.s.B := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨Q,hq,hyq⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨E,P,hp,hq'⟩ := w.primeLift Q
  have hP : S.s.B P = 1 := (w.transform.1 E P Q hp hq').symm.trans hq
  have hprime {A B : Variety k} (a : Modification A B) (D : Prime A) :
      a.f '' D.locus = closure ({a.f D.val} : Set B.S) := by
    have := isProper_of_isProjectiveMorphism _ a.projective.1
    rw [Prime.locus,← a.f.isClosedMap.closure_image_eq_of_continuous a.f.continuous,
      Set.image_singleton]
  have he : w.f.f '' P.locus = w.g.f '' Q.locus := by
    rw [hprime,hprime,← hp,← hq',← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply]
  exact Set.image_mono (show P.locus ⊆ FloorLocus S.s.B from fun _ h =>
    Set.mem_iUnion₂.mpr ⟨P,hP,h⟩) (he.symm ▸ (show w.g.f y ∈ w.g.f '' Q.locus from ⟨y,hyq,rfl⟩))

theorem relation : QRel w.t.π w.t.D (w.M-w.C) := by
  obtain ⟨_,_,hr,_,hm,_,hc,_,_,he,_⟩ := S.valid
  have ht : TransformsTo w.graph S.s.D w.t.D := by
    intro E P Q hp hq
    exact congrArg₂ (· + ·) (w.canonical E P Q hp hq) (w.transform.1 E P Q hp hq)
  have ht' : TransformsTo w.graph (S.M-S.C) (w.M-w.C) := by
    intro E P Q hp hq
    exact congrArg₂ (· - ·) (w.weightTransform E P Q hp hq) (w.transform.2.2 E P Q hp hq)
  have hreal : RelLinEq S.s.π S.s.D (S.M-S.C) := by
    obtain ⟨m,hpos,hb⟩ := qRelIffTwist.mp he
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • (S.s.D-(S.M-S.C)),fun _ => hb,?_⟩
    rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hpos.ne')]
  exact qRelOfReal (w.rational (ratAdd (ratOfCanonical S.s.pair.1.2.1.2.1) hr) ht)
    (w.rational (ratOfQC (hm.subDiv hc)) ht') (transportRelation S.s.pair.1.2.1.1 w.graph hreal ht ht').1

theorem valid (hgen : SemiOn w.t.π w.M (FloorLocus w.t.B)) :
    FaceConditions w.t.π w.t.K w.t.B w.M w.C := by
  obtain ⟨_,_,hr,_,hm,_,hc,he,_⟩ := S.valid
  refine ⟨w.t.proj,w.t.pair,w.rational hr w.transform.1,w.t.fac _ ?_,
    qcOfRat w.t.fac (w.rational (ratOfQC hm) w.weightTransform),w.weightNef,
    qcOfRat w.t.fac (w.rational (ratOfQC hc) w.transform.2.2),
    Directed.transform_nonneg w.graph w.transform.2.2 he,w.locus,w.relation,hgen⟩
  intro P
  change ∃ q : ℤ, (if w.t.B P = 1 then (1 : ℝ) else 0) = (q : ℝ)
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem step (hn : NefOnZero S.s.π S.M (S.s.D+v • S.s.C))
    (hgen : SemiOn w.t.π w.M (FloorLocus w.t.B)) :
    ∃ T : FaceModel U, Nonempty (FaceStep S T v) ∧
      NefOnZero T.s.π T.M (T.s.D+v • T.s.C) ∧ T.s = w.t := by
  have hsc : QCartier w.t.C ∧ 0 ≤ w.t.C :=
    ⟨qcOfRat w.t.fac (w.rational (ratOfQC S.scaling.1) w.transform.2.1),
      Directed.transform_nonneg w.graph w.transform.2.1 S.scaling.2⟩
  let T : FaceModel U := ⟨w.t,w.M,w.C,w.valid hgen,hsc⟩
  exact ⟨T,⟨⟨w.Z,w.q,w.proj,w.f,w.g,w.«over»,w.contraction,w.type,w.signs,w.W,w.normal,
    w.a,w.b,w.comm,w.frame,w.transform,w.weight,w.wall,hn⟩⟩,w.upper,rfl⟩

end Bare
end BCHM.BPF.Face
end
