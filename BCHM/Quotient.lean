module

public import BCHM.Intersection
public import BCHM.Resolution
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.Instances.Real.Lemmas
public import BCHM.FibreSeparation
public import BCHM.Moving
public import BCHM.Types.Quotient
public import BCHM.Session5.MovDegrees
import BCHM.Session5.MovCompare
import BCHM.Session5.MovAsymptotic
import BCHM.Session5.MovVolume
import BCHM.Session5.MovBases
import BCHM.Session5.MovImage
import BCHM.Session5.Constants
import BCHM.Session5.Avoid
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Nonvanishing for a big klt boundary

Section 22. For sequences over an uncountable algebraically closed field the
very general fibre convention uses closed points outside a countable union
of proper closed subsets, after fixing the sequence of graphs. A fibre is
reduced before normalization. No separability assumption is imposed.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.NV

variable {k : Type u} [Field k] {X Y U W V Z : Variety k}
attribute [local instance] Variety.scalars

-- @proof Cut | 11090 | research
/-- Over arbitrary fields the normalized section growth of Cartier divisors
on a normal projective variety of positive dimension extends homogeneously
and continuously to real Cartier divisors on every finite span. -/
theorem continuousVolume (n : ℕ) (hn : 0 < n)
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = n) :
    ∃ v, IsVolume X n v := by
  exact ⟨_, Growth.volumeSpec hn hx hp hd⟩

-- @proof nv:volume | 11091 | hard
/-- A uniform positive lower bound on the volumes of perturbations approaching
a real Cartier class from the ample side forces the limiting class to be big. -/
theorem positiveLimit (n : ℕ) (hn : 0 < n) (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = n)
    (v : Divisor X → ℝ) (hv : IsVolume X n v) (M A : Divisor X)
    (hc : RCartier M) (ha : AbsAmple A) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ᶠ i in atTop, δ ≤ v (M + t i • A)) : AbsBig M := by
  exact positiveVolume hv hc ha t ht δ hδ hb

/-! ## Positive parts and covering curves -/

variable {π : X.S ⟶ U.S}

variable {ζ : Z.S ⟶ U.S}

-- @proof nv:eq:move | 10759 | hard
/-- On a common model of two strict good perturbations the smaller parameter
has larger transformed ample part. The two transformed ample parts bound the
secant of the positive parts, and the unperturbed transforms are ordered. -/
theorem movingInequalities [IsAlgClosed k] (P : LimitProblem π ζ) {s t : ℝ}
    (S : PositivePart P s) (T : PositivePart P t) (hlt : s < t)
    (a : Modification W X) (b : Modification W S.φ.Y) (c : Modification W T.φ.Y)
    (hn : IsNormal W.S) (u : Modification W S.φ.W) (v : Modification W T.φ.W)
    (hu : u.f ≫ S.φ.a.f = a.f ∧ u.f ≫ S.φ.b.f = b.f)
    (hv : v.f ≫ T.φ.a.f = a.f ∧ v.f ≫ T.φ.b.f = c.f)
    (H Ds Dt Hs Ht : Divisor W) (hh : PullsTo a P.H H)
    (hs : PullsTo b S.D Ds ∧ PullsTo b S.H Hs) (ht : PullsTo c T.D Dt ∧ PullsTo c T.H Ht) :
    let Ps := Ds + s • Hs
    let Pt := Dt + t • Ht
    H ≤ Ht ∧ Ht ≤ Hs ∧ Ps + (t-s) • Ht ≤ Pt ∧ Pt ≤ Ps + (t-s) • Hs ∧ Ds ≤ Dt := by
  exact ⟨polarizationComparison P T a c hn v hv hh ht.2,
    secantInequalities S.pos hlt
      (perturbationComparison P T S a c b hn v u hv hu hh ht hs)
      (perturbationComparison P S T a b c hn u v hu hv hh hs ht)⟩

-- @proof nv:eq:basetrace | 10802 | research
/-- The induced map between the ample bases is birational. After resolving the
total-space comparison to the graph of this map, the perturbed class pulls back
to the ample part plus an effective difference. -/
theorem baseComparison [IsAlgClosed k] (P : LimitProblem π ζ)
    {t : ℝ} (T : PositivePart P t) :
    ∃ (G : Polarized ζ) (u : G.Y.S ≅ T.C.S) (b : Modification G.W G.Y)
      (R : Variety k) (c : Modification R T.φ.W) (h : R.S ⟶ G.W.S) (F : Divisor G.W),
      b.f = G.b ∧ u.hom ≫ T.b = G.ρ ∧ Restricts u.hom T.L G.L ∧
      h ≫ G.a.f = c.f ≫ T.φ.a.f ≫ P.f ∧ h ≫ G.b ≫ u.hom = c.f ≫ T.φ.b.f ≫ T.g ∧
      0 ≤ F ∧ ∀ E : Prime G.W, ∃ a d : ℝ,
        PullbackCoeff G.a (P.M + t • P.A) E a ∧ PullbackCoeff b G.L E d ∧ F E = a - d := by
  obtain ⟨G,b,F,⟨u,_,R,c,h,_,hu,hr,h₁,h₂⟩,hb,he,hF⟩ := comparedModel P T
  exact ⟨G,u,b,R,c,h,F,hb,hu,hr,h₁,h₂,he,hF⟩

-- @proof nv:eq:grow | 10833 | research
/-- In the absence of a covering family of limiting degree zero, the degree
divided by perturbation size and point multiplicity grows uniformly beyond
every fixed bound for curves through a very general point. -/
theorem growingSlope [IsAlgClosed k] [Uncountable k] (P : LimitProblem π ζ)
    (S : MovingSequence P) (h : ¬ NullFamily S.G) :
    VeryGeneral Z fun z => ∀ R : ℝ, ∀ᶠ i in atTop,
      ∀ C : Curve Z, C.Vertical ζ → Meets C z → ∀ m, pointOrder C z m →
        ∀ d, GraphDegree (S.G i) C d → R * S.t i * m < d := by
  exact lateSlopeGrowth P S h

/-! ## Null quotient -/

-- @proof nv:prop:null | 11113 | frontier
/-- A covering family of vertical curves whose degrees tend to zero for a sequence
of relatively ample rational maps gives a smaller normal projective quotient
with connected fibres. All null curves through a very general point are contracted.
On every resolving model the normalized very general fibres have limiting mixed
degree zero against every ample polarization. -/
theorem nullReduction [IsAlgClosed k] [Uncountable k] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (G : ℕ → Polarized π) (h : NullFamily G) :
    ∃ Q : MapGraph π, NullQuotient G Q := by
  obtain ⟨Q, e, hc, hd, he, a, ha, hb⟩ :=
    realizeField hπ hx G h (NR.constants G) (NR.constants_spec G)
  have hl : NR.ChainField G e.fieldRange := he.symm ▸ NR.constants_spec G
  exact ⟨Q, hc, hd, fun _ => nullityOnResolution hπ hx G h Q e a ha hb hl,
    contractsNull hπ hx G Q e a ha hb hl⟩

end BCHM.NV
end
end
