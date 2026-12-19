module

public import BCHM.Session5.MovFieldSections
public import BCHM.Session5.NullResolutionSections
import BCHM.Session1.FrameRelations
import BCHM.Session1.Linear
import BCHM.Session5.DesGraph
import BCHM.Session5.DesMixed
import BCHM.Session5.MovCovers
import BCHM.Session5.MovCut
import Mathlib.Tactic.Positivity

/-! Countably many section spaces on graphs over one fibre, with
their two estimates. The upper estimate along curves uses the lift
of the original parametrization, so no covering degree occurs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.FieldJet
open Session1 MovingJet
variable {k : Type u} [Field k] {X F U : Variety k}
variable {π : X.S ⟶ U.S} {n : ℕ}

abbrev imageCurve {q : F.S ⟶ X.S} (hq : q ≫ X.toSpec = F.toSpec)
    (C : Curve F) (hn : ∃ x y, (C.f ≫ q) x ≠ (C.f ≫ q) y) : Curve X where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := C.f ≫ q
  overK := by rw [Category.assoc,hq,C.overK]
  nonconstant := hn

def NullImage (G : ℕ → Polarized π) {q : F.S ⟶ X.S} (hq : q ≫ X.toSpec = F.toSpec)
    (C : Curve F) : Prop :=
  ∃ hn, NullCurve G (imageCurve hq C hn)

structure Growth (P : Polarized π) {q : F.S ⟶ X.S} (hq : q ≫ X.toSpec = F.toSpec)
    (H : Divisor F) (δ : ℝ) (n r : ℕ) where
  T : Variety k
  a : Modification T F
  ht : IsNormal T.S
  M : Divisor T
  l : ℕ
  hM : RCartier M
  hl : 0 < l
  hc : Cartier (l • M)
  lower : ∀ᶠ m : ℕ in atTop, ((m : ℝ) * l)^n * r * δ ≤
    2 * (n.factorial : ℝ) * hZero ((m*l) • M)
  upper : ∀ (D : Curve T) (hn : ∃ x y, (D.f ≫ a.f) x ≠ (D.f ≫ a.f) y) (hn') (d : ℝ),
    GraphDegree P (imageCurve hq (postCurve a D hn) hn') d →
    degree D M ≤ degree (postCurve a D hn) H + r * d

variable {q : F.S ⟶ X.S} {hq : q ≫ X.toSpec = F.toSpec}
variable {H : Divisor F} {δ : ℝ} {r : ℕ} {P : Polarized π}

lemma growth [IsAlgClosed k] (hπ : ProjectiveOver π) (P : Polarized π)
    (hq : q ≫ X.toSpec = F.toSpec) (hv : ∀ x y, π (q x) = π (q y))
    (hf : IsNormal F.S) (hp : IsHProjective F.toSpec) (hn : topologicalKrullDim F.S = n)
    (hh : AbsAmple H) (hδ : 0 < δ) {d : ℝ} (hd : δ ≤ d)
    (hm : MixedDegree P q H d) (hr : 0 < r) : Nonempty (Growth P hq H δ n r) := by
  obtain ⟨T,a,u,L,A,j,I,ht,hu,-,hL,hA,he⟩ := hm
  have pt : IsHProjective T.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  have hj : n = j+1 := by
    exact_mod_cast hn.symm.trans ((modelDimension a).symm.trans I.dimension)
  subst n
  obtain ⟨M,l,hM,hl,hc,hdg,hlow⟩ := NullResolution.sections hπ P hq hv a u hf ht pt hu hL
    hh hA I hδ (hd.trans he.ge) r hr
  refine ⟨T,a,ht,M,l,hM,hl,hc,hlow,?_⟩
  rintro D hD hD' _ ⟨g,hg,B,hB,rfl⟩
  have hg' : Lifts P.toMapGraph (imageCurve hq (postCurve a D hD) hD') (D.f ≫ u) :=
    ⟨by rw [Category.assoc,hu,← Category.assoc],hg.2⟩
  obtain rfl := hg.unique hg'
  have hk : u ≫ P.W.toSpec = T.toSpec := by
    rw [← P.a.projective.2,← Category.assoc,hu,Category.assoc,hq,a.projective.2]
  have he : degree D L = B.sum (fun _ x => x) := by
    refine (mapDegRestriction ht ht P.normalY D D.overK
      (by rw [Category.assoc,bOverK hπ,hk]) hL).trans ?_
    rw [← Category.assoc]
    exact mapDegEval ht P.normalY D (by rw [Category.assoc,bOverK hπ,
      Category.assoc,hk,D.overK]) hB
  have ha : degree D A = degree (postCurve a D hD) H :=
    mapDegPull ht ht hf D D.overK (Increment.absReal hh) hA
  obtain ⟨A',hA',ha',-⟩ := pullbackExists hf ht a H (Increment.absReal hh)
  have hca : RCartier A := (equalPulls hf ht (Increment.absReal hh) hA' hA) ▸ ha'
  have hcl := (NullResolution.nef hπ P hq hv a u ht hu hL).1
  apply (hdg D).trans
  rw [← Nat.cast_smul_eq_nsmul ℝ,linearDegree ht D _ _ _ hca hcl,ha,he]

abbrev Growth.series (S : Growth P hq H δ n r) (m : ℕ) : Series F where
  T := S.T
  a := S.a
  ht := S.ht
  D := (m*S.l) • S.M
  hd := by
    rw [mul_smul]
    induction m with
    | zero => rw [zero_smul]; exact (restrict_zero (𝟙 S.T.S)).1
    | succ m ih => rw [succ_nsmul]; exact cartier_add ih S.hc

lemma Growth.low [IsAlgClosed k] (S : Growth P hq H δ n r) (m : ℕ) (hm : 0 < m)
    {C : Curve F} {b : ℕ} (hb : degree C H + 1 < b)
    {d : ℝ} (hd : (r : ℝ)*d < 1) (hn : ∃ x y, (C.f ≫ q) x ≠ (C.f ≫ q) y)
    (hg : GraphDegree P (imageCurve hq C hn) d) : (S.series m).Low C (b*(m*S.l)) := by
  rintro D hD rfl
  have h := (S.upper D hD hn d hg).trans_lt ((add_lt_add_right hd _).trans hb)
  change degree D ((m*S.l) • S.M) < _
  rw [Nat.cast_mul b,← Nat.cast_smul_eq_nsmul ℝ,degree_smul S.ht D S.hM,mul_comm (b : ℝ)]
  exact mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr (Nat.mul_pos hm S.hl))

end BCHM.NV.FieldJet
end
