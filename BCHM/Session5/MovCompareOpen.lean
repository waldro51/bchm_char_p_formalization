module

public import BCHM.Session5.MovTotal
public import BCHM.Session5.WitnessData
import BCHM.Session5.DesGraph
import BCHM.Session5.DesContraction
import BCHM.Session5.MovBases
import BCHM.Session1.Linear
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Linarith

/-! Comparison of degrees upstairs with the moving part on a
modified quotient. Use a common graph for each comparison and
discard the support of its effective error. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1 MovingJet
variable {k : Type u} [Field k] {X W U Z V : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma realMultiple {D : Divisor X} {m : ℕ} (hm : 0 < m) (h : Cartier (m • D)) : RCartier D := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr := realSmul (realCartier h) (m : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hm',one_smul] at hr

lemma realSemi {D : Divisor X} (h : Semiample π D) : RCartier D := by
  obtain ⟨r,c,A,hA,s,b,B,hB,he⟩ := h
  have h₁ : RCartier (∑ i, c i • A i) := by
    refine realSum _ _ fun i => realSmul ?_ _
    obtain ⟨m,hm,h⟩ := (hA i).2
    exact realMultiple hm h.1
  have h₂ : RCartier (D - ∑ i, c i • A i) :=
    ⟨s,b,B,fun i => (hB i).1,he⟩
  simpa using realAdd h₂ h₁

lemma realParts {B : Divisor V} (hv : IsNormal V.S) (P : Parts B) :
    RCartier P.Q ∧ RCartier P.F := by
  have h := realMultiple P.pos P.freeCartier
  have hb := realMultiple P.pos P.cartier
  obtain ⟨D,hd,hc,-⟩ := pullbackExists hv P.normal P.a B hb
  have he := equalPulls hv P.normal hb hd P.total
  rw [he] at hc
  exact ⟨h,by simpa using realSub hc h⟩

lemma commonGraph {f : W.S ⟶ V.S} (hf : Contraction f)
    (hw : IsNormal W.S) (b : Modification X V) (hx : IsNormal X.S) :
    ∃ (Y : Variety k) (a : Modification Y W) (g : Y.S ⟶ X.S),
      IsNormal Y.S ∧ Contraction g ∧ g ≫ b.f = a.f ≫ f := by
  obtain ⟨T,c,q,hp,hq⟩ := contractionGraph f hf b
  obtain ⟨R,ν,hn,-⟩ := Resolution.normalization T
  let a := chainMod ν c
  let g := ν.f ≫ q
  have h : g ≫ b.f = a.f ≫ f := by
    change (ν.f ≫ q) ≫ b.f = (ν.f ≫ c.f) ≫ f
    rw [Category.assoc,hq,Category.assoc]
  have hgc : Contraction (g ≫ b.f) := by
    rw [h]
    exact contractionComp (contractionOfModification a hw) hf
  have hg : ProjectiveOver g := ⟨IsProjectiveMorphism.comp ν.projective.1 hp.1, by
    unfold g
    rw [Category.assoc,hp.2,ν.projective.2]⟩
  exact ⟨R,a,g,hn,cancelBaseModification b g hg hx hgc,h⟩

variable [IsAlgClosed k]

set_option maxHeartbeats 300000 in
lemma compareOpen {f : W.S ⟶ V.S} (hf : Contraction f) (hw : IsNormal W.S)
    (hreg : ∀ D : Divisor W, RCartier D)
    {z : V.S ⟶ Z.S} (hz : ∀ x y, z x = z y)
    {A E : Divisor W} {B G : Divisor V} (T : TraceSystem (f ≫ z))
    {t : ℝ} (P : Parts (B + t • G)) (h : Compares (ζ := z) f A E B G T t P) :
    ∃ (Y : Variety k) (a : Modification Y T.Y) (g : Y.S ⟶ P.Y.S) (O : Y.S.Opens),
      IsNormal Y.S ∧ Contraction g ∧ g ≫ P.a.f = a.f ≫ T.a.f ≫ f ∧
      (O : Set Y.S).Nonempty ∧ ∀ C : Curve Y, C.f (genericPoint C.T.S) ∈ O →
      mapDeg C (C.f ≫ a.f) T.P ≤ mapDeg C (C.f ≫ g) P.Q + t * mapDeg C (C.f ≫ a.f ≫ T.a.f) A := by
  obtain ⟨Y,a,g,hy,hg,he⟩ := commonGraph (f := T.a.f ≫ f)
    (contractionComp (contractionOfModification T.a hw) hf) T.normal P.a P.normal
  obtain ⟨L,M,-,-,ham,h⟩ := h
  let b := chainMod a T.a
  let R := L + t • A - T.T - E
  obtain ⟨D,hD,hd⟩ := properExists (Resolution.surjective a) T.normal (realSemi T.free)
  obtain ⟨Q,hQ,hq⟩ := properExists hg.2.2.1 P.normal (realParts hf.2.1 P).1
  obtain ⟨F,_,hf'⟩ := properExists hg.2.2.1 P.normal (realParts hf.2.1 P).2
  obtain ⟨A',hA',ha⟩ := properExists (Resolution.surjective b) hw (hreg A)
  obtain ⟨R',hR',hr⟩ := properExists (Resolution.surjective b) hw (hreg R)
  obtain ⟨N,_,hn⟩ := properExists (Resolution.surjective b) hw (hreg (E+T.T+t • M))
  have hle := (h Y a g hy he D Q F A' R' N (properPull a hd) hq hf' ha hr hn).2
  obtain ⟨O,ho,hO⟩ := degreeComparisonOpen hy (realAdd hD hR')
    (realAdd hQ (realSmul hA' t)) hle
  refine ⟨Y,a,g,O,hy,hg,he,ho,fun C hc => ?_⟩
  have hdg := hO C hc
  have hR : 0 ≤ degree C R' := by
    refine le_trans (mapDegAmple hy hw C (f := C.f ≫ b.f)
      (by rw [Category.assoc,b.projective.2,C.overK]) (D := R) ham
      (fun u v => hz (f ((C.f ≫ b.f) u)) (f ((C.f ≫ b.f) v)))).1 ?_
    exact (mapDegPull hy hy hw C C.overK (hreg R) (properPull b hr)).symm.le
  rw [linearDegree hy C _ _ t hQ hA'] at hdg
  have hDD : degree C (D+R') = degree C D + degree C R' := by
    simpa using linearDegree hy C _ _ 1 hD hR'
  rw [hDD] at hdg
  have h₁ : degree C D = mapDeg C (C.f ≫ a.f) T.P :=
    mapDegPull hy hy T.normal C C.overK (realSemi T.free) (properPull a hd)
  have h₂ : degree C Q = mapDeg C (C.f ≫ g) P.Q :=
    mapDegRestriction hy hy P.normal C C.overK hg.1.2 (properToRestricts hg.2.2.1 P.normal hq)
  have h₃ : degree C A' = mapDeg C (C.f ≫ b.f) A :=
    mapDegPull hy hy hw C C.overK (hreg A) (properPull b ha)
  rw [show a.f ≫ T.a.f = b.f from rfl,← h₁,← h₂,← h₃]
  exact (le_add_of_nonneg_right hR).trans hdg

end BCHM.NV.FreeLimit
end
