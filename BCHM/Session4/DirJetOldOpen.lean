module

public import BCHM.Session1.BBAffine
public import BCHM.Session4.DirJetIso
public import BCHM.Session4.PatchField
import BCHM.Session4.SurfaceCharts
import BCHM.Session4.StagePoint
import BCHM.Session4.StageRestrict
import BCHM.Divisors

/-! Affine nonvanishing opens disjoint from the replaced fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y W U : Variety k}
    {I : X.S.IdealSheafData} {π : X.S ⟶ U.S} {B : Divisor X} {F E : Divisor W}

/-- On the old open, the correction term vanishes and the unadjusted
Cartier frame from X pulls to a frame of the corrected divisor. -/
private theorem frameOutside (hx : IsNormal X.S) (r : Modification W X)
    (hF : PullsTo r B F) (hs : support E ⊆ r.f ⁻¹' (I.support : Set X.S))
    (w : W.S) (hw : r.f w ∉ I.support) {a : X.F} (ha : LocalEquation B (r.f w) a) :
    LocalEquation (F-E) w (r.pull a) := by
  obtain ⟨V,hV,h⟩ := ha
  refine ⟨r.f ⁻¹ᵁ V ⊓ r.f ⁻¹ᵁ outside I,⟨hV,hw⟩,(map_ne_zero _).mpr h.1,fun P hP => ?_⟩
  have hE : E P = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hP.2 (hs (Set.mem_iUnion₂.mpr ⟨P,hmem,subset_closure (Set.mem_singleton _)⟩))
  rw [Finsupp.sub_apply,hE,sub_zero]
  exact (hF P).unique (h.pullCoeff r P hP.1) hx

/-- On a normal chart a section has a regular local coefficient. Its
coefficient is a unit precisely where the section generates. -/
private theorem chartValue (hw : IsNormal W.S) {s : W.F} {V : W.S.Opens}
    (h : BB.Chart F s V) (w : W.S) {t : W.F} (ht : LocalEquation F w t) :
    Value w (s*t) (w ∈ V) := by
  obtain ⟨z,hz⟩ := Bounded.Pairing.section_germ hw ht h.2.1
  refine ⟨z,hz.trans (mul_comm _ _),?_⟩
  rw [h.2.2.2 w]
  constructor
  · intro hg
    obtain ⟨a,ha,he⟩ := Bounded.Loss.gen_unit hw ht hg
    rwa [FaithfulSMul.algebraMap_injective _ _ (hz.trans he.symm)]
  · exact fun hu => Bounded.Pairing.unit_generates ht z hu hz

/-- A regular coefficient and its unit test descend unchanged at an
isomorphism point of the modification. -/
private theorem valueOutside (r : Modification W X) {O : X.S.Opens}
    (hiso : IsIso (r.f ∣_ O)) (w : W.S) (hw : r.f w ∈ O) {s : X.F} {p : Prop}
    (h : Value w (r.pull s) p) : Value (r.f w) s p := by
  have := oldStalk r hiso w hw
  obtain ⟨z,hz,hu⟩ := h
  obtain ⟨b,rfl⟩ := (asIso (r.f.stalkMap w)).commRingCatIsoToRingEquiv.surjective z
  exact ⟨b,r.pull.injective ((r.pull_stalk w b).symm.trans hz),
    hu.trans (isUnit_map_iff (r.f.stalkMap w).hom b)⟩

/-- On the replacement, an affine base allows an arbitrarily high
power of a generating section of a relatively ample Cartier divisor.
The value criterion holds in every choice of local Cartier frame. -/
theorem localChart {Z : Variety k} (hy : IsNormal Y.S) (hb : IsAffine Z.S)
    {f : Y.S ⟶ Z.S} {D : Divisor Y} (ha : AmpleCartier f D) (y : Y.S) (N : ℕ) :
    ∃ (d : ℕ) (s : Y.F) (V : Y.S.Opens), N ≤ d ∧ 0 < d ∧ y ∈ V ∧ BB.Chart (d • D) s V ∧
      ∀ (z : Y.S) (a : Y.F), LocalEquation D z a → Value z (s*a^d) (z ∈ V) := by
  obtain ⟨m,s,V,hm,hs,hV,hA,hg⟩ := ha.2 ⟨⊤,isAffineOpen_top _⟩ y trivial
  have hs0 := ((hg y).mp hV).2.1
  have hgen (z : Y.S) : z ∈ V ↔ GeneratesAt D m s z :=
    ⟨fun hz => ((hg z).mp hz).2,fun h => (hg z).mpr ⟨trivial,h⟩⟩
  have hc := BB.powerChart (Nat.succ_pos N) hs0 (show IsSection D ⊤ m s from hs) hA hgen
  refine ⟨(N+1)*m,_,V,(Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hm),
    Nat.mul_pos (Nat.succ_pos _) hm,hV,hc,fun z a hz => ?_⟩
  exact chartValue hy hc z (Bounded.Loss.power_equation hz _)

/-- Each point away from the old fibre has an affine nonvanishing
open defined by a section of a multiple of the corrected polarization.
The reverse order estimate forces that section to vanish on the whole
new fibre. -/
theorem oldOpen [IsAlgClosed k] (hx : IsNormal X.S) (hbase : PointBase U)
    (r : Modification W X) (hw : IsNormal W.S) (hiso : IsIso (r.f ∣_ outside I))
    (hF : PullsTo r B F) (hs : support E ⊆ r.f ⁻¹' (I.support : Set X.S))
    (ha : AmpleCartier (r.f ≫ π) (F-E)) (S : Divisor Y) (e : X.F ≃+* Y.F)
    (u : X.S → X.F) (v : Y.S → Y.F)
    (hu : ∀ t : X.S, t ∉ I.support → LocalEquation B t (u t))
    (hrev : ∀ (d : ℕ) (s : X.F), 0 < d → s ≠ 0 → IsSection (d • (F-E)) ⊤ 1 (r.pull s) →
      ∀ y ∈ support S, Value y (e s * (v y)^d) False) :
    ∀ x : X.S, x ∉ I.support → ∃ (V : X.S.Opens) (d : ℕ) (s : X.F),
      x ∈ V ∧ IsAffineOpen V ∧ (∀ z ∈ V, z ∉ I.support) ∧ 0 < d ∧ s ≠ 0 ∧
      (∀ t : X.S, t ∉ I.support → Value t (s * (u t)^d) (t ∈ V)) ∧
      ∀ y ∈ support S, Value y (e s * (v y)^d) False := by
  intro x hx'
  obtain ⟨w,rfl⟩ := Resolution.surjective r x
  obtain ⟨m,hm,hA⟩ := BB.affinePower (pointStructureIso hbase) ha
  obtain ⟨n,t,V,hn,hwV,hV,hchart⟩ :=
    Session4.chartBasis hw hA (r.f ⁻¹ᵁ outside I) w hx'
  let d := n*m
  let s := r.pull.symm t
  have hd : 0 < d := Nat.mul_pos hn hm
  have he : r.pull s = t := r.pull.apply_symm_apply _
  have hs0 : s ≠ 0 := (map_ne_zero _).mpr hchart.1
  have hc : BB.Chart (d • (F-E)) (r.pull s) V := by
    rw [he,show d = n*m from rfl,mul_smul]
    exact hchart
  obtain ⟨O,hO,ho,hi⟩ := oldChart r hiso hV hc.2.2.1
  refine ⟨O,d,s,(hi w).mpr hwV,hO,fun z hz => ho hz,hd,hs0,?_,hrev d s hd hs0 hc.2.1⟩
  intro z hz
  obtain ⟨w',rfl⟩ := Resolution.surjective r z
  have ht := frameOutside hx r hF hs w' hz (hu _ hz)
  apply valueOutside r hiso w' hz
  rw [hi w',map_mul,map_pow]
  exact chartValue hw hc w' (Bounded.Loss.power_equation ht d)

end BCHM.BPF.Patch
end
