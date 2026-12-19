module

public import BCHM.Session3.GStepsLimitReserve
import BCHM.Session3.StratumWall
import BCHM.Session5.Box
import Mathlib.Tactic.Linarith

/-!
# A recurrent horizontal prime

The retained point can be arbitrary, including the generic point.
We keep the inverse image of a neighbourhood at every stage. The original
scaling bound allows us to take a fixed positive part of the limiting
ample summand before making the one-prime replacement.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.OpenSteps
open Session3 Directed
variable {k : Type u} [Field k] {W U : Variety k} {f : W.S ⟶ U.S}
    (D : OpenSteps f) {t : ℝ} {p : ℕ}

theorem keeps_generic (i : ℕ) :
    f ⁻¹' {genericPoint U.S} ⊆ Set.range (D.S i).j := by
  obtain ⟨V,hV⟩ := D.openBase i
  have h : (D.S i).j (genericPoint (D.S i).B.S) ∈ Set.range (D.S i).j :=
    Set.mem_range_self _
  rw [hV] at h ⊢
  intro w hw
  change f w ∈ V
  rw [show f w = genericPoint U.S from hw]
  exact (genericPoint_specializes _).mem_open V.isOpen h

def changeAt (z : U.S) (P : ∀ i, Prime (D.S i).stage.X) (i : ℕ) : Prop :=
  ∃ x ∈ (P i).locus, D.projection i x = z ∧ ¬ IsoAt (D.w i).f.f ((D.w i).f.f x)

def activeAt (z : U.S) (i : ℕ) : Prop :=
  ∃ x : (D.S i).stage.X.S, D.projection i x = z ∧
    ¬ IsoAt (D.w i).f.f ((D.w i).f.f x) ∧
    ∃ P : Prime (D.S i).stage.X, (D.S i).stage.B P = 1 ∧ x ∈ P.locus

theorem active_of_negative [IsAlgClosed k] {z : U.S} (i : ℕ)
    (h : (D.w i).FloorNegative) (x : (D.S i).stage.X.S) (hx : D.projection i x = z)
    (hn : ¬ IsoAt (D.w i).f.f ((D.w i).f.f x)) : D.activeAt z i := by
  obtain ⟨P,hP,ha⟩ := h
  exact ⟨x,hx,hn,P,hP,by_contra fun h =>
    hn (isoOutsideNegativePrime (D.w i).cf (D.S i).stage.pair.1.2.1.1 P ha x h)⟩

def Retains (z : U.S) : Prop :=
  ∀ i, ∃ O : U.S.Opens, z ∈ O ∧ f ⁻¹' (O : Set U.S) ⊆ Set.range (D.S i).j

theorem retains_generic : D.Retains (genericPoint U.S) := by
  intro i
  obtain ⟨V,hV⟩ := D.openBase i
  have h : (D.S i).j (genericPoint (D.S i).B.S) ∈ Set.range (D.S i).j :=
    Set.mem_range_self _
  rw [hV] at h
  exact ⟨V,(genericPoint_specializes _).mem_open V.isOpen h,hV.ge⟩

theorem retains_of_active (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (h : ∃ᶠ i in atTop, D.activeAt z i) : D.Retains z := by
  obtain ⟨j,x,hx,_⟩ := h.exists
  intro i
  obtain ⟨O,ho⟩ := D.openBase i
  let v := (D.S j).j ((D.S j).stage.π x)
  have hv : f v = z := hx
  have hv' : v ∈ Set.range (D.S i).j := keeps i hv
  rw [ho] at hv'
  exact ⟨O,hv ▸ (show f v ∈ O from hv'),ho.ge⟩

theorem tracks_at {z y : U.S} (ho : D.Retains z) (hy : y ⤳ z)
    {i : ℕ} {P : Prime (D.S i).stage.X} {Q : Prime (D.S (i+1)).stage.X}
    (h : D.tracks z i P Q) : D.tracks y i P Q := by
  obtain ⟨h₁,h₂,j,hj,hk,hb,hc,hs,_,he,hg,u,hu,hπ,hj',hbase⟩ := h
  refine ⟨h₁,h₂,j,hj,hk,hb,hc,hs,?_,he,hg,u,hu,hπ,hj',hbase⟩
  have := (D.S i).openImage
  rw [hj']
  intro x hx
  obtain ⟨O,hO,hsub⟩ := ho (i+1)
  have hxy : f ((D.S i).j ((D.R i).π x)) = y := hx
  obtain ⟨a,ha⟩ := hsub (show (D.S i).j ((D.R i).π x) ∈ f ⁻¹' (O : Set U.S) from
    by change f _ ∈ O;rw [hxy];exact hy.mem_open O.isOpen hO)
  refine ⟨a,(D.S i).j.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply,hbase,ha]

variable [IsAlgClosed k] [CharP k p]

theorem track_at (hp : p.Prime) (hd : InRange p (D.S 0).stage.X) {z : U.S}
    (ho : D.Retains z) (h : ∃ᶠ i in atTop, D.activeAt z i) :
    ∃ y : U.S, y ⤳ z ∧ ∃ P, D.PrimeTrack y P ∧ ∃ᶠ i in atTop, D.changeAt z P i := by
  have keeps (i : ℕ) : f ⁻¹' {z} ⊆ Set.range (D.S i).j := by
    obtain ⟨O,hz,hO⟩ := ho i
    exact fun w hw => hO (show f w ∈ O from (show f w = z from hw).symm ▸ hz)
  choose e he using D.preceding z hp hd keeps
  let B (i : ℕ) (Q : Floor (D.S i).stage) :=
    ∃ x ∈ Q.val.locus, D.projection i x = z ∧ ¬ IsoAt (D.w i).f.f ((D.w i).f.f x)
  have hb : ∃ᶠ i in atTop, ∃ Q, B i Q := by
    refine h.mono ?_
    rintro i ⟨x,hx,hn,P,hP,hxP⟩
    exact ⟨⟨P,hP⟩,x,hxP,hx,hn⟩
  obtain ⟨Q,hQ,hfreq⟩ := Strata.compatible e B hb
  have hlink (i) := show D.tracks z i (Q i).val (Q (i+1)).val by
    simpa only [hQ] using he i (Q (i+1))
  let y := D.projection 0 (Q 0).val.val
  have hsame (i : ℕ) : D.projection i (Q i).val.val = y := by
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg f (hlink i).1.symm).trans ih
  have hy : y ⤳ z := by
    obtain ⟨j,x,hx,hh,_⟩ := hfreq.exists
    rw [← hsame j,← hh]
    exact (specializes_iff_mem_closure.mpr hx).map (D.projection j).continuous
  exact ⟨y,hy,fun i => (Q i).val,⟨fun i => (Q i).property,
    fun i => D.tracks_at ho hy (hlink i),hsame,
    hfreq.mono fun _ ⟨x,hx,_,hn⟩ => ⟨x,hx,hn⟩⟩,hfreq⟩

theorem horizontal_track (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    {s : ℕ} (h : ∃ᶠ i in atTop, D.touches i s) :
    ∃ P, D.PrimeTrack (genericPoint U.S) P ∧
      ∃ᶠ i in atTop, D.changeAt (genericPoint U.S) P i := by
  have hact : ∃ᶠ i in atTop, D.activeAt (genericPoint U.S) i := by
    refine h.mono ?_
    rintro i ⟨x,Z,hx,hz,⟨J,⟨P,hP⟩,hu,_,hs,_⟩,_,hn⟩
    exact ⟨x,hx,hn,P,hu P hP,hs P hP hz⟩
  obtain ⟨y,hy,h'⟩ := D.track_at hp hd D.retains_generic hact
  rwa [show y = genericPoint U.S from (hy.antisymm (genericPoint_specializes _)).eq] at h'

variable {D}

theorem controlled.zero (h : D.controlled t) {P : Prime (D.S 0).stage.X}
    (hu : (D.S 0).stage.B P = 1) : (D.S 0).stage.C P = 0 := by
  obtain ⟨δ,hδ,hc⟩ := h.2.1
  have hh := hc P
  simp only [Fraction,Finsupp.filter_apply,hu,ne_eq,not_true_eq_false,
    ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right hh hδ) (h.1 P)

theorem controlled.ample (h : D.controlled t) :
    AmpleFraction (D.S 0).stage.π (D.S 0).stage.B := by
  let a := (D.S 0).stage
  obtain ⟨δ,hδ,hc⟩ := h.2.1
  have ht : 0 ≤ t := ge_of_tendsto h.2.2.1 (Eventually.of_forall fun i => (D.pos i).le)
  have hpos : 0 < δ+t := add_pos_of_pos_of_nonneg hδ ht
  obtain ⟨A,hA,ha,hf⟩ := h.2.2.2.2
  have h' : 0 < δ/(δ+t) := div_pos hδ hpos
  refine ⟨_,smul_nonneg h'.le hA,Session5.scaleAmple ha h',fun P => ?_⟩
  by_cases hu : a.B P = 1
  · have hh : A P ≤ 0 := by
      have hz := h.zero hu
      change a.C P = 0 at hz
      have hr : A P ≤ Fraction (a.B+t • a.C) P := hf P
      rw [Fraction,Finsupp.filter_apply] at hr
      simpa only [Finsupp.add_apply,Finsupp.smul_apply,
        hu,hz,smul_zero,add_zero,ne_eq,not_true_eq_false,if_false] using hr
    have hz : A P = 0 := le_antisymm hh (hA P)
    change ((δ/(δ+t)) • A) P ≤ Fraction a.B P
    simp [Fraction,hz,hu]
  have h₁ : δ * a.C P ≤ a.B P := by
    change (δ • a.C) P ≤ a.B P
    exact (hc P).trans (fraction_le a.pair.1.1 P)
  have h₂ : A P ≤ a.B P + t * a.C P :=
    (hf.trans (fraction_le h.2.2.2.1.1.1)) P
  change δ/(δ+t) * A P ≤ Fraction a.B P
  rw [Fraction,Finsupp.filter_apply,if_pos hu,div_mul_eq_mul_div,div_le_iff₀ hpos]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_left h₂ hδ.le]

theorem controlled.reserve (h : D.controlled t) (hp : p.Prime)
    {P : ∀ i, Prime (D.S i).stage.X} {z : U.S} (q : D.PrimeTrack z P) :
    ∀ i, Nonempty (Cuts.Reserve (D.S i).stage (P i) t) := by
  have hu : ((D.S 0).stage.B + t • (D.S 0).stage.C) (P 0) = 1 := by
    simp [q.unit 0,h.zero (q.unit 0)]
  exact Cuts.reserve_all hp q (fun i => le_of_tendsto h.2.2.1
    ((eventually_ge_atTop i).mono fun _ he => D.mono he))
    (Cuts.reserve hp h.2.2.2.1 (RelLinEq.refl _ _) hu h.2.2.2.2)

end BCHM.Graphs.OpenSteps
end
