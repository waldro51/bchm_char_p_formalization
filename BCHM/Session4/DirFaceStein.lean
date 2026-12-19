module

public import BCHM.Session4.DirMarked
public import BCHM.Session5.MovCovers
public import BCHM.Session4.ContractionIso
import BCHM.Session3.GStepsStein
import BCHM.Session2.FoundationsLift
import BCHM.Session5.MovContractions
import BCHM.Session5.DesNef
import BCHM.Session1.Linear
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Transport of a fixed polarization through successive normalized components. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z U V T : Variety k}

omit [IsAlgClosed k] in
theorem proj_comp {a : Y.S ⟶ X.S} {b : X.S ⟶ U.S} (ha : ProjectiveOver a)
    (hb : ProjectiveOver b) : ProjectiveOver (a ≫ b) :=
  ⟨IsProjectiveMorphism.comp ha.1 hb.1,by rw [Category.assoc,hb.2,ha.2]⟩

theorem map_const (hx : IsNormal X.S) (C : Curve X) {g : C.T.S ⟶ Y.S}
    (hc : ∀ x y, g x = g y) {D : Divisor Y} (hd : RCartier D) :
    mapDeg C g D = 0 := by
  unfold mapDeg
  rw [mapDegConst hx C hc hd,csInf_singleton]

theorem deg_eq (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (C : Curve X) {g : X.S ⟶ Y.S} (hg : ProjectiveOver g)
    {A : Divisor Y} {H : Divisor X} (h : Restricts g A H) :
    degree C H = mapDeg C (C.f ≫ g) A :=
  mapDegRestriction hx hx hy C C.overK hg.2 h

theorem deg_quotient (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (f : X.S ⟶ Y.S) (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (C : Curve Y) {g : Y.S ⟶ Z.S} {h : Y.S ⟶ T.S}
    (hg : ProjectiveOver g) (hh : ProjectiveOver h)
    (hz : IsNormal Z.S) (ht : IsNormal T.S)
    {A : Divisor Z} {B : Divisor T} (ha : RCartier A) (hb : RCartier B)
    {π : Y.S ⟶ U.S} (hv : C.Vertical π)
    (he : ∀ E : Curve X, E.Vertical (f ≫ π) →
      mapDeg E (E.f ≫ f ≫ g) A = mapDeg E (E.f ≫ f ≫ h) B) :
    mapDeg C (C.f ≫ g) A = mapDeg C (C.f ≫ h) B := by
  obtain ⟨E,l,hl,hls,hlc⟩ := Foundations.coverLift f hf hs C
  have hev : E.Vertical (f ≫ π) := by
    intro x y
    change π ((E.f ≫ f) x) = π ((E.f ≫ f) y)
    rw [← hlc]
    exact hv _ _
  obtain ⟨d,e,hd,he',hr⟩ := coverDegree l hls
  have hll : l ≫ C.T.toSpec = E.T.toSpec := by
    rw [← C.overK,← Category.assoc,hlc,Category.assoc,hf.2,E.overK]
  apply mul_left_cancel₀ (show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne')
  rw [← mapDegCover hx hy hz E C (by rw [Category.assoc,hg.2,C.overK]) hll hls d e he' hr ha,
    ← mapDegCover hx hy ht E C (by rw [Category.assoc,hh.2,C.overK]) hll hls d e he' hr hb,
    ← Category.assoc, ← Category.assoc, hlc, Category.assoc, Category.assoc]
  exact he E hev

theorem factor_contracted (a : Modification X Y) (hy : IsNormal Y.S)
    (b : X.S ⟶ W.S) (hp : ProjectiveOver b)
    (hc : ∀ C : Curve X, C.Vertical a.f → C.Vertical b) :
    ∃ f : Y.S ⟶ W.S, a.f ≫ f = b := by
  apply Directed.descend_graph a b hy
  intro y
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have : LocallyOfFiniteType Y.toSpec := locallyOfFiniteTypeOfVariety Y
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty y).closure isClosed_closure.isLocallyClosed
  obtain ⟨V,hv,hs⟩ := Graphs.affine_for_finite W (Session4.finiteImage a.projective hp hc z hzc)
  let F := b ⁻¹' (V : Set W.S)ᶜ
  have hf : IsClosed F := V.isOpen.isClosed_compl.preimage b.continuous
  let U : Y.S.Opens := ⟨(a.f '' F)ᶜ, (a.f.isClosedMap F hf).isOpen_compl⟩
  have hzu : z ∈ U := by
    rintro ⟨x,hx,hxz⟩
    exact hx (hs ⟨x,hxz,rfl⟩)
  refine ⟨U,V,(specializes_iff_mem_closure.mpr hz).mem_open U.isOpen hzu,hv,?_⟩
  intro x hx
  exact by_contra fun h => hx ⟨x,h,rfl⟩

/-- A fixed positive degree bound comes from the initial Stein base. -/
def Polar (i : Y.S ⟶ X.S) (π : X.S ⟶ U.S) (M : Divisor X) (δ : ℝ) : Prop :=
  ∃ (Z : Variety k) (q : Z.S ⟶ U.S) (t : Y.S ⟶ Z.S) (H : Divisor Z),
    IsNormal Z.S ∧ ProjectiveOver q ∧ ProjectiveOver t ∧ t ≫ q = i ≫ π ∧ RCartier H ∧
    (∀ C : Curve Z, C.Vertical q → δ ≤ degree C H) ∧
    ∀ C : Curve Y, C.Vertical (i ≫ π) →
      mapDeg C (C.f ≫ i) M = mapDeg C (C.f ≫ t) H

omit [IsAlgClosed k] in
theorem Polar.mono {i : Y.S ⟶ X.S} {π : X.S ⟶ U.S} {M : Divisor X} {δ ε : ℝ}
    (h : Polar i π M δ) (hle : ε ≤ δ) : Polar i π M ε := by
  obtain ⟨Z,q,t,H,hz,hq,ht,he,hH,hpos,hdeg⟩ := h
  exact ⟨Z,q,t,H,hz,hq,ht,he,hH,fun C hv => hle.trans (hpos C hv),hdeg⟩

theorem Polar.gap {i : Y.S ⟶ X.S} {π : X.S ⟶ U.S} {M : Divisor X} {δ : ℝ}
    (h : Polar i π M δ) (hy : IsNormal Y.S) (C : Curve Y) (hv : C.Vertical (i ≫ π))
    (hn : mapDeg C (C.f ≫ i) M ≠ 0) : δ ≤ mapDeg C (C.f ≫ i) M := by
  obtain ⟨Z,q,t,H,hz,hq,ht,he,hH,hpos,hdeg⟩ := h
  rw [hdeg C hv] at hn ⊢
  by_cases hc : ∃ x y, (C.f ≫ t) x ≠ (C.f ≫ t) y
  · let E : Curve Z := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ t,by rw [Category.assoc,ht.2,C.overK],hc⟩
    apply hpos E
    rw [← he] at hv
    exact hv
  push Not at hc
  exact (hn (map_const hy C hc hH)).elim

theorem over_eq (hx : IsNormal W.S) {i : Y.S ⟶ X.S}
    {π : X.S ⟶ U.S} {M : Divisor X}
    (a : Modification W Y) (C : Curve W)
    (hv : C.Vertical (a.f ≫ i ≫ π)) (hm : RCartier M)
    {t : Y.S ⟶ Z.S} {H : Divisor Z} (hH : RCartier H)
    (he : ∀ E : Curve Y, E.Vertical (i ≫ π) →
      mapDeg E (E.f ≫ i) M = mapDeg E (E.f ≫ t) H) :
    mapDeg C (C.f ≫ a.f ≫ i) M = mapDeg C (C.f ≫ a.f ≫ t) H := by
  by_cases hc : ∃ x y, (C.f ≫ a.f) x ≠ (C.f ≫ a.f) y
  · let E : Curve Y := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ a.f,by
      rw [Category.assoc,a.projective.2,C.overK],hc⟩
    rw [← Category.assoc,← Category.assoc]
    exact he E hv
  push Not at hc
  rw [map_const hx C (fun x y => congrArg i (hc x y)) hm,
    map_const hx C (fun x y => congrArg t (hc x y)) hH]

set_option maxHeartbeats 1000000 in
theorem Polar.transfer {i : Y.S ⟶ X.S} {π : X.S ⟶ U.S} {M : Divisor X} {δ : ℝ}
    {j : T.S ⟶ V.S} {ρ : V.S ⟶ U.S} {N : Divisor V}
    (h : Polar i π M δ) (hv : IsNormal V.S)
    (ht : IsNormal T.S) (hw : IsNormal W.S)
    (hj : ProjectiveOver j) (hρ : ProjectiveOver ρ)
    (hm : RCartier M) (hn : RCartier N) (hδ : 0 < δ)
    (a : Modification W Y) (b : Modification W T)
    (hcom : a.f ≫ i ≫ π = b.f ≫ j ≫ ρ)
    (hcomp : ∀ C : Curve W, mapDeg C (C.f ≫ a.f ≫ i) M = mapDeg C (C.f ≫ b.f ≫ j) N) :
    Polar j ρ N δ := by
  obtain ⟨Z,q,t,H,hz,hq,htp,htq,hH,hpos,hdeg⟩ := h
  have he (C : Curve W) (hC : C.Vertical (b.f ≫ j ≫ ρ)) :
      mapDeg C (C.f ≫ b.f ≫ j) N = mapDeg C (C.f ≫ a.f ≫ t) H := by
    rw [← hcomp C]
    exact over_eq hw a C (hcom.symm ▸ hC) hm hH hdeg
  have hc (C : Curve W) (hC : C.Vertical b.f) : C.Vertical (a.f ≫ t) := by
    have hv' : C.Vertical (b.f ≫ j ≫ ρ) := fun x y => congrArg (j ≫ ρ) (hC x y)
    have hzero := he C hv'
    rw [map_const hw C (fun x y => congrArg j (hC x y)) hn] at hzero
    by_contra hne
    unfold Curve.Vertical at hne
    push Not at hne
    let E : Curve Z := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ a.f ≫ t,by
      rw [Category.assoc,Category.assoc,htp.2,a.projective.2,C.overK],hne⟩
    have he' : E.Vertical q := by
      have : C.Vertical ((a.f ≫ t) ≫ q) := by rw [Category.assoc,htq,hcom]; exact hv'
      exact this
    exact (hδ.trans_le (hpos E he')).ne hzero
  obtain ⟨l,hl⟩ := factor_contracted b ht _ (proj_comp a.projective htp) hc
  have := Directed.epi_modification b
  have hlq : l ≫ q = j ≫ ρ := by
    rw [← cancel_epi b.f,← Category.assoc,hl,Category.assoc,htq,hcom]
  have := isProper_of_isProjectiveMorphism _ hq.1
  have hlp : ProjectiveOver l :=
    ⟨IsProjectiveMorphism.of_comp l q (by rw [hlq]; exact (proj_comp hj hρ).1),
      by rw [← hq.2,← Category.assoc,hlq,(proj_comp hj hρ).2]⟩
  refine ⟨Z,q,l,H,hz,hq,hlp,hlq,hH,hpos,fun C hC => ?_⟩
  exact deg_quotient hw ht b.f b.projective (Resolution.surjective b) C hj hlp hv hz hn hH hC
    (fun E hE => by rw [hl]; exact he E hE)

end BCHM.BPF.Face
end
