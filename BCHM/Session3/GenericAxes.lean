module
public import BCHM.Session3.GenericCut
public import BCHM.Session3.PencilTorus
import BCHM.Session3.GMainFibre
import BCHM.Session3.GraphSlope
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session5.Vertices
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Restricting a two-floor pencil at a specified failed point.
Both axes and their unique crossing survive. Their principal
equations restrict with the original exponents. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Comparison Session5
variable {k : Type u} [Field k] {X W Y T : Variety k} {p : ℕ}
  {D : TwoFloors X W} {C : Crossing D} {B : Divisor X}

abbrev axes (D : TwoFloors X W) := D.S.divisor + D.A.divisor + D.B

theorem equation_open (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    {D : Divisor X} {z : X.F} (h : Principal D z) :
    Principal (Open.divisor i D) (dominantFunctionFieldMap i z) := by
  refine ⟨(map_ne_zero _).mpr h.1,fun P => ?_⟩
  rw [Open.coeff,h.2,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

variable [IsAlgClosed k]

theorem Prepared.axes_data (h : Prepared p D B) : Data p D.f D.K (axes D) := by
  refine ⟨h.data.range,D.factorial,D.small,D.contr,h.data.rank,D.dlt,
    ratAdd (ratAdd (rat_prime D.S) (rat_prime D.A)) D.rational,?_⟩
  exact anti_slope D.f D.dlt.1.2.1.1 D.factorial D.negative D.pos
    (by simpa only [axes,add_assoc] using D.adjoint)

theorem Prepared.axes_failure (h : Prepared p D B)
    (desc : ∀ A, QCartier A → NumEq D.f.f A 0 → Descends D.f.f A)
    (x : W.S) (hx : FailsAt D.f D.K B x) : FailsAt D.f D.K (axes D) x :=
  h.data.change desc h.axes_data.rat h.axes_data.neg hx

theorem Prepared.axes_window (h : Prepared p D B) (V : Window D.f D.K (axes D)) :
    ∃ L : TwoFloors V.Y V.T, L.f = V.b ∧ L.ρ = D.ρ ∧
      Open.prime V.i L.S = D.S ∧ Open.prime V.i L.A = D.A ∧
      L.K = Open.divisor V.i D.K ∧ axes L = Open.divisor V.i (axes D) ∧
      ¬ HasFlip L ∧ RankOne L.f.f ∧ InRange p V.Y := by
  have d := h.axes_data
  have d' := V.restrict d
  obtain ⟨S,hs⟩ := V.survives d D.S D.negative
  obtain ⟨A,ha⟩ := V.survives d D.A (h.anti _ h.two)
  have es : Open.divisor V.i D.S.divisor = S.divisor := by rw [← hs,prime_eq]
  have ea : Open.divisor V.i D.A.divisor = A.divisor := by rw [← ha,prime_eq]
  have eq : S.divisor + A.divisor + Open.divisor V.i D.B = Open.divisor V.i (axes D) := by
    rw [← es,← ea];ext;rfl
  have hrel : QPrincipal (A.divisor + (D.ρ : ℝ) • S.divisor) := by
    rw [← es,← ea]
    convert qprincipal_open V.i D.relation using 1
    ext;rfl
  have hadj : QPrincipal (Open.divisor V.i D.K + S.divisor + A.divisor +
      Open.divisor V.i D.B - (D.κ : ℝ) • S.divisor) := by
    rw [← es,← ea]
    convert qprincipal_open V.i D.adjoint using 1
    ext;rfl
  have hneq : S ≠ A := fun he => D.distinct (hs.symm.trans ((congrArg _ he).trans ha))
  let L : TwoFloors V.Y V.T := ⟨V.b,V.hc,V.affine,d'.small,d'.fac,S,A,hneq,
    Open.divisor V.i D.K,Open.divisor V.i D.B,by rw [eq]; exact d'.dlt,
    fun Q => D.rational (Open.prime V.i Q),
    ⟨fun Q => D.floor.1 (Open.prime V.i Q),by rw [Open.coeff,hs];exact D.floor.2.1,
      by rw [Open.coeff,ha];exact D.floor.2.2.1,fun Q => D.floor.2.2.2 (Open.prime V.i Q)⟩,
    V.anti S (by rw [hs];exact D.negative),D.ρ,D.κ,D.pos,hrel,hadj⟩
  refine ⟨L,rfl,rfl,hs,ha,rfl,eq,?_,d'.rank,d'.range⟩
  change ¬FlipExists V.b (Open.divisor V.i D.K) (S.divisor + A.divisor + Open.divisor V.i D.B)
  rw [eq]
  exact V.noFlip D.factorial

theorem Prepared.crossing_window (h : Prepared p D B) (C : Crossing D)
    (V : Window D.f D.K (axes D)) (L : TwoFloors V.Y V.T)
    (hρ : L.ρ = D.ρ) (hs : Open.prime V.i L.S = D.S) (ha : Open.prime V.i L.A = D.A)
    (hb : axes L = Open.divisor V.i (axes D)) [IsDominant V.i] :
    ∃ C' : Crossing L, C'.P = Open.divisor V.i C.P ∧ C'.Q = Open.divisor V.i C.Q ∧
      C'.t = dominantFunctionFieldMap V.i C.t ∧ C'.u = dominantFunctionFieldMap V.i C.u := by
  obtain ⟨y,hy⟩ := Resolution.surjective D.f (V.j V.x)
  have hS := h.axes_data.fibre_at _ V.fail D.S D.negative hy
  have hA := h.axes_data.fibre_at _ V.fail D.A (h.anti _ h.two) hy
  have hcy : C.x ⤳ y := specializes_iff_mem_closure.mpr (C.cut ▸
    (show y ∈ D.S.locus ∩ D.A.locus from ⟨hS,hA⟩))
  have hr : C.x ∈ Set.range V.i := by
    rw [V.image]
    exact (hcy.map D.f.f.continuous).mem_open V.j.isOpenEmbedding.isOpen_range ⟨V.x,hy.symm⟩
  obtain ⟨x,hx⟩ := hr
  have hcut : L.S.locus ∩ L.A.locus = closure {x} := by
    ext t
    have mem (P : Prime V.Y) : V.i t ∈ (Open.prime V.i P).locus ↔ t ∈ P.locus := by
      simp only [Prime.locus,← specializes_iff_mem_closure]
      exact V.i.isOpenEmbedding.isInducing.specializes_iff
    rw [Set.mem_inter_iff,← mem,← mem,hs,ha,← Set.mem_inter_iff,C.cut,← hx,
      ← specializes_iff_mem_closure,← specializes_iff_mem_closure]
    exact V.i.isOpenEmbedding.isInducing.specializes_iff
  have es : Open.divisor V.i D.S.divisor = L.S.divisor := by rw [← hs,prime_eq]
  have ea : Open.divisor V.i D.A.divisor = L.A.divisor := by rw [← ha,prime_eq]
  have hc : Order.coheight x = 2 := by rw [← coheight_eq_of_isOpenImmersion V.i,hx,C.codim]
  have hsnc : SNCAt (axes L) x := by
    rw [hb]
    exact Open.snc V.i x (show SNCAt (axes D) (V.i x) by rw [hx]; exact C.snc) fun _ h => h
  refine ⟨⟨x,hc,hcut,hsnc,Open.divisor V.i C.P,Open.divisor V.i C.Q,?_,
    dominantFunctionFieldMap V.i C.t,dominantFunctionFieldMap V.i C.u,
    dominantFunctionFieldMap V.i C.z,C.h,C.l,C.positive,hρ.trans C.slope,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [Open.support_divisor,Open.support_divisor,Set.mem_preimage,Set.mem_preimage,hx]
    exact C.avoids
  · rw [← es]
    convert equation_open V.i C.divt using 1
    ext;rfl
  · rw [← ea]
    convert equation_open V.i C.divu using 1
    ext;rfl
  · convert equation_open V.i C.divz using 1
    ext;rfl

end BCHM.Graphs.Reduction
end
