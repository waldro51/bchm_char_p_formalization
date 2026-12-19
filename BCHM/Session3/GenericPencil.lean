module
public import BCHM.Session3.GenericAxes
public import BCHM.Session3.GenericGraph
import BCHM.Session3.AmpleModels
import BCHM.Session3.GStepsModification
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionFanIdeal
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Comparison of two pencils before and after restriction.
The universal property identifies both normal graphs. The
polarizations then agree because both pull back the same divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Comparison Comparison.PencilBlowup Comparison.FanBlowup
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C}
  {V : Window D.f D.K (axes D)} {L : TwoFloors V.Y V.T}

theorem restricted_weights (J : PencilWeights C) (V : Window D.f D.K (axes D))
    (L : TwoFloors V.Y V.T) (C' : Crossing L) [IsDominant V.i]
    (hρ : L.ρ = D.ρ) (hs : Open.prime V.i L.S = D.S) (ha : Open.prime V.i L.A = D.A)
    (hp : C'.P = Open.divisor V.i C.P) (hq : C'.Q = Open.divisor V.i C.Q)
    (ht : C'.t = dominantFunctionFieldMap V.i C.t)
    (hu : C'.u = dominantFunctionFieldMap V.i C.u) :
    ∃ J' : PencilWeights C', J'.μ = dominantFunctionFieldMap V.i J.μ := by
  have es : Open.divisor V.i D.S.divisor = L.S.divisor := by rw [← hs,prime_eq]
  have ea : Open.divisor V.i D.A.divisor = L.A.divisor := by rw [← ha,prime_eq]
  have hm : Cartier (J.m • L.S.divisor) := by
    rw [← es]
    convert Open.cartier V.i J.cartier.1 using 1
    ext;rfl
  have hl : Cartier (J.l • L.A.divisor) := by
    rw [← ea]
    convert Open.cartier V.i J.cartier.2 using 1
    ext;rfl
  have he : Principal (J.m • C'.P - J.l • C'.Q) (dominantFunctionFieldMap V.i J.z) := by
    rw [hp,hq]
    convert equation_open V.i J.rel using 1
    ext;rfl
  refine ⟨⟨J.m,J.l,J.pos,⟨hm,hl⟩,dominantFunctionFieldMap V.i J.z,he,hρ.trans J.slope⟩,?_⟩
  simp only [PencilWeights.μ,ht,hu,map_div₀,map_mul,map_inv₀,map_pow]

variable {C' : Crossing L} {J' : PencilWeights C'}

theorem compare_maps (G : Pencil J) (H : Pencil J')
    (u : H.Y.S ⟶ G.Y.S) (v : H.V.S ⟶ G.V.S) [IsOpenImmersion v]
    (hr : u ≫ G.r.f = H.r.f ≫ V.i)
    (hs : v ≫ G.s.f = H.s.f ≫ V.j)
    (hv : Set.range v = G.s.f ⁻¹' Set.range V.j)
    (hd : V.i ≫ D.f.f = L.f.f ≫ V.j) :
    u ≫ G.f.f = H.f.f ≫ v := by
  have hc : (u ≫ G.f.f) ≫ G.s.f = (H.f.f ≫ H.s.f) ≫ V.j := by
    rw [Category.assoc,G.comm,← Category.assoc,hr,Category.assoc,hd,
      ← Category.assoc,← H.comm]
  have hsub : Set.range (u ≫ G.f.f) ⊆ Set.range v := by
    rw [hv]
    rintro _ ⟨x,rfl⟩
    exact ⟨(H.f.f ≫ H.s.f) x,congrArg (fun q : H.Y.S ⟶ W.S => q x) hc.symm⟩
  let j := IsOpenImmersion.lift v (u ≫ G.f.f) hsub
  have hj : j ≫ v = u ≫ G.f.f := IsOpenImmersion.lift_fac _ _ _
  have he : j ≫ H.s.f = H.f.f ≫ H.s.f := by
    rw [← cancel_mono V.j,Category.assoc,← hs,← Category.assoc,hj,hc]
  have eq : j = H.f.f := Models.uniqueOver (Resolution.compose H.s H.f) H.s j H.f.f he rfl
  exact hj.symm.trans (congrArg (fun f => f ≫ v) eq)

set_option maxHeartbeats 2000000 in
theorem compare_pencils (G : Pencil J) (H : Pencil J')
    [IsDominant V.i] (hμ : J'.μ = dominantFunctionFieldMap V.i J.μ)
    (hp : C'.P = Open.divisor V.i C.P) (hd : V.i ≫ D.f.f = L.f.f ≫ V.j) :
    ∃ (u : H.Y.S ⟶ G.Y.S) (v : H.V.S ⟶ G.V.S) (_ : IsOpenImmersion u) (_ : IsOpenImmersion v),
      v ≫ G.V.toSpec = H.V.toSpec ∧ u ≫ G.f.f = H.f.f ≫ v ∧
      v ≫ G.s.f = H.s.f ≫ V.j ∧ H.P = Open.divisor u G.P ∧ ∀ y ∈ H.torus, v y ∈ G.torus := by
  have := Open.dominant V.j
  have := D.affine
  obtain ⟨I,hI⟩ := supported D.dlt.1.2.1.1 D.S J.m
  obtain ⟨K,hK⟩ := supported D.dlt.1.2.1.1 D.A J.l
  obtain ⟨u,hu,_,hr,_⟩ := Generic.graph_open (pencil_presents J hI hK)
    G.r G.gx H.r V.i V.hi (by rw [← hμ]; exact H.gx)
  let z := D.f.pull.symm J.μ
  have he : L.f.pull.symm J'.μ = dominantFunctionFieldMap V.j z := by
    apply L.f.pull.symm_apply_eq.mpr
    rw [Open.pull_square L.f D.f V.j V.i hd]
    unfold z
    rw [RingEquiv.apply_symm_apply,hμ]
  obtain ⟨N,hN⟩ := affine_presents z ((map_ne_zero _).mpr (divisor_mu J).1)
  obtain ⟨v,hv,hv',hs,hvs⟩ := Generic.graph_open hN G.s G.gw H.s V.j V.hj
    (by rw [← he]; exact H.gw)
  have := Open.dominant v
  refine ⟨u,v,hu,hv,hv',compare_maps G H u v hr hs hvs hd,hs,?_,?_⟩
  · have hP : PullsTo H.r C'.P (Open.divisor u G.P) := by
      rw [hp]
      exact fun Q => Discard.pull_open G.r H.r V.i u hr (G.pull (Open.prime u Q))
    ext Q
    exact (H.pull Q).unique (hP Q) L.dlt.1.2.1.1
  · intro y hy
    have h := Open.pull_square H.s G.s V.j v hs z
    rw [← he] at h
    change Reg y (H.s.pull (L.f.pull.symm J'.μ)) ∧ Reg y (H.s.pull (L.f.pull.symm J'.μ))⁻¹ at hy
    rw [h,← map_inv₀,Generic.reg_open,Generic.reg_open] at hy
    exact hy

end BCHM.Graphs.Reduction
end
