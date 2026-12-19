module

public import BCHM.Types.Induction
public import BCHM.Session2.ResolutionSectorCover
public import BCHM.Session2.ResolutionSectorChart
public import BCHM.Session2.ResolutionWallAxes
import BCHM.Session2.ResolutionWall
import BCHM.Session2.ResolutionPencilSwap
import BCHM.Session2.FiniteCover
import BCHM.Session2.WallView
import BCHM.Session2.WallOpposite
import BCHM.Session2.ComparisonSides

/-! Finite generation on the first wall of the pencil. Both charts
use the original cut calculations, reversing the subdivision for the
second chart. Their union covers the nontrivial fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
open WallChart
variable [IsAlgClosed k] {m : ℕ} {F : Fan m} {T : FanModel F W} {o w : Fin m}
variable {q : Modification T.Y X}

theorem chartLocal (hc : Retained C) (hg : G.Valid) (H : System G J)
    (a : InitialMap C T q) (ho : F.v o.castSucc = (J.a,J.b))
    (hr : H.bound ≤ (F.v o.succ).1) (A : WallMap T o) :
    LocalFG A.g.f (T.E o.castSucc).divisor (chart A) := by
  have := D.affine
  obtain ⟨Y,j,V,hj,_,hj',he,_⟩ := view A a.normal (selfTracks T)
  have hv := A.proper.2.1.2.1
  rw [← hj']
  refine WallGeneration.ofOpen A.g hv A.proper.1 (Modification.identity Y) V.normal
    (fun Q => Q.property) j _ V.E.divisor ?_ (centralChart hc hg H a ho hr V)
  intro P Q h
  change A.g.f P.val = j Q.val at h
  have heq : T.E o.castSucc = P ↔ V.E = Q := by
    constructor
    · rintro rfl
      exact Subtype.ext (j.isOpenEmbedding.injective (he.trans h))
    · rintro rfl
      exact (A.g.primeOver hv ⟨_,A.proper.1 (T.E o.castSucc)⟩).unique rfl (h.trans he)
  simp only [Prime.divisor,Finsupp.single_apply,heq]

theorem central {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties) (h : LocalFG B.f.f B.P B.torus) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (o w : Fin m), w.succ = o.castSucc →
      F.v o.castSucc = (J.a,J.b) → N ≤ (F.v o.succ).1 → N ≤ (F.v w.castSucc).2 →
      ∀ (T : FanModel F W) {q : Modification T.Y X}, InitialMap C T q → ∀ A : WallMap T o,
        FinitelyGeneratedOver A.g.f (T.E o.castSucc).divisor ∧
          WallPair.AdjacentFibres (datum A) := by
  obtain ⟨G,hg⟩ := (twoFloorComparison hp dim prior hd hn C).2.1 hc
  obtain ⟨H⟩ := system hp hd hn hr hc B hb G hg h
  obtain ⟨Q,hQ,_,_,hu,ht⟩ := PencilSwap.other B hb h
  let U := PencilSwap.pencil B Q hQ
  have hc' : Retained (PencilSwap.crossing J) := hc
  obtain ⟨G',hg'⟩ := (twoFloorComparison hp dim prior hd hn (PencilSwap.crossing J)).2.1 hc'
  obtain ⟨H'⟩ := system (J := PencilSwap.weights J) hp hd hn hr hc' U hu G' hg' ht
  refine ⟨max H.bound H'.bound,?_⟩
  intro m F o w hw ho hs ht' T q a A
  obtain ⟨M,hm,hM,hL,hE⟩ := mirrorWall a hw ho A
  let A' : WallMap (reverse T) w.rev :=
    ⟨A.V,A.g,A.v,M,A.comm,A.proper,⟨hm,hM⟩,hL,hE⟩
  have hcover : ∀ y : A.V.S, ¬ IsoAt A.g.f y → y ∈ chart A ∨ y ∈ chart A' := by
    apply cover A a.normal hw (chart A')
    have he : (chart A' : Set A.V.S)ᶜ = support A'.M := compl_compl _
    rw [he]
    change A'.g.f ⁻¹' support A'.M = _
    rw [← supportPull A' a.normal,wall_reverse]
  constructor
  · apply FiniteCover.glue a.normal
    intro y
    by_cases hi : IsoAt A.g.f y
    · exact WallGeneration.nearIso A.g a.normal _ (T.fac _ (primeIntegral _)) y hi
    rcases hcover y hi with h₁|h₂
    · exact ⟨chart A,h₁,chartLocal hc hg H a ho ((le_max_left _ _).trans hs) A⟩
    have hv : (mirror F).v w.rev.castSucc = ((PencilSwap.weights J).a,(PencilSwap.weights J).b) := by
      change (F.v w.rev.castSucc.rev).swap = _
      rw [Fin.rev_castSucc,Fin.rev_rev,hw,ho,PencilSwap.weightsA,PencilSwap.weightsB];rfl
    have hr' : H'.bound ≤ ((mirror F).v w.rev.succ).1 := by
      change H'.bound ≤ (F.v w.rev.succ.rev).2
      rw [Fin.rev_succ,Fin.rev_rev]
      exact (le_max_right _ _).trans ht'
    have hE' : (reverse T).E w.rev.castSucc = T.E o.castSucc := by
      change T.E w.rev.castSucc.rev = _
      rw [Fin.rev_castSucc,Fin.rev_rev,hw]
    refine ⟨chart A',h₂,?_⟩
    rw [← hE']
    exact chartLocal (J := PencilSwap.weights J) hc' hg' H' (start_reverse J a) hv hr' A'
  intro y hy
  rcases hcover y hy with h₁|h₂
  · exact ⟨o,fun x hx => pairChart A a.normal x (hx.symm ▸ h₁)⟩
  refine ⟨w,fun x hx l hl => ?_⟩
  have he : (reverse T).E l.rev = T.E l := congrArg T.E (Fin.rev_rev _)
  have hv : A'.g.f x ∈ chart A' := by
    change (datum A).g.f x ∈ chart A'
    rwa [hx]
  have hj := pairChart A' a.normal x hv l.rev (by rw [he];exact hl)
  rw [← Fin.rev_succ,← Fin.rev_castSucc,Fin.rev_inj,Fin.rev_inj] at hj
  exact hj.symm

end BCHM.Comparison.Sector
end
