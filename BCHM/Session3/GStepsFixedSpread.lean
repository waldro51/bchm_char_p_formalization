module

public import BCHM.Session3.GStepsOpenStop
import BCHM.Session4.OpenMargin
import BCHM.Session3.FlipPositivity

/-! # Stabilization of an infinite sequence of shrinking small models

The fixed spread can start on any tail. It is obtained by minimizing
the relative numerical rank among the open restrictions that contain
all generizations of the retained fibre. Marked-model finiteness is used on
the resulting single projective morphism. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Cuts.Sequence
open Session3 SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W V : Variety k} {f : W.S ⟶ U.S} {D : Sequence f}

attribute [local instance] op Fixed.op Portion.op Domain.op Domain.baseOpen

theorem Fixed.limit (H : Fixed D V) {K B : Divisor (D.S 0).X}
    (hk : KltPair K B) (hb : Big (D.S 0).π B) {t : ℝ}
    (he : NumEq (D.S 0).π (K+B) ((D.S 0).D+t • (D.S 0).C)) :
    ∃ L G, KltPair L G ∧ Big H.R.π G ∧ NumEq H.R.π (L+G) (H.R.D+t • H.R.C) := by
  let q := H.source
  have hn := restrict_num (D.S 0).normal H.R.normal q.overK
    (Open.restrict_real q.i hk.1.2.2)
    (Open.restrict_real q.i (realCartierOfFactorial (D.S 0).fac _)) he
  refine ⟨_,_,Session4.onOpenKlt q.i q.overK H.R.normal hk,
    Session4.onOpenBig q.i H.b q.square q.image hb,?_⟩
  rw [q.adj,q.scale]
  have he' : Open.divisor q.i ((D.S 0).D+t • (D.S 0).C) =
      Open.divisor q.i (D.S 0).D + t • Open.divisor q.i (D.S 0).C := by
    ext P
    simp only [Open.coeff,Finsupp.add_apply,Finsupp.smul_apply]
  rw [he',show Open.divisor q.i (K+B) = Open.divisor q.i K + Open.divisor q.i B by
    ext P; simp only [Open.coeff,Finsupp.add_apply]] at hn
  refine ⟨hn.1,fun C hc => hn.2 C ?_⟩
  rw [q.square]
  exact fun x y => congrArg H.b (hc x y)

theorem stops (D : Sequence f) (hp : p.Prime)
    (cover : ∀ V : Variety k, CoverBelow V n) (hd : topologicalKrullDim (D.S 0).X.S < n)
    (K B : Divisor (D.S 0).X) (hk : KltPair K B) (hb : Big (D.S 0).π B)
    (r : ℕ → ℝ) {t : ℝ} (ht : Tendsto r atTop (𝓝 t))
    (he : NumEq (D.S 0).π (K+B) ((D.S 0).D+t • (D.S 0).C))
    (hn : ∀ i, Nef (D.S i).π ((D.S i).D + r i • (D.S i).C)) :
    ∀ᶠ i in atTop, ¬ D.changes i := by
  obtain ⟨T,hz⟩ := zero_vertical (f := D.j 0 ≫ f)
    (D.S 0).proj (D.S 0).normal (D.S 0).fac (D.point 0)
  let R : CutModel T.V :=
    ⟨T.Y,T.ρ,T.proj,T.normal,T.fac,Open.divisor T.i (D.S 0).D,Open.divisor T.i (D.S 0).C⟩
  let H : Fixed D T.V := ⟨R,T.j,T.baseOpen,T.baseK,T.includes,
    ⟨T.i,T.op,T.overK,T.square,T.image,rfl,rfl⟩⟩
  have hdim : topologicalKrullDim H.R.X.S < n :=
    T.i.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_lt hd
  obtain ⟨L,G,hl,hg,hnum⟩ := H.limit hk hb he
  have hv (P : Prime H.R.X) (h : ¬ (H.R.π ≫ H.g) P.val ⤳ D.z) :
      NumEq H.R.π P.divisor 0 := hz P h
  exact H.stops hp L G (cover T.V hdim _ H.R.proj H.R.fac L) hl hg
    (remove_away _ H.g H.R.normal H.R.fac hv) hv r ht hnum hn

end BCHM.Graphs.Cuts.Sequence
end
