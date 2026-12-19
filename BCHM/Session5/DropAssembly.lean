module

public import BCHM.Session5.DropRaise
public import BCHM.Session5.ProperGraph
import Mathlib.Tactic.Abel

/-! Transport to the finite graph and comparison with the new problem
on the graph of the effective model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U Z W V : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {g : W.S ⟶ V.S} {β : V.S ⟶ U.S}

theorem properTransport [IsAlgClosed k] [Uncountable k] (Q : MapGraph π)
    (φ : BirationalContraction π) (R : MapGraph φ.ρ)
    (ht : Transports Q φ R) (hc : Contraction R.b) (hd : DisjointFibres R) :
    ∃ R' : MapGraph φ.ρ, Transports Q φ R' ∧ Contraction R'.b ∧ ProperOverOpen R' ∧
      topologicalKrullDim R'.Y.S = topologicalKrullDim Q.Y.S := by
  obtain ⟨R',d,j,hc',hfin,ha,hb,hj,hd'⟩ := finiteGraph R hc
  obtain ⟨Y,a,b,c,u,he,he',he'',hu⟩ := ht
  refine ⟨R',⟨Y,a,b,chainMod c d,j.trans u,he,?_,?_,?_⟩,hc',
    properFiniteGraph φ.normal R' hc' hfin (hd' hd),
    (j.trans u).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq⟩
  · change _ = (c.f ≫ d.f) ≫ R'.a.f
    rw [he',ha,Category.assoc]
  · change (c.f ≫ d.f) ≫ R'.b ≫ j.hom ≫ u.hom = _
    rw [← he'',hb]
    simp only [Category.assoc]
  · change (j.hom ≫ u.hom) ≫ Q.ρ = R'.ρ
    rw [Category.assoc,hu,hj]

theorem compareNewModel (P : LimitProblem π ζ) (a : Modification W X)
    (hw : IsNormal W.S) (hc : g ≫ β = a.f ≫ π)
    {L : Divisor W} (hl : RCartier L)
    (hle : ∀ R : Prime X, ∀ E : Prime W, a.f E.val = R.val → L E ≤ (P.K+P.B) R)
    (φ : BirationalContraction g) {M : Divisor φ.Y} (hn : NonPositive φ L M)
    {Z' : Variety k} {ζ' : Z'.S ⟶ U.S} (P' : LimitProblem (φ.ρ ≫ β) ζ')
    (he : RelLinEq (φ.ρ ≫ β) (P'.K+P'.B) M) :
    ∃ D D' E F : Divisor φ.W, (chainMod φ.a a).f ≫ π = φ.b.f ≫ φ.ρ ≫ β ∧
      PullsTo (chainMod φ.a a) (P.K+P.B) D ∧ PullsTo φ.b (P'.K+P'.B) D' ∧
      0 ≤ E ∧ 0 ≤ F ∧ (∀ G ∈ F.support, Exceptional (chainMod φ.a a) G) ∧
      RelLinEq ((chainMod φ.a a).f ≫ π) (D + F) (D' + E) := by
  let b := chainMod φ.a a
  have hcomp : b.f ≫ π = φ.b.f ≫ φ.ρ ≫ β := by
    change (φ.a.f ≫ a.f) ≫ π = _
    rw [Category.assoc,← hc,← Category.assoc,φ.overBase,Category.assoc]
  obtain ⟨D,hd,_,hD⟩ := pullbackExists P.normal φ.normalW b _ P.klt.1.2.2
  obtain ⟨D',hd',_⟩ := pullbackExists φ.normal φ.normalW φ.b _ P'.klt.1.2.2
  obtain ⟨B,hB,_,hb⟩ := pullbackExists hw φ.normalW φ.a L hl
  obtain ⟨A,hA,_⟩ := pullbackExists φ.normal φ.normalW φ.b M hn.1
  have hab : A ≤ B := by
    intro G
    obtain ⟨d,e,hd,he,hle,_⟩ := hn.2 G
    rwa [(hA G).unique he φ.normal,(hB G).unique hd hw]
  let F := (A-D) ⊔ 0
  have hle' : A ≤ D + F := by
    rw [add_comm,← sub_le_iff_le_add]
    exact le_sup_left
  refine ⟨D,D',D+F-A,F,hcomp,hd,hd',sub_nonneg.mpr hle',le_sup_right,?_,?_⟩
  · intro G hG hno
    let R : Prime X := ⟨_,hno⟩
    let E : Prime W := ⟨φ.a.f G.val,Resolution.coheight_one a P.normal _ hno⟩
    have h : A G ≤ D G := (hab G).trans ((hb E G rfl).trans_le
      ((hle R E rfl).trans_eq (hD R G rfl).symm))
    apply Finsupp.mem_support_iff.mp hG
    exact sup_eq_right.mpr (sub_nonpos.mpr h)
  · change RelLinEq (b.f ≫ π) _ _
    rw [hcomp]
    exact (upstairsRelation φ.b φ.normal φ.normalW hA hd' he.symm).congrDiff (by abel)

end BCHM.NV
end
