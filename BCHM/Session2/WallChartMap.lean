module

public import BCHM.Session2.WallPolynomial
public import BCHM.Session2.WallPower
public import BCHM.Session2.WallProjection
import BCHM.Session2.WallPolar
import BCHM.Session2.LocalOrders
import BCHM.Session2.Lattice
import BCHM.Session2.Residues
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor

/-! Realizing the normalized interior leading map on the affine chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
variable {k : Type u} [Field k] {X W Y Z S : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}
  {B : View R o Z}

theorem function (B : View R o Z) (T : Joint C R p o) {f : X.F} (h : Regular T f) :
    ∃ a : Γ(Z.S,⊤), Z.S.germToFunctionField ⊤ a = B.move D f := by
  apply exists_germToFunctionField_eq_of_forall_mem_range
  intro z
  apply regOfLocal B.normal
  refine .inr fun Q _ => ?_
  rw [Finsupp.zero_apply,add_zero]
  apply Int.cast_nonneg
  by_cases he : B.E = Q
  · rw [← he,B.leftValue T.start]
    exact h.2.1
  by_cases hn : B.N = Q
  · rw [← hn,B.rightValue T.start]
    exact h.2.2
  obtain ⟨P,hs,ha,hv⟩ := B.oldValue T.start Q he hn
  rw [hv]
  exact h.1 P hs ha

theorem reduceOld (G : Cut C) (hg : G.Valid) (a : Γ(W.S,⊤)) :
    G.reduces (D.f.pull (W.S.germToFunctionField ⊤ a))
      (G.G.S.germToFunctionField ⊤ (G.π.appTop a)) := by
  obtain ⟨_,_,_,_,_,_,U,V,_,_,⟨E,μ,hμ,_,_,_,_,_,hres⟩,_⟩ := hg
  let x := X.S.presheaf.germ ⊤ C.x trivial (D.f.f.appTop a)
  have hx : G.reduces (D.f.pull (W.S.germToFunctionField ⊤ a)) (G.res x) :=
    ⟨x,by rw [fieldTop];exact X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _,rfl⟩
  obtain ⟨c,hc,hl⟩ := hres _ _ hx
  rw [fieldTop] at hc
  rw [restrictUnique hc (restrictTop U.ν.ι (D.f.f.appTop a))] at hl
  let v := U.U.S.germToFunctionField ⊤ (U.ν.ι.appTop (D.f.f.appTop a))
  have hv : U.field v = U.T.S.germToFunctionField ⊤ (U.π.appTop a) := by
    apply U.s.pull.injective
    rw [Side.field,RingEquiv.trans_apply,RingEquiv.apply_symm_apply]
    unfold v
    rw [fieldTop,fieldTop]
    have h := congrArg Scheme.Hom.appTop U.comm
    simp only [Scheme.Hom.comp_appTop] at h
    exact congrArg (fun f : Γ(W.S,⊤) ⟶ Γ(U.V.S,⊤) =>
      U.V.S.germToFunctionField ⊤ (f a)) h
  rw [hv] at hl
  rw [← hμ,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
  rw [← restrictUnique hl (restrictTop μ.ι (U.π.appTop a))]
  exact hx

namespace Coordinates
variable (L : Coordinates G T ν)

theorem upperView [IsAlgClosed k] (hc : Retained C) (hg : G.Valid) (A : Polar B C)
    {n : ℤ} {f : X.F} (hf : B.move D f ∈ Sections (n • A.P)) :
    L.Within n (p.pull f) := by
  by_cases hz : f = 0
  · rw [hz,map_zero]
    exact L.withinZero ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
  have he := sectionAtPrime hf ((map_ne_zero _).mpr hz) B.E
  have hn := sectionAtPrime hf ((map_ne_zero _).mpr hz) B.N
  rw [B.leftValue T.start,Finsupp.smul_apply,(A.avoids T.start).1,smul_zero,add_zero] at he
  rw [B.rightValue T.start,Finsupp.smul_apply,(A.avoids T.start).2.2.1,smul_zero,add_zero] at hn
  refine L.upper hc hg n f (fun P hs ha => ?_) (by exact_mod_cast he) (by exact_mod_cast hn)
  obtain ⟨Q,hE,hN,hv⟩ := B.oldPrime T.start P hs ha
  have h := sectionAtPrime hf ((map_ne_zero _).mpr hz) Q
  rw [hv,Finsupp.smul_apply,(A.old T.start hE hN hs ha hv).1] at h
  exact h

theorem toView [IsAlgClosed k] (hc : Retained C) (hg : G.Valid) (A : Polar B C)
    (j : S.S ⟶ L.U.T.S) [IsOpenImmersion j] [IsDominant j] (hj : ∀ y, j y ∈ L.U.U₀) :
    ∃ π : S.S ⟶ Z.S, π (genericPoint S.S) = B.E.val ∧
      ∀ (f : X.F) (s : Y.F), RestrictsFunction ν.ι (p.pull f) s →
        RestrictsFunction π (B.move D f) (dominantFunctionFieldMap j (L.e s)) := by
  let e := p.pull.symm.trans (B.move D)
  have he (f : R.Y.F) : ord B.E (e f) = ord (R.E o.castSucc) f := by
    rw [show e f = B.move D (p.pull.symm f) from rfl,B.leftValue T.start,p.pull.apply_symm_apply]
  let η := genericPoint Y.S
  have hl : ∃ φ : Z.S.presheaf.stalk B.E.val →+* R.Y.S.presheaf.stalk (ν.ι η),
      Function.Surjective φ ∧ ∀ v, e (algebraMap _ R.Y.S.functionField (φ v)) =
        algebraMap _ Z.S.functionField v := by
    dsimp [η]
    rw [ν.generic]
    exact transformStalk T.start.normal B.normal _ _ _ he
  obtain ⟨φ,hφ,hv⟩ := hl
  let ρ := (dominantFunctionFieldMap j).comp (L.e.toRingHom.comp ((ν.ι.stalkMap η).hom.comp φ))
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  have : IsLocalHom ρ := by unfold ρ; infer_instance
  have := B.affine
  obtain ⟨π,hπ,hσ,_⟩ := WallChart.realize (Z := S) B.E.val ρ (fun u z => by
    let x := Z.S.presheaf.germ ⊤ B.E.val trivial u
    let f := p.pull.symm (algebraMap _ R.Y.S.functionField (φ x))
    have heq : B.move D f = _ := hv x
    have h : B.move D f ∈ Sections ((0:ℤ) • A.P) := by
      rw [heq,zero_smul]
      intro y
      apply Lattice.localOfReg
      rw [show algebraMap _ Z.S.functionField x = _ from
        Z.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) u]
      exact ⟨_,Z.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) u⟩
    obtain ⟨s,hs,hb⟩ := L.upperView hc hg A h
    have hr : RestrictsFunction ν.ι (p.pull f) (ν.ι.stalkMap η (φ x)) :=
      ⟨φ x,(p.pull.apply_symm_apply _).symm,rfl⟩
    rw [restrictUnique hs hr,zero_smul] at hb
    obtain ⟨v,hv⟩ := regOfLocal L.U.normal (hb (j z) (hj z))
    change Reg z (dominantFunctionFieldMap j (L.e (ν.ι.stalkMap η (φ x))))
    rw [← hv,dominantFunctionFieldMap_algebraMap j z]
    exact ⟨_,rfl⟩)
  refine ⟨π,hπ,fun f s h => ?_⟩
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨v,rfl⟩ := hφ x
  have hv' := hv v
  rw [hx,show e (p.pull f) = B.move D f by simp [e]] at hv'
  rw [hv']
  exact hσ v

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
