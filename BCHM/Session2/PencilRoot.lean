module
public import BCHM.Session2.PencilExpansion
import BCHM.Session2.CutPoint
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The coefficient field and the residue of the primitive monomial on
the normalized exceptional prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

def variableOn (B : Pencil J) := B.r.pull (C.u ^ J.a / C.t ^ J.b)

theorem variable_ne (B : Pencil J) : variableOn B ≠ 0 :=
  (map_ne_zero _).mpr (div_ne_zero (pow_ne_zero _ C.divu.1) (pow_ne_zero _ C.divt.1))

structure Root (G : Cut C) (B : Pencil J) (ν : Normalization B.E Y) where
  ι : G.G.F →+* Y.F
  res : ∀ {f : X.F} {b : G.G.F}, G.reduces f b → RestrictsFunction ν.ι (B.r.pull f) (ι b)
  t : Y.F
  root : RestrictsFunction ν.ι (variableOn B) t
  nz : t ≠ 0

theorem variableOrder (hb : B.Properties) : ord B.E (variableOn B) = 0 := by
  obtain ⟨A⟩ := data B hb
  have h : variableOn B = term B 0 J.a / term B J.b 0 := by
    simp [variableOn,term,map_div₀]
  rw [h,ord,Scheme.ord_div _ (term_ne B _ _) (term_ne B _ _)]
  change ord B.E (term B 0 J.a) - ord B.E (term B J.b 0) = _
  rw [termE A,termE A]
  simp [mul_comm]

theorem rootExists (G : Cut C) (hb : B.Properties) (ν : Normalization B.E Y) :
    Nonempty (Root G B ν) := by
  have := primeDVR B.gx.1 B.E
  obtain ⟨t,ht⟩ := restrictOfReg ν (show Reg B.E.val (variableOn B) from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (variableOrder hb).ge)
  have ht' := (restrictInvOfOrdZero B.gx.1 (variable_ne B) (variableOrder hb) ht).1
  let p := ν.ι ≫ B.r.f
  have e : p (genericPoint Y.S) = C.x := by
    rw [show p = ν.ι ≫ B.r.f from rfl,Scheme.Hom.comp_apply,ν.generic,B.exceptional]
  let r : X.S.presheaf.stalk C.x →+* Y.F := atMap p _ e
  have hr : ∀ a, RestrictsFunction ν.ι (B.r.pull (value X C.x a)) (r a) := by
    intro a
    unfold r p
    rw [atMap_comp B.r.f ν.ι _ ν.generic B.exceptional,pull_at B.r B.E.val B.exceptional]
    exact restrict_at_generic ν.ι ν.generic _
  have hk : RingHom.ker G.res ≤ RingHom.ker r := by
    intro a ha
    have hv : G.reduces (value X C.x a) 0 := ⟨a,rfl,ha⟩
    apply RingHom.mem_ker.mpr
    apply restrictUnique (hr a)
    obtain ⟨b,hb',he⟩ := (Primitive.residue B.r B.exceptional hv).2.mpr rfl
    change value B.Y B.E.val b = _ at he
    rw [← he]
    have hh := restrict_at_generic ν.ι ν.generic b
    have hl : IsLocalHom (atMap ν.ι _ ν.generic) := by
      have aux (x : B.Y.S) (e : ν.ι (genericPoint Y.S) = x) :
          IsLocalHom (atMap ν.ι _ e) := by
        subst x
        exact inferInstanceAs (IsLocalHom (ν.ι.stalkMap _).hom)
      exact aux _ ν.generic
    have h0 : atMap ν.ι _ ν.generic b = 0 := by
      by_contra hn
      exact hb' ((isUnit_map_iff (atMap ν.ι _ ν.generic) b).mp (isUnit_iff_ne_zero.mpr hn))
    rwa [h0] at hh
  refine ⟨⟨G.res.liftOfSurjective G.onto ⟨r,hk⟩,?_,t,ht,ht'⟩⟩
  rintro _ _ ⟨a,rfl,rfl⟩
  rw [RingHom.liftOfSurjective_comp_apply]
  exact hr a

end BCHM.Comparison.PencilExpansion
end
