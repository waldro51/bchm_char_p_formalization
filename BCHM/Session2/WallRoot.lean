module

public import BCHM.Session2.WallMonomial
import BCHM.Session2.CutPoint
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.Primitive
import BCHM.Session2.PencilTranscendence
import BCHM.Session1.FrameRelations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The coefficient field and transverse coordinate on the normalization
of a labeled interior prime. The next label gives a zero of the transverse
coordinate, which proves transcendence over the residue field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}

def variableOn (T : Joint C R p o) := p.pull (C.u ^ (F.v o.castSucc).1 / C.t ^ (F.v o.castSucc).2)

theorem variable_ne (T : Joint C R p o) : variableOn T ≠ 0 :=
  (map_ne_zero _).mpr (div_ne_zero (pow_ne_zero _ C.divu.1) (pow_ne_zero _ C.divt.1))

structure Root (G : Cut C) (T : Joint C R p o) (ν : Normalization (R.E o.castSucc) Y) where
  ι : G.G.F →+* Y.F
  res : ∀ {f : X.F} {b : G.G.F}, G.reduces f b → RestrictsFunction ν.ι (p.pull f) (ι b)
  t : Y.F
  root : RestrictsFunction ν.ι (variableOn T) t
  nz : t ≠ 0

theorem variableOrder (T : Joint C R p o) : ord (R.E o.castSucc) (variableOn T) = 0 := by
  have h : variableOn T = mon C p 0 (F.v o.castSucc).1 / mon C p (F.v o.castSucc).2 0 := by
    simp [variableOn,mon,map_div₀]
  rw [h,ord,Scheme.ord_div _ (mon_ne C p _ _) (mon_ne C p _ _)]
  change ord (R.E o.castSucc) (mon C p 0 (F.v o.castSucc).1) - ord (R.E o.castSucc) (mon C p (F.v o.castSucc).2 0) = _
  rw [ofLabel T.start,ofLabel T.start]
  simp [mul_comm]

theorem rootExists (G : Cut C) (T : Joint C R p o) (ν : Normalization (R.E o.castSucc) Y) :
    Nonempty (Root G T ν) := by
  have := primeDVR T.start.normal (R.E o.castSucc)
  obtain ⟨t,ht⟩ := restrictOfReg ν (show Reg (R.E o.castSucc).val (variableOn T) from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (variableOrder T).ge)
  have ht' := (restrictInvOfOrdZero T.start.normal (variable_ne T) (variableOrder T) ht).1
  let q := ν.ι ≫ p.f
  have e : q (genericPoint Y.S) = C.x := by
    rw [show q = ν.ι ≫ p.f from rfl,Scheme.Hom.comp_apply,ν.generic,T.exc]
  let ρ : X.S.presheaf.stalk C.x →+* Y.F := atMap q _ e
  have hr : ∀ a, RestrictsFunction ν.ι (p.pull (value X C.x a)) (ρ a) := by
    intro a
    unfold ρ q
    rw [atMap_comp p.f ν.ι _ ν.generic T.exc,pull_at p (R.E o.castSucc).val T.exc]
    exact restrict_at_generic ν.ι ν.generic _
  have hk : RingHom.ker G.res ≤ RingHom.ker ρ := by
    intro a ha
    have hv : G.reduces (value X C.x a) 0 := ⟨a,rfl,ha⟩
    apply RingHom.mem_ker.mpr
    apply restrictUnique (hr a)
    obtain ⟨b,hb',he⟩ := (Primitive.residue p T.exc hv).2.mpr rfl
    change value R.Y (R.E o.castSucc).val b = _ at he
    rw [← he]
    have hh := restrict_at_generic ν.ι ν.generic b
    have hl : IsLocalHom (atMap ν.ι _ ν.generic) := by
      have aux (x : R.Y.S) (e : ν.ι (genericPoint Y.S) = x) :
          IsLocalHom (atMap ν.ι _ e) := by
        subst x
        exact inferInstanceAs (IsLocalHom (ν.ι.stalkMap _).hom)
      exact aux _ ν.generic
    have h0 : atMap ν.ι _ ν.generic b = 0 := by
      by_contra hn
      exact hb' ((isUnit_map_iff (atMap ν.ι _ ν.generic) b).mp (isUnit_iff_ne_zero.mpr hn))
    rwa [h0] at hh
  refine ⟨⟨G.res.liftOfSurjective G.onto ⟨ρ,hk⟩,?_,t,ht,ht'⟩⟩
  rintro _ _ ⟨a,rfl,rfl⟩
  rw [RingHom.liftOfSurjective_comp_apply]
  exact hr a



theorem variableNext (T : Joint C R p o) : ord (R.E o.succ) (variableOn T) = 1 := by
  have h : variableOn T = mon C p 0 (F.v o.castSucc).1 / mon C p (F.v o.castSucc).2 0 := by
    simp [variableOn,mon,map_div₀]
  rw [h,ord,Scheme.ord_div _ (mon_ne C p _ _) (mon_ne C p _ _)]
  change ord (R.E o.succ) (mon C p 0 (F.v o.castSucc).1) -
    ord (R.E o.succ) (mon C p (F.v o.castSucc).2 0) = _
  rw [ofLabel T.start,ofLabel T.start]
  simpa [mul_comm,det] using F.regular o

theorem variableVan (T : Joint C R p o) : variableOn T ∈ van T.y := by
  have h : variableOn T = mon C p 0 (F.v o.castSucc).1 / mon C p (F.v o.castSucc).2 0 := by
    simp [variableOn,mon,map_div₀]
  refine vanOfPrime T.start.normal T.right ?_
    ((atPrime T.start.normal (variable_ne T)).mpr (variableNext T).ge)
  apply regOfLocal T.start.normal
  refine .inr fun P hp => ?_
  rw [Finsupp.zero_apply,add_zero]
  apply Int.cast_nonneg
  by_cases he : R.E o.castSucc = P
  · subst P;exact (variableOrder T).ge
  by_cases hn : R.E o.succ = P
  · subst P;rw [variableNext];exact zero_le_one
  rw [h,ord,Scheme.ord_div _ (mon_ne C p _ _) (mon_ne C p _ _)]
  change 0 ≤ ord P (mon C p 0 (F.v o.castSucc).1) - ord P (mon C p (F.v o.castSucc).2 0)
  rw [T.ofOther _ hp he hn,T.ofOther _ hp he hn,sub_self]

theorem Root.trans (L : Root G T ν) (P : Polynomial G.G.F) (hp : P.eval₂ L.ι L.t = 0) :
    P = 0 := by
  by_contra hp'
  have hn' : ∃ n, P.coeff n ≠ 0 := ⟨P.natDegree,Polynomial.leadingCoeff_ne_zero.mpr hp'⟩
  let n := Nat.find hn'
  have hne : P.coeff n ≠ 0 := Nat.find_spec hn'
  have hle : n ≤ P.natDegree := Nat.find_min' hn' (Polynomial.leadingCoeff_ne_zero.mpr hp')
  choose v hv using fun i => G.onto (P.coeff i)
  let w (i : ℕ) := algebraMap (X.S.presheaf.stalk C.x) X.S.functionField (v i)
  have h (i : ℕ) : G.reduces (w i) (P.coeff i) := ⟨v i,rfl,hv i⟩
  let q (i : Fin (P.natDegree+1)) := p.pull (w i.val) * (variableOn T^i.val / variableOn T^n)
  let j : Fin (P.natDegree+1) := ⟨n,by omega⟩
  have he : q j = p.pull (w n) := by simp [q,j,div_self (pow_ne_zero _ (variable_ne T))]
  have hr := Primitive.residue p T.base (h n)
  have hq (i : Fin (P.natDegree+1)) (hi : i ≠ j) :
      q i ∈ van T.y ⊔ van (R.E o.castSucc).val := by
    have hn : i.val ≠ n := fun e => hi (Fin.ext e)
    by_cases hz : P.coeff i.val = 0
    · apply (le_sup_right : van (R.E o.castSucc).val ≤ van T.y ⊔ van (R.E o.castSucc).val)
      by_cases hw : p.pull (w i.val) = 0
      · simp [q,hw]
      have h₁ := (atPrime T.start.normal hw).mp
        ((Primitive.residue p T.exc (h i.val)).2.mpr hz)
      exact (atPrime T.start.normal (mul_ne_zero hw
        (div_ne_zero (pow_ne_zero _ (variable_ne T)) (pow_ne_zero _ (variable_ne T))))).mpr (by
          rw [ord,Scheme.ord_mul hw (div_ne_zero (pow_ne_zero _ (variable_ne T))
            (pow_ne_zero _ (variable_ne T))),Scheme.ord_div _ (pow_ne_zero _ (variable_ne T))
            (pow_ne_zero _ (variable_ne T)),Scheme.ord_pow,Scheme.ord_pow]
          have h₀ := variableOrder T
          unfold ord at h₀ h₁
          simpa only [h₀,mul_zero,sub_zero,add_zero] using h₁)
    have hlt : n < i.val := lt_of_le_of_ne (Nat.find_min' hn' hz) (Ne.symm hn)
    apply (le_sup_left : van T.y ≤ van T.y ⊔ van (R.E o.castSucc).val)
    have hreg := (Primitive.residue p T.base (h i.val)).1
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hlt
    have hdiv : variableOn T^i.val / variableOn T^n = variableOn T^l * variableOn T := by
      rw [hl,show n+1+l = l+1+n by omega,pow_add,mul_div_cancel_right₀
        _ (pow_ne_zero _ (variable_ne T)),pow_succ]
    dsimp [q]
    rw [hdiv,← mul_assoc]
    have hg : Reg T.y (p.pull (w i.val) * variableOn T^l) :=
      (InitialForm.germs T.y).mul_mem hreg (pow_mem (show variableOn T ∈ InitialForm.germs T.y
        from regular (variableVan T)) _)
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb,hv⟩ := variableVan T
    exact ⟨a*b,(IsLocalRing.maximalIdeal _).mul_mem_left a hb,((value _ _).map_mul a b).trans (congrArg₂ (· * ·) ha hv)⟩
  obtain ⟨hn,ho⟩ := uniqueMinimum T.start.normal T.left q j
    (by rw [he];exact hr.1) (by rw [he,hr.2];exact hne) hq
  have hs : RestrictsFunction ν.ι (∑ i, q i)
      (∑ i : Fin (P.natDegree+1), L.ι (P.coeff i.val) * (L.t^i.val / L.t^n)) := by
    apply PencilExpansion.restrictSum
    intro i
    unfold q
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact restrictMul (L.res (h i.val)) (restrictMul (restrictPow L.root _)
      (Session1.restrict_inv (restrictPow L.root _) (pow_ne_zero _ L.nz)))
  simp only [← mul_div_assoc,← Finset.sum_div] at hs
  rw [Polynomial.eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hp
  rw [show (∑ i : Fin (P.natDegree+1), L.ι (P.coeff i.val) * L.t^i.val) = 0 from hp,zero_div] at hs
  have hbad := (restrictZeroIff T.start.normal ν hn).mp hs
  omega

end BCHM.Comparison.WallChart.Joint
end
