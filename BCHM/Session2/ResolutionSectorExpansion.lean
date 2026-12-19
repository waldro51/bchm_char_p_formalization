module

public import BCHM.Session2.ResolutionSectorWeight
import BCHM.Session2.PencilClear
import BCHM.Session2.PencilExpansion
import BCHM.Session2.ResolutionPencilCoordinate
import BCHM.Session2.LocalOrders
import BCHM.Session2.Residues
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A leading coefficient lifted on the torus has a representative
of order zero at the central ray. Subtract a lift of its residue
at the original crossing and clear the two old axis poles. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

open PencilExpansion
variable {f v : X.F} {n : ℕ}

def Away (C : Crossing D) (n : ℕ) (f : X.F) : Prop :=
  ∀ P : Prime X, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f:ℝ) + (n • C.P) P

private theorem offAxes (hb : B.Properties) (d : ℕ) (hf : f ≠ 0)
    (hl : ∀ y : B.Y.S, B.f.f y ∈ B.regular →
      Local (n • B.P) y (B.r.pull (f * J.μ^d))) : Away C n f := by
  intro P hs ha
  obtain ⟨Q,hQ⟩ := (B.r.primeOver D.dlt.1.2.1.1 P).exists
  have h₁ := chartPrime hb true Q (fun _ e => hs (Subtype.ext (hQ.symm.trans e)))
    (fun h => by cases h)
  have h₂ := chartPrime hb false Q (fun h => by cases h)
    (fun _ e => ha (Subtype.ext (hQ.symm.trans e)))
  let Z : Prime B.V := ⟨_,hb.2.1 Q⟩
  have := primeDVR B.gw.1 Z
  have hμ : ord Q (B.r.pull J.μ) = 0 := by
    rw [← pullBase,B.f.ord_pull B.gw.1 B.gx.1 Q Z rfl]
    have hr := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Z.val) (base B)).mp h₁
    have hi := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Z.val) (base B)⁻¹).mp h₂
    rw [Scheme.ord_inv] at hi
    exact le_antisymm (neg_nonneg.mp hi) hr
  have hz : J.μ ≠ 0 := (map_ne_zero _).mp (PencilReturn.mu_nonzero J)
  have ho : ord Q (B.r.pull (f * J.μ^d)) = ord P f := by
    rw [map_mul,map_pow,ord,Scheme.ord_mul ((map_ne_zero _).mpr hf)
      (pow_ne_zero _ ((map_ne_zero _).mpr hz)),Scheme.ord_pow,
      show Scheme.ord (B.r.pull J.μ) Q.val = 0 from hμ,mul_zero,add_zero]
    exact B.r.ord_pull D.dlt.1.2.1.1 B.gx.1 Q P hQ f
  have h := (hl Q.val h₁).resolve_left
    ((map_ne_zero _).mpr (mul_ne_zero hf (pow_ne_zero _ hz))) Q (specializes_refl _)
  rw [ho,Finsupp.smul_apply,B.pull.pushesTo D.dlt.1.2.1.1 B.gx.1 P Q hQ] at h
  rwa [Finsupp.smul_apply]

private theorem clearRemainder (h : Away C n f) {s : G.G.F} (hv : G.reduces v s) :
    ∃ l r : ℕ, Reg C.x ((f-v)*(C.t^l*C.u^r)) := by
  let l := (-ord D.S (f-v)).toNat
  let r := (-ord D.A (f-v)).toNat
  refine ⟨l,r,regOfLocal D.dlt.1.2.1.1 ?_⟩
  by_cases he : f-v = 0
  · exact .inl (by rw [he,zero_mul])
  have hz {M : Divisor X} (hm : C.x ∉ support M) (P : Prime X) (hp : P.val ⤳ C.x) : M P = 0 := by
    by_contra hh
    exact hm (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hh,hp.mem_closure⟩)
  refine .inr fun P hp => ?_
  have ht : (ord P C.t:ℝ) = D.S.divisor P := by
    rw [← C.divt.2,Finsupp.sub_apply,hz C.avoids.1 P hp,sub_zero]
  have hu : (ord P C.u:ℝ) = D.A.divisor P := by
    rw [← C.divu.2,Finsupp.sub_apply,hz C.avoids.2 P hp,sub_zero]
  rw [ord,Scheme.ord_mul he (mul_ne_zero (pow_ne_zero _ C.divt.1) (pow_ne_zero _ C.divu.1)),
    Scheme.ord_mul (pow_ne_zero _ C.divt.1) (pow_ne_zero _ C.divu.1),Scheme.ord_pow,Scheme.ord_pow,
    Finsupp.zero_apply,add_zero]
  unfold ord at ht hu
  push_cast
  rw [ht,hu]
  by_cases hs : D.S = P
  · subst P
    have hl : -(ord D.S (f-v):ℝ) ≤ l := by exact_mod_cast Int.self_le_toNat _
    simp [Prime.divisor,D.distinct.symm]
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp hl
  by_cases ha : D.A = P
  · subst P
    have hr : -(ord D.A (f-v):ℝ) ≤ r := by exact_mod_cast Int.self_le_toNat _
    simp [Prime.divisor,D.distinct]
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp hr
  obtain ⟨a,ha',_⟩ := hv
  have hv' : Reg C.x v := ⟨_,ha'⟩
  have hf' := h P (Ne.symm hs) (Ne.symm ha)
  rw [Finsupp.smul_apply,hz C.avoids.1 P hp,smul_zero,add_zero] at hf'
  have := primeDVR D.dlt.1.2.1.1 P
  obtain ⟨b,hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) f).mpr
    (show 0 ≤ ord P f by exact_mod_cast hf')
  obtain ⟨c,hc⟩ := Primitive.special hp hv'
  have hg := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) (f-v)).mp
    ⟨b-c,by rw [map_sub,hb,hc]⟩
  simp [Prime.divisor,hs,ha,hg]

structure Lift (G : Cut C) (J : PencilWeights C) (n : ℕ) (s : G.G.F) where
  f : X.F
  v : X.F
  l : ℕ
  r : ℕ
  c : ℕ → ℕ → G.G.F
  away : Away C n f
  residue : G.reduces v s
  expansion : Initial G J.a J.b (J.a*l+J.b*r+1) ((f-v)*(C.t^l*C.u^r)) c

theorem lift (hb : B.Properties) (T : PencilModel B G) {s : G.G.F} (hs : s ≠ 0)
    {z : B.Y.F} {t : T.U.F} (d : ℕ)
    (hf : ∀ y : B.Y.S, B.f.f y ∈ B.regular → Local (n • B.P) y z)
    (ht : RestrictsFunction T.ν.ι z t)
    (he : T.field t = ((T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g)^d * T.R.ι s) :
    Nonempty (Lift G J n s) := by
  obtain ⟨a,ha⟩ := G.onto s
  let v : X.F := algebraMap (X.S.presheaf.stalk C.x) X.S.functionField a
  have hv : G.reduces v s := ⟨a,rfl,ha⟩
  obtain ⟨b,hb',hb''⟩ := T.coefficients _ _ hv
  obtain ⟨w,hw,hw'⟩ := PencilReturn.coordinate T
  have hw0 : w ≠ 0 := by
    have hz : T.R.ζ ≠ 0 := fun e => Polynomial.X_ne_zero (T.R.trans Polynomial.X (by simp [e]))
    apply (map_ne_zero T.field).mp
    rw [hw']
    exact mul_ne_zero (inv_ne_zero ((map_ne_zero _).mpr T.relation.1)) (pow_ne_zero _ hz)
  let f := B.r.pull.symm z / J.μ^d
  have hμ : J.μ ≠ 0 := (map_ne_zero _).mp (PencilReturn.mu_nonzero J)
  have hres : RestrictsFunction T.ν.ι (B.r.pull f) b := by
    have h := restrictMul ht (Session1.restrict_inv (restrictPow hw d) (pow_ne_zero _ hw0))
    have h' : t*(w^d)⁻¹ = b := by
      apply T.field.injective
      rw [map_mul,map_inv₀,map_pow,he,hw',hb'',mul_comm _ (T.R.ι s),mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (by rw [← hw'];exact (map_ne_zero _).mpr hw0)),mul_one]
    rw [h'] at h
    rw [show B.r.pull f = z * ((B.r.pull J.μ)^d)⁻¹ by
      unfold f; rw [map_div₀,map_pow,B.r.pull.apply_symm_apply,div_eq_mul_inv]]
    exact h
  have hn : f ≠ 0 := by
    intro e
    rw [e,map_zero] at hres
    have hb0 := restrictUnique hres ⟨0,map_zero _,map_zero (T.ν.ι.stalkMap _).hom⟩
    rw [hb0,map_zero] at hb''
    exact (map_ne_zero T.R.ι).mpr hs hb''.symm
  have ho : Away C n f := offAxes hb d hn (by
    unfold f
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hμ),B.r.pull.apply_symm_apply]
    exact hf)
  obtain ⟨l,r,hr⟩ := clearRemainder ho hv
  let d' := J.a*l+J.b*r+1
  suffices ∃ c, Initial G J.a J.b d' ((f-v)*(C.t^l*C.u^r)) c by
    obtain ⟨c,hc⟩ := this
    exact ⟨⟨f,v,l,r,c,ho,hv,hc⟩⟩
  by_cases h0 : f-v = 0
  · rw [h0,zero_mul]
    exact ⟨0,d'+1,0,by omega,fun i j => ⟨⟨0,map_zero _,map_zero _⟩,fun _ => rfl⟩,by simp⟩
  have hn' : B.r.pull (f-v) ≠ 0 := (map_ne_zero _).mpr h0
  have h₀ : RestrictsFunction T.ν.ι (B.r.pull (f-v)) 0 := by
    obtain ⟨u,hu,hu'⟩ := hres
    obtain ⟨x,hx,hx'⟩ := hb'
    exact ⟨u-x,by rw [map_sub,hu,hx,map_sub],by rw [map_sub,hu',hx',sub_self]⟩
  obtain ⟨A⟩ := Primitive.data B hb
  have h₁ := (restrictZeroIff B.gx.1 T.ν hn').mp h₀
  refine PencilExpansion.expand B hb G hr d' ?_
  rw [map_mul,map_mul,map_pow,map_pow]
  change (d':ℤ) ≤ ord B.E (B.r.pull (f-v) * Primitive.term B l r)
  rw [ord,Scheme.ord_mul hn' (Primitive.term_ne B l r),
    show Scheme.ord (Primitive.term B l r) B.E.val = _ from Primitive.termE A l r]
  unfold d'
  unfold ord at h₁
  omega

end BCHM.Comparison.Sector
end
