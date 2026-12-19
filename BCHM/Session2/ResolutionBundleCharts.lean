module

public import BCHM.Session2.ResolutionBundleParameter
public import BCHM.Session2.ResolutionBundlePre
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A pair of dominating sections picks out the two affine-line
charts. The auxiliary projective coordinate has integral d-th power
and its nonvanishing cannot contribute a third chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}

def stalk (x : T.S) : Subring T.F :=
  (algebraMap (T.S.presheaf.stalk x) T.S.functionField).range

theorem reg_pull (π : T.S ⟶ S.S) (ι : S.F →+* T.F)
    (hι : ∀ f, RestrictsFunction π f (ι f)) (x : T.S) {f : S.F} (hf : Reg (π x) f) :
    Reg x (ι f) := by
  obtain ⟨t,rfl⟩ := hf
  exact ⟨π.stalkMap x t,restrictUnique (Session1.restrict_germ _ x t) (hι _)⟩

theorem reg_of_ord (hS : IsNormal S.S) {U : S.S.Opens} {x : S.S} (hx : x ∈ U) (f : S.F)
    (hf : ∀ P : Prime S, P.val ∈ U → 0 ≤ (ord P f : ℝ)) : Reg x f :=
  Session3.ChartDivisor.germ_of_order_nonneg hS hx f fun P h => by exact_mod_cast hf P h

namespace Frame
variable (F : Frame N d)

def w (σ : Bool) (i : F.I) : S.F := if σ then F.t i / F.s i else F.s i / F.t i

theorem w_ne (σ : Bool) (i : F.I) : F.w σ i ≠ 0 := by
  cases σ <;> simp [w,F.ns,F.nt]

theorem w_order (σ : Bool) (i : F.I) (P : Prime S) (hp : P.val ∈ F.U i) :
    (ord P (F.w σ i) : ℝ) = -(sign σ : ℝ) * d * N P := by
  have h₁ := F.gs i P hp
  have h₂ := F.gt i P hp
  unfold ord at h₁ h₂ ⊢
  cases σ <;> simp [w,sign,Scheme.ord_div _ (F.ns i) (F.nt i),
    Scheme.ord_div _ (F.nt i) (F.ns i)] <;> linarith

namespace Model
variable {F} (M : F.Model)

def c (i : F.Label) : M.T.F := F.coord M.ι M.ζ i
theorem c_ne (i : F.Label) : M.c i ≠ 0 := F.nonzero _ M.param.ne i

theorem switch {x : M.T.S} {i j : F.Label} (h : x ∈ M.W i)
    (hr : Reg x (M.c i / M.c j)) : x ∈ M.W j := by
  apply (M.chart j x).mpr
  intro l
  have hh := (stalk x).mul_mem ((M.chart _ _).mp h l) hr
  change Reg x ((M.c l / M.c i) * (M.c i / M.c j)) at hh
  rwa [div_mul_div_cancel₀ (M.c_ne i)] at hh

theorem comparison (hn : IsNormal S.S) {x : M.T.S} {i : F.I} (hx : M.π x ∈ F.U i)
    (σ : Bool) (j : F.I) :
    Reg x (M.c (some (σ,j)) / M.c (some (σ,i))) := by
  cases σ
  · change Reg x ((M.ι (F.t j) * M.ζ^d)/(M.ι (F.t i) * M.ζ^d))
    rw [mul_div_mul_right _ _ (pow_ne_zero _ M.param.ne),← map_div₀]
    apply reg_pull M.π M.ι M.pull
    apply reg_of_ord hn hx
    intro P hp
    have h := F.ht j P
    have h' := F.gt i P hp
    unfold ord at h h' ⊢
    rw [Scheme.ord_div _ (F.nt j) (F.nt i),Int.cast_sub]
    linarith
  · change Reg x (M.ι (F.s j) / M.ι (F.s i))
    rw [← map_div₀]
    apply reg_pull M.π M.ι M.pull
    apply reg_of_ord hn hx
    intro P hp
    have h := F.hs j P
    have h' := F.gs i P hp
    unfold ord at h h' ⊢
    rw [Scheme.ord_div _ (F.ns j) (F.ns i),Int.cast_sub]
    linarith

private theorem aux_ratio (hn : IsNormal S.S) {x : M.T.S} {i : F.I} (hx : M.π x ∈ F.U i) :
    Reg x (M.c none ^ d /
      (M.c (some (true,i)) ^ (d-1) * M.c (some (false,i)))) := by
  have h : Reg (M.π x) (F.u^d / (F.s i ^ (d-1) * F.t i)) := by
    apply reg_of_ord hn hx
    intro P hp
    have h₁ := F.gs i P hp
    have h₂ := F.gt i P hp
    have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (F.hu P)
    unfold ord at h₁ h₂ h₃ ⊢
    rw [Scheme.ord_div _ (pow_ne_zero _ F.nu) (mul_ne_zero (pow_ne_zero _ (F.ns i)) (F.nt i)),
      Scheme.ord_mul (pow_ne_zero _ (F.ns i)) (F.nt i),Scheme.ord_pow,Scheme.ord_pow]
    push_cast [Nat.cast_sub (show 1 ≤ d from F.pos)]
    rw [show (S.S.ord (F.s i) P.val : ℝ) = -F.H P by linarith]
    linarith
  have h' := reg_pull M.π M.ι M.pull x h
  change Reg x ((M.ι F.u * M.ζ)^d /
    (M.ι (F.s i)^(d-1) * (M.ι (F.t i) * M.ζ^d)))
  rw [mul_pow,← mul_assoc,mul_div_mul_right _ _ (pow_ne_zero _ M.param.ne),
    ← map_pow,← map_pow,← map_mul,← map_div₀]
  exact h'

def U (σ : Bool) := ⨆ i : F.I, M.W (some (σ,i))
def z (σ : Bool) := M.ζ ^ sign σ
def r (σ : Bool) (i : F.I) := M.ι (F.w σ i) * M.z σ ^ d

theorem r_ne (σ : Bool) (i : F.I) : M.r σ i ≠ 0 :=
  mul_ne_zero ((map_ne_zero M.ι).mpr (F.w_ne σ i))
    (pow_ne_zero _ (zpow_ne_zero _ M.param.ne))

theorem r_coord (σ : Bool) (i : F.I) :
    M.r σ i = M.c (some (!σ,i)) / M.c (some (σ,i)) := by
  cases σ <;> simp [r,z,c,w,coord,sign,map_div₀,div_eq_mul_inv,inv_pow] <;> ring

theorem r_inv (σ : Bool) (i : F.I) : M.r (!σ) i = (M.r σ i)⁻¹ := by
  rw [r_coord,r_coord,Bool.not_not,inv_div]

theorem local_chart (hn : IsNormal S.S) {x : M.T.S} {i : F.I} (hx : M.π x ∈ F.U i)
    (σ : Bool) : x ∈ M.U σ ↔ x ∈ M.W (some (σ,i)) := by
  refine ⟨fun h => ?_,fun h => Opens.mem_iSup.mpr ⟨i,h⟩⟩
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp h
  exact M.switch hj (M.comparison hn hx σ j)

theorem covered (hn : IsNormal S.S) (x : M.T.S) (σ : Bool) :
    x ∈ M.U σ ∨ x ∈ M.U (!σ) := by
  suffices h : x ∈ M.U true ∨ x ∈ M.U false by cases σ;exact h.symm;exact h
  obtain ⟨j,hj⟩ := M.cover x
  rcases j with _|⟨b,j⟩
  · obtain ⟨i,hi⟩ := F.cover (M.π x)
    right
    apply (M.local_chart hn hi false).mpr
    apply M.switch hj
    have hh := (stalk x).mul_mem (M.aux_ratio hn hi)
      ((stalk x).pow_mem ((M.chart none x).mp hj (some (true,i))) (d-1))
    let a := M.c (some (true,i))
    let b := M.c (some (false,i))
    let u := M.c none
    have ha : a ≠ 0 := M.c_ne _
    have hb : b ≠ 0 := M.c_ne _
    have hu : u ≠ 0 := M.c_ne _
    change Reg x (u^d / (a^(d-1)*b) * (a/u)^(d-1)) at hh
    have e : u^d = u^(d-1)*u := by rw [← pow_succ,Nat.sub_add_cancel F.pos]
    rwa [show u^d / (a^(d-1)*b) * (a/u)^(d-1) = u / b by
      rw [e,div_pow];field_simp] at hh
  cases b
  · exact .inr (Opens.mem_iSup.mpr ⟨j,hj⟩)
  exact .inl (Opens.mem_iSup.mpr ⟨j,hj⟩)

theorem locus (hn : IsNormal S.S) {x : M.T.S} {i : F.I} (hx : M.π x ∈ F.U i)
    (σ : Bool) : x ∈ M.U σ ↔ Reg x (M.r σ i) := by
  rw [r_coord]
  constructor
  · intro h
    exact (M.chart _ _).mp ((M.local_chart hn hx σ).mp h) _
  intro h
  rcases M.covered hn x σ with h'|h'
  · exact h'
  exact (M.local_chart hn hx σ).mpr (M.switch ((M.local_chart hn hx (!σ)).mp h') h)

theorem affine_chart (hn : IsNormal S.S) (σ : Bool) (V : S.S.affineOpens) :
    IsAffineOpen (M.U σ ⊓ M.π ⁻¹ᵁ V.val) := by
  have : IsAffineHom ((M.U σ).ι ≫ M.π) := by
    refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ?_
    obtain ⟨i,hi⟩ := F.cover x
    obtain ⟨A,hA,hx,hAi⟩ := exists_isAffineOpen_mem_and_subset hi
    refine ⟨A,hx,hA,(M.U σ).ι.isAffineOpen_iff_of_isOpenImmersion.mp ?_⟩
    rw [Scheme.Hom.comp_preimage,Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    have he : M.U σ ⊓ M.π ⁻¹ᵁ A = M.W (some (σ,i)) ⊓ M.π ⁻¹ᵁ A := by
      ext y
      exact ⟨fun h => ⟨(M.local_chart hn (hAi h.2) σ).mp h.1,h.2⟩,
        fun h => ⟨(M.local_chart hn (hAi h.2) σ).mpr h.1,h.2⟩⟩
    rw [he]
    exact M.affine _ ⟨A,hA⟩
  exact Session3.affine_inter_chart this V

end Model
end Frame

end BCHM.Comparison.BundleModel
end
