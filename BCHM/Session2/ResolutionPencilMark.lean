module

public import BCHM.Session2.ResolutionPencilGeo
import BCHM.Session2.FiniteCover
import BCHM.Session1.FrameRelations
import BCHM.Session1.Linear
import BCHM.Session4.ExDimension
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A comparison of all asymptotic orders determines the marking on the
base. A function regular near the image cannot acquire a pole: its
powers multiply any fixed nonzero restricted section. We use the graph
coordinate to test equality of the two markings. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilRoots
open Session1 Session4
variable {k : Type u} [Field k] {X W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
variable {G : Cut C} {B : Pencil J} {T : PencilModel B G}

private theorem regularScalar (f : B.V.F) (V : B.V.S.affineOpens)
    (h : ∀ x ∈ V.1, Reg x f) (n : ℕ) :
    IsSection B.P (B.f.f ⁻¹ᵁ V.1) 0 (B.f.pull f ^ n) := by
  refine .inr fun P hp => ?_
  simp only [Nat.cast_zero, zero_mul, Int.floor_zero, add_zero]
  obtain ⟨u,hu⟩ := h _ hp
  have := primeDVR B.gx.1 P
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
  exact ⟨B.f.f.stalkMap P.val u ^ n,by rw [map_pow,B.f.pull_stalk,hu]⟩

private theorem noPole (ht : T.Compares) {f : B.V.F} {s : T.U.F}
    (hf : RestrictsFunction T.ν.ι (B.f.pull f) s) (hs : s ≠ 0)
    (P : Prime T.R.T) (V : B.V.S.affineOpens) (hv : T.π P.val ∈ V.1)
    (hr : ∀ x ∈ V.1, Reg x f) : 0 ≤ ord P (T.field s) := by
  have hq := Session1.ampleReal T.ample
  obtain ⟨d,hd⟩ := (pullbackCoeffUnique T.R.normal T.R.normal (.identity _) P _ hq).exists
  have h := ht _ T.R.normal (.identity _) P V hv d hd 1 one_pos
  obtain ⟨m,g,t,hm,hg,ht',ht0⟩ : ∃ (m : ℕ) (g : B.Y.F) (t : T.U.F),
      0 < m ∧ IsSection B.P (B.f.f ⁻¹ᵁ V.1) m g ∧ RestrictsFunction T.ν.ι g t ∧ t ≠ 0 := by
    by_contra hn
    have hle : -d+1 ≤ -d := h.2 (by
      rintro _ ⟨m,g,t,hm,_,hg,ht',ht0,_⟩
      exact False.elim (hn ⟨m,g,t,hm,hg,ht',ht0⟩))
    linarith
  by_contra! hn
  have hn' : (ord P (T.field s) : ℝ) ≤ -1 := by exact_mod_cast (show ord P (T.field s) ≤ -1 by omega)
  obtain ⟨n,hn''⟩ := exists_nat_gt ((ord P (T.field t) : ℝ)+d*m)
  have hg' : IsSection B.P (B.f.f ⁻¹ᵁ V.1) m ((B.f.pull f)^n*g) := by
    simpa only [zero_add] using sectionMul B.P _ _ _ _ _ (regularScalar f V hr n) hg
  have hle : -d ≤ (ord P (T.field (s^n*t)) : ℝ) / m :=
    h.1 ⟨m,_,_,hm,one_dvd _,hg',restrictMul (restrictPow hf n) ht',
      mul_ne_zero (pow_ne_zero _ hs) ht0,rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m),map_mul,map_pow,ord,
    Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr hs)) ((map_ne_zero _).mpr ht0),
    Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hle
  have hh := mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) n)
  unfold ord at hh hn''
  linarith

theorem regular (ht : T.Compares) {f : B.V.F} {s : T.U.F}
    (hf : RestrictsFunction T.ν.ι (B.f.pull f) s) (hs : s ≠ 0)
    {x : T.R.T.S} (hr : Reg (T.π x) f) : Reg x (T.field s) := by
  obtain ⟨V,hV,hx,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show T.π x ∈ (⟨_,FiniteCover.regOpen f⟩ : B.V.S.Opens) from hr)
  have : Nonempty (T.π ⁻¹ᵁ V) := ⟨⟨x,hx⟩⟩
  obtain ⟨u,hu,_⟩ := regularInCodimensionOne T.R.normal (T.π ⁻¹ᵁ V) (T.field s)
    (fun P hp => noPole ht hf hs P ⟨V,hV⟩ hp (fun _ h => hle h))
  exact ⟨_,(T.R.T.S.algebraMap_germ_eq_germToFunctionField
    (show x ∈ T.π ⁻¹ᵁ V from hx) u).trans hu⟩

/-- Regularity on the base pulled back using the marked field map. -/
def ScalarRegular (T : PencilModel B G) : Prop :=
  ∀ {f : B.V.F} {s : T.U.F}, RestrictsFunction T.ν.ι (B.f.pull f) s → s ≠ 0 →
    ∀ {x : T.R.T.S}, Reg (T.π x) f → Reg x (T.field s)

/-- The degree zero part of the upper bound already forces scalar regularity. -/
theorem regularOfUpper
    (hu : ∀ (V : B.V.S.affineOpens) (f : B.Y.F) (s : T.U.F),
      IsSection B.P (B.f.f ⁻¹ᵁ V.1) 0 f → RestrictsFunction T.ν.ι f s →
      IsSection T.H (T.π ⁻¹ᵁ V.1) 0 (T.field s)) : ScalarRegular T := by
  intro f s hf hs x hr
  obtain ⟨V,hV,hx,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show T.π x ∈ (⟨_,FiniteCover.regOpen f⟩ : B.V.S.Opens) from hr)
  have : Nonempty (T.π ⁻¹ᵁ V) := ⟨⟨x,hx⟩⟩
  have hsec : IsSection B.P (B.f.f ⁻¹ᵁ V) 0 (B.f.pull f) := by
    simpa only [pow_one] using regularScalar (B := B) f ⟨V,hV⟩ (fun _ h => hle h) 1
  have hh := (hu ⟨V,hV⟩ _ s hsec hf).resolve_left ((map_ne_zero _).mpr hs)
  obtain ⟨u,hu',_⟩ := regularInCodimensionOne T.R.normal (T.π ⁻¹ᵁ V) (T.field s)
    (fun P hp => by simpa only [Nat.cast_zero,zero_mul,Int.floor_zero,add_zero] using hh P hp)
  exact ⟨_,(T.R.T.S.algebraMap_germ_eq_germToFunctionField
    (show x ∈ T.π ⁻¹ᵁ V from hx) u).trans hu'⟩

private theorem coordinate (T : PencilModel B G) :
    ∃ t, RestrictsFunction T.ν.ι (B.r.pull J.μ) t ∧
      T.field t = (T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g := by
  obtain ⟨a,ha,ha'⟩ := T.primitive
  obtain ⟨b,hb,hb'⟩ := T.coefficients _ _ T.resz
  have hb0 : b ≠ 0 := fun he => T.relation.1 ((map_eq_zero _).mp
    (by rw [← hb',he,map_zero]))
  refine ⟨b⁻¹ * a ^ J.g,?_,?_⟩
  · have h := restrictMul (restrict_inv hb hb0) (restrictPow ha J.g)
    have hμ : J.z⁻¹ * (C.u ^ J.a / C.t ^ J.b) ^ J.g = J.μ := by
      rw [div_pow,← pow_mul,← pow_mul,
        show J.a * J.g = J.l from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        show J.b * J.g = J.m from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
        ← mul_div_assoc]
      rfl
    rw [← hμ,map_mul,map_inv₀,map_pow]
    exact h
  · rw [map_mul,map_inv₀,map_pow,ha',hb']


private theorem nonzeroMark (ht : ScalarRegular T) {f : B.V.F} {s : T.U.F} {b : T.R.T.F}
    (hf : RestrictsFunction T.ν.ι (B.f.pull f) s) (hs : s ≠ 0)
    (hb : RestrictsFunction T.π f b) : T.field s = b := by
  let u : Polynomial G.G.F := Polynomial.C T.z⁻¹ * Polynomial.X ^ J.g
  have hu : 0 < u.natDegree := by
    rw [show u = Polynomial.C T.z⁻¹ * Polynomial.X ^ J.g from rfl,
      Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero T.relation.1)),
      Polynomial.natDegree_X_pow]
    exact Nat.gcd_pos_of_pos_left _ J.pos.1
  have he : u.eval₂ T.R.ι T.R.ζ = (T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g := by simp [u]
  let μ := B.s.pull (D.f.pull.symm J.μ)
  have hc : RestrictsFunction T.π μ (u.eval₂ T.R.ι T.R.ζ) := by rw [he]; exact T.coord
  by_contra hn
  obtain ⟨d,l,n,x,hne,hreg,hnot⟩ := geometric T.R T.π ((map_ne_zero _).mpr hs) hn hb u hu hc
  obtain ⟨c,hc,hc'⟩ := coordinate T
  have hμ : B.f.pull μ = B.r.pull J.μ := by
    unfold μ
    rw [Modification.pull_comp B.s B.f (composeModification B.r D.f) B.comm,
      ← Modification.pull_comp D.f B.r _ rfl,D.f.pull.apply_symm_apply]
  have hres : RestrictsFunction T.ν.ι (B.f.pull (f-test d l n μ)) (s-test d l n c) := by
    simp only [test,map_sub,map_mul,map_pow,map_one,hμ]
    exact restrictSub hf (restrictTest hc d l n)
  have hval : T.field (s-test d l n c) = T.field s-test d l n (u.eval₂ T.R.ι T.R.ζ) := by
    simp only [test,map_sub,map_mul,map_pow,map_one,he,hc']
  have h0 : s-test d l n c ≠ 0 := (map_ne_zero T.field).mp (by rwa [hval])
  have hres' := restrict_inv hres h0
  rw [← map_inv₀] at hres'
  have hr := ht hres' (inv_ne_zero h0) hreg
  rw [map_inv₀,hval] at hr
  exact hnot hr

theorem markingOfRegular (ht : ScalarRegular T) {f : B.V.F} {s : T.U.F} {b : T.R.T.F}
    (hf : RestrictsFunction T.ν.ι (B.f.pull f) s)
    (hb : RestrictsFunction T.π f b) : T.field s = b := by
  by_cases hs : s ≠ 0
  · exact nonzeroMark ht hf hs hb
  have h1 : RestrictsFunction T.ν.ι (B.f.pull (f+1)) (s+1) := by
    rw [map_add,map_one]
    exact restrictAdd hf ⟨1,map_one _,map_one (T.ν.ι.stalkMap _).hom⟩
  have he := nonzeroMark ht h1 (by simp [not_ne_iff.mp hs])
    (restrictAdd hb ⟨1,map_one _,map_one (T.π.stalkMap _).hom⟩)
  simpa only [map_add,map_one,add_left_inj] using he

theorem marking (ht : T.Compares) {f : B.V.F} {s : T.U.F} {b : T.R.T.F}
    (hf : RestrictsFunction T.ν.ι (B.f.pull f) s)
    (hb : RestrictsFunction T.π f b) : T.field s = b :=
  markingOfRegular (fun hf hs _ hr => regular ht hf hs hr) hf hb

end BCHM.Comparison.PencilRoots
end
end
