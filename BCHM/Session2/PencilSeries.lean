module
import BCHM.Session1.FrameRelations
public import BCHM.Session2.PencilTerm
import BCHM.Session2.Residues
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! A weighted expansion gives a section on the bundle in the
appropriate affine chart. Terms of larger weight have zero residue. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Primitive
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {T : Frame B G} {m : ℕ} {x : T.R.T.S}

def Admissible (T : Frame B G) (m : ℕ) (x : T.R.T.S) (f : B.Y.F) : Prop :=
  ∃ b, RestrictsFunction T.ν.ι f b ∧ Local (m • T.H) x (T.field b)

theorem zero : Admissible T m x 0 :=
  ⟨0,⟨0,map_zero _,map_zero (T.ν.ι.stalkMap _).hom⟩,.inl (map_zero _)⟩

theorem sumTerms {ι : Type*} (s : Finset ι) {w : ι → B.Y.F}
    (h : ∀ i ∈ s, Admissible T m x (w i)) : Admissible T m x (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨b,hb,hb'⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨c,hc,hc'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨_,restrictAdd hb hc,?_⟩
    rw [map_add]
    have h0 : Local (m • T.H) x 0 := .inl rfl
    simpa only [zero_sub,sub_neg_eq_add] using
      localSub T.R.normal hb' (localSub T.R.normal h0 hc')

def ChartAt (T : Frame B G) (x : T.R.T.S) (l r : ℕ) : Prop :=
  (l = 0 ∨ Reg x ((T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g)) ∧
  (r = 0 ∨ Reg x ((T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g)⁻¹)

theorem restrictZ {t : B.Y.F} {s : T.U.F} (h : RestrictsFunction T.ν.ι t s) (hs : s ≠ 0)
    (z : ℤ) : RestrictsFunction T.ν.ι (t^z) (s^z) := by
  cases z with
  | ofNat m => simpa using restrictPow h m
  | negSucc m => simpa only [zpow_negSucc] using
      Session1.restrict_inv (restrictPow h (m+1)) (pow_ne_zero _ hs)

theorem termTest (A : Data B) {i j l r : ℕ} (hchart : ChartAt T x l r)
    {f : X.F} {s : G.G.F} (hf : G.reduces f s)
    (hlo : J.a*i+J.b*j < J.a*l+J.b*r → f = 0)
    (hsec : J.a*i+J.b*j = J.a*l+J.b*r →
      s ∈ Sections (((m:ℤ)+l-i) • G.H + ((r:ℤ)-j) • G.Q)) :
    Admissible T m x (B.r.pull f * (term B i j / term B l r)) := by
  obtain ⟨c,hc,hc'⟩ := T.coefficients _ _ hf
  rcases lt_trichotomy (J.a*i+J.b*j) (J.a*l+J.b*r) with h|h|h
  · rw [hlo h,map_zero,zero_mul];exact zero
  · obtain ⟨z,h₁,h₂⟩ := index J h
    have hg : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
    have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hg
    have hb : 0 < J.b := Nat.div_pos (Nat.le_of_dvd J.pos.1 (Nat.gcd_dvd_left _ _)) hg
    obtain ⟨t,ht,ht'⟩ := T.primitive
    have ht0 : t ≠ 0 := by
      intro h0
      have hζ : T.R.ζ = 0 := by rw [← ht',h0,map_zero]
      have hX := T.R.trans Polynomial.X (by simp [hζ])
      exact Polynomial.X_ne_zero hX
    have heq : term B i j / term B l r = (B.r.pull (C.u ^ J.a / C.t ^ J.b))^z := by
      rw [map_div₀,map_pow,map_pow]
      exact quotient ((map_ne_zero _).mpr C.divt.1) ((map_ne_zero _).mpr C.divu.1) h₁ h₂
    rw [heq]
    refine ⟨_,restrictMul hc (restrictZ (T := T) ht ht0 z),?_⟩
    rw [map_mul,map_zpow₀,ht',hc']
    have hu := hsec h
    rw [shifted G J h₁ h₂] at hu
    exact localTerm T hu (active ha hb h₁ h₂ hchart.1 hchart.2)
  have ht : RestrictsFunction T.ν.ι (term B i j / term B l r) 0 := by
    apply (restrictZeroIff B.gx.1 T.ν (div_ne_zero (term_ne B i j) (term_ne B l r))).mpr
    rw [ord,Scheme.ord_div _ (term_ne B i j) (term_ne B l r)]
    change 1 ≤ ord B.E (term B i j) - ord B.E (term B l r)
    rw [termE A,termE A]
    omega
  exact ⟨_,restrictMul hc ht,.inl (by simp)⟩

theorem series (hb : B.Properties) {l r : ℕ} (hchart : ChartAt T x l r)
    {f : X.F} {c : ℕ → ℕ → G.G.F} (hf : Initial G J.a J.b (J.a*l+J.b*r) f c)
    (hsec : ∀ i j, J.a*i+J.b*j = J.a*l+J.b*r →
      c i j ∈ Sections (((m:ℤ)+l-i) • G.H + ((r:ℤ)-j) • G.Q)) :
    Admissible T m x (B.r.pull f / term B l r) := by
  obtain ⟨A⟩ := data B hb
  obtain ⟨N,w,_,hw,he⟩ := hf
  rw [he,map_sum,Finset.sum_div]
  refine sumTerms _ fun i _ => ?_
  rw [map_sum,Finset.sum_div]
  refine sumTerms _ fun j _ => ?_
  rw [map_mul,map_mul,map_pow,map_pow,mul_assoc, mul_div_assoc]
  exact termTest A hchart (hw i j).1 (hw i j).2 (hsec i j)

end BCHM.Comparison.PencilExpansion
end
