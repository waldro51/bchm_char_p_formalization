module

public import BCHM.Types.Systems
import Mathlib.Tactic.Positivity

/-! Addition and subtraction of twists on possibly different open covers. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z : Variety k}
  {π : X.S ⟶ Z.S} {D F : Divisor X}

private def restrictUnit {U V : Z.S.Opens} (h : U ≤ V) (s : Γ(Z.S, V)ˣ) : Γ(Z.S, U)ˣ :=
  Units.map (Z.S.presheaf.map (homOfLE h).op).hom.toMonoidHom s

private theorem germRestrict {U V : Z.S.Opens} (h : U ≤ V) (s : Γ(Z.S,V)ˣ)
    (x : Z.S) (hx : x ∈ U) :
    Z.S.presheaf.germ U x hx (restrictUnit h s).val = Z.S.presheaf.germ V x (h hx) s.val :=
  TopCat.Presheaf.germ_res_apply _ (homOfLE h) x hx s.val

private theorem appRestrict (π : X.S ⟶ Z.S) {U V : Z.S.Opens} (h : U ≤ V)
    (s : Γ(Z.S,V)ˣ) [Nonempty (π ⁻¹ᵁ U)] [Nonempty (π ⁻¹ᵁ V)] :
    X.S.germToFunctionField _ (π.app U (restrictUnit h s).val) =
      X.S.germToFunctionField _ (π.app V s.val) := by
  have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (π.naturality (homOfLE h).op)) s.val
  refine (congrArg (fun z => X.S.germToFunctionField (π ⁻¹ᵁ U) z) hh).trans ?_
  exact TopCat.Presheaf.germ_res_apply X.S.presheaf
    ((Opens.map π.base).map (homOfLE h)) _ _ (π.app V s.val)

theorem twistZero (π : X.S ⟶ Z.S) : BaseTwist π 0 := by
  refine ⟨fun _ => ⟨⊤, 1, trivial, one_ne_zero, by simp [ord]⟩,
    PUnit, fun _ => ⊤, fun _ => 1, by simp, fun i => ⟨one_ne_zero, by simp [ord]⟩,
    fun _ _ => 1, ?_, ?_⟩
  · intro i j x h l hl
    simp
  · intro i j _
    simp

theorem twistNeg (h : BaseTwist π D) : BaseTwist π (-D) := by
  obtain ⟨hd, I, V, t, hV, ht, g, hg, hgt⟩ := h
  refine ⟨?_, I, V, fun i => (t i)⁻¹, hV, ?_, fun i j => (g i j)⁻¹, ?_, ?_⟩
  · intro x
    obtain ⟨U, f, hx, hf, he⟩ := hd x
    exact ⟨U, f⁻¹, hx, inv_ne_zero hf, fun P hP => by simp [he P hP, ord]⟩
  · intro i
    exact ⟨inv_ne_zero (ht i).1, fun P hP => by simp [(ht i).2 P hP, ord]⟩
  · intro i j x h l hl
    let toStalk := fun (U : Z.S.Opens) (hx : x ∈ U) =>
      Units.map (Z.S.presheaf.germ U x hx).hom.toMonoidHom
    have eq : toStalk (V i ⊓ V j) h (g i j) * toStalk (V j ⊓ V l) ⟨h.2, hl⟩ (g j l) =
        toStalk (V i ⊓ V l) ⟨h.1, hl⟩ (g i l) := Units.ext (hg i j x h l hl)
    have eq' := congrArg Inv.inv eq
    rw [mul_inv] at eq'
    exact congrArg Units.val eq'
  · intro i j _
    let f := (π.app (V i ⊓ V j) ≫ X.S.germToFunctionField _).hom
    change f (↑((g i j)⁻¹)) = _
    rw [map_units_inv]
    change (X.S.germToFunctionField _ (π.app _ (g i j).val))⁻¹ = _
    rw [hgt, inv_div, inv_div_inv]

theorem twistAdd (hD : BaseTwist π D) (hF : BaseTwist π F) :
    BaseTwist π (D+F) := by
  obtain ⟨hd, I, V, t, hV, ht, g, hg, hgt⟩ := hD
  obtain ⟨hf', J, W, s, hW, hs, b, hb, hbs⟩ := hF
  let U := fun i : I × J => V i.1 ⊓ W i.2
  have h₁ (i j) : U i ⊓ U j ≤ V i.1 ⊓ V j.1 := inf_le_inf inf_le_left inf_le_left
  have h₂ (i j) : U i ⊓ U j ≤ W i.2 ⊓ W j.2 := inf_le_inf inf_le_right inf_le_right
  refine ⟨?_, I × J, U, fun i => t i.1 * s i.2, ?_, ?_,
    fun i j => restrictUnit (h₁ i j) (g i.1 j.1) * restrictUnit (h₂ i j) (b i.2 j.2), ?_, ?_⟩
  · intro x
    obtain ⟨L, f, hx, hf, he⟩ := hd x
    obtain ⟨M, r, hy, hr, he'⟩ := hf' x
    refine ⟨L ⊓ M, f*r, ⟨hx, hy⟩, mul_ne_zero hf hr, fun P hP => ?_⟩
    rw [Finsupp.add_apply, he P hP.1, he' P hP.2]
    simp [ord, Scheme.ord_mul hf hr]
  · apply top_unique
    intro x _
    have hx : x ∈ iSup V := by rw [hV]; trivial
    have hy : x ∈ iSup W := by rw [hW]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨(i,j), hi, hj⟩
  · intro i
    refine ⟨mul_ne_zero (ht i.1).1 (hs i.2).1, fun P hP => ?_⟩
    rw [Finsupp.add_apply, (ht i.1).2 P hP.1, (hs i.2).2 P hP.2]
    simp [ord, Scheme.ord_mul (ht i.1).1 (hs i.2).1]
  · intro i j x h l hl
    simp only [Units.val_mul, map_mul]
    erw [germRestrict, germRestrict, germRestrict, germRestrict, germRestrict, germRestrict]
    erw [mul_mul_mul_comm, hg i.1 j.1 x (h₁ i j h) l.1 hl.1, hb i.2 j.2 x (h₂ i j h) l.2 hl.2]
  · intro i j hne
    have ne (A : Z.S.Opens) (h : U i ⊓ U j ≤ A) : Nonempty (π ⁻¹ᵁ A) := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, h hx⟩
    have := ne _ (h₁ i j)
    have := ne _ (h₂ i j)
    simp only [Units.val_mul, map_mul, appRestrict, hgt, hbs, div_mul_div_comm]

def twists (π : X.S ⟶ Z.S) : AddSubgroup (Divisor X) where
  carrier := {D | BaseTwist π D}
  zero_mem' := twistZero π
  add_mem' := twistAdd
  neg_mem' := twistNeg

def rationalTwists (π : X.S ⟶ Z.S) : AddSubgroup (Divisor X) where
  carrier := {D | ∃ m : ℕ, 0 < m ∧ m • D ∈ twists π}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro D G ⟨m, hm, hd⟩ ⟨n, hn, hg⟩
    refine ⟨m*n, mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, smul_comm m n, mul_smul]
    exact (twists π).add_mem ((twists π).nsmul_mem hd n) ((twists π).nsmul_mem hg m)
  neg_mem' := by
    rintro D ⟨m, hm, hd⟩
    exact ⟨m, hm, by rw [smul_neg]; exact (twists π).neg_mem hd⟩

theorem rationalScale {s : ℚ} (h : D ∈ rationalTwists π) :
    (s : ℝ) • D ∈ rationalTwists π := by
  obtain ⟨m, hm, hd⟩ := h
  refine ⟨s.den*m, Nat.mul_pos s.den_pos hm, ?_⟩
  rw [mul_smul, smul_comm m (s : ℝ), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast s.den_ne_zero : (s.den : ℝ) ≠ 0),
    Int.cast_smul_eq_zsmul]
  exact (twists π).zsmul_mem hd s.num

theorem QRel.reciprocal {s : ℚ} (hs : 0 < s) (h : QRel π D ((s : ℝ) • F)) :
    QRel π F (((s⁻¹ : ℚ) : ℝ) • D) := by
  have h' := rationalScale (s := s⁻¹) (π := π) (D := D - (s : ℝ) • F) h
  rw [smul_sub, smul_smul, Rat.cast_inv, inv_mul_cancel₀ (by positivity : (s : ℝ) ≠ 0),
    one_smul] at h'
  change F - (((s⁻¹ : ℚ) : ℝ) • D) ∈ rationalTwists π
  rw [Rat.cast_inv, ← neg_sub]
  exact (rationalTwists π).neg_mem h'

theorem rationalOfQCartier (h : QCartier D) : RationalDiv D := by
  obtain ⟨m, hm, hc⟩ := h
  intro P
  obtain ⟨V, f, hp, _, he⟩ := hc P.val
  refine ⟨(ord P f : ℚ) / m, ?_⟩
  push_cast
  rw [eq_div_iff (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0), mul_comm]
  simpa only [Finsupp.smul_apply, nsmul_eq_mul] using he P hp

end BCHM.Bounded
end
end
