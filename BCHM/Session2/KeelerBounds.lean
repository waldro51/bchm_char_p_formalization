module

public import BCHM.Session2.KeelerPush
public import BCHM.Session2.FoundationsSheaf
public import BCHM.Session2.ResolutionComposite
public import BCHM.Session2.Sections
public import BCHM.Session1.Linear
public import BCHM.Session1.RationalInterior
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple BCHM.Foundations.Rational

universe u

namespace BCHM.Comparison.Keeler

open Stacks.AlgebraicGeometry
attribute [local instance 10000] HasDerivedCategory.standard

/-- A uniform cohomological-dimension bound for all quasi-coherent sheaves over
an affine base. -/
theorem dimensionBound {T V : Scheme.{u}} (f : T ⟶ V) [IsProper f] [IsAffine V] :
    ∃ e : ℕ, ∀ q > e, ∀ M : T.Modules, M.IsQuasicoherent →
      IsZero (Hgroup T.ringCatSheaf ⊤ q M) := by
  obtain ⟨n,hn⟩ := HigherDirectImageQcoh.exists_isZero_rightDerivedPlus_pushforward f
  refine ⟨n.toNat, fun q hq M hM => ?_⟩
  have := hM
  refine LerayAffineBase.isZero_hgroup_of_isZero_rightDerivedPlus f n.toNat M
    (fun i hi => ?_) q (by omega) hq.le
  exact hn i (le_trans (Int.self_le_toNat n) (by exact_mod_cast hi)) M hM

variable {k : Type u} [Field k] {X W : Variety k} {π : X.S ⟶ W.S}
  {H N : Divisor X} {q : ℕ}

theorem ampleStep [IsSeparated π] (hH : AmpleCartier π H)
    (hN : Cartier N) (hn : Nef π N) {n : ℕ} (h : 0 < n) :
    AmpleCartier π (n • H + N) := by
  apply Resolution.ample_cartier _ (cartierAdd (cartierNat hH.1 n) hN)
  rw [add_comm, ← Nat.cast_smul_eq_nsmul ℝ]
  exact hn.2 H (Session1.ampleOfCartier hH) _ (by positivity)

theorem nefStep (hn : Nef π N) {n : ℕ} (h : 0 < n) : Nef π (n • N) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  refine ⟨Session1.realSmul hn.1 _, fun A ha t ht => ?_⟩
  have h' : 0 < (n : ℝ) := by positivity
  have he := Session1.scale_ample π (hn.2 A ha (t / n) (div_pos ht h')) h'
  rwa [smul_add, smul_smul, mul_div_cancel₀ _ h'.ne'] at he

/-- A single bound works for all Cartier nef summands. -/
def Uniform (hx : IsNormal X.S) (π : X.S ⟶ W.S) (H : Divisor X) (q : ℕ)
    (M : X.S.Modules) : Prop :=
  ∃ a : ℕ, ∀ m ≥ a, ∀ N : Divisor X, Cartier N → Nef π N →
    Vanish M (sheaf hx (m • H + N)) q

variable {hx : IsNormal X.S}

theorem Uniform.zero {M : X.S.Modules} (hm : IsZero M) : Uniform hx π H q M :=
  ⟨0, fun _ _ _ _ _ => Vanish.zero hm⟩

theorem Uniform.iso {M M' : X.S.Modules} (e : M ≅ M') (h : Uniform hx π H q M) :
    Uniform hx π H q M' := by
  obtain ⟨n,h⟩ := h
  exact ⟨n, fun m hm N hN hn => Vanish.iso e (Iso.refl _) (h m hm N hN hn)⟩

theorem Uniform.extension {S : ShortComplex X.S.Modules} (hH : Cartier H)
    (hs : S.ShortExact) (h₁ : Uniform hx π H q S.X₁) (h₃ : Uniform hx π H q S.X₃) :
    Uniform hx π H q S.X₂ := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₃
  refine ⟨max a b, fun m hm N hN hn => ?_⟩
  have : IsInvertibleModule X.S (sheaf hx (m • H + N)) :=
    invertible hx _ (cartierAdd (cartierNat hH m) hN)
  exact Vanish.extension hs (ha m (by omega) N hN hn) (hb m (by omega) N hN hn)

theorem Uniform.high (hH : Cartier H) {M : X.S.Modules} [M.IsCoherent]
    (h : ∀ M : X.S.Modules, M.IsQuasicoherent → IsZero (Hgroup X.S.ringCatSheaf ⊤ q M)) :
    Uniform hx π H q M := by
  refine ⟨0, fun m _ N hN _ => ?_⟩
  have : IsInvertibleModule X.S (sheaf hx (m • H + N)) :=
    invertible hx _ (cartierAdd (cartierNat hH m) hN)
  have := coherentTensor M (sheaf hx (m • H + N))
  exact h _ (_root_.isQuasicoherent_of_isCoherent _)

end BCHM.Comparison.Keeler

end
