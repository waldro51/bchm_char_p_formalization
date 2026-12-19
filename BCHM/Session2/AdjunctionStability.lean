module
public import BCHM.Session2.AdjunctionMinimum
public import BCHM.Session2.AdjunctionLift
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At codimension one the Frobenius-stability equation determines
the complementary module. Sharp trace preimages give one inequality,
and a section with one simple pole gives the other. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
  {U : X.S.Opens} [Nonempty U] {p n : ℕ} [CharP k p] [Fact p.Prime]
  {P : Prime X} {M : Submodule Γ(X.S,U) X.F} {m : ℤ}

theorem integralTrace (p : ℕ) [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (hu : IsAffineOpen U) (K : Frame X n) (b : X.F)
    (h : ∀ v, v ∈ M ↔ ∀ x : Γ(X.S,U), operator K p 1 (b*v*algebraMap _ X.F x) ∈ M)
    (hp : P.val ∈ U) (hm : Minimum M P m) (v : X.F) (hv : v ∈ M)
    (w : X.F) (hw : 0 ≤ ord P w) (hn : operator K p 1 (b*v*w) ≠ 0) :
    m ≤ ord P (operator K p 1 (b*v*w)) := by
  obtain ⟨a,c,ha,hc⟩ := clearRegular hx hu hp (regularAtPrime P hw)
  obtain ⟨ha₀,hz⟩ := sectionOrder P ha
  have h₁ := (h v).mp hv (a^(p-1)*c)
  have he : (b*v*algebraMap _ X.F (a^(p-1)*c)) =
      (algebraMap _ X.F a)^(p^1) * (b*v*w) := by
    rw [map_mul,map_pow,← hc,pow_one,← pow_sub_one_mul (Fact.out : p.Prime).ne_zero]
    ring
  rw [he,operator_mul] at h₁
  have h₂ := hm.2 _ h₁ (mul_ne_zero ha₀ hn)
  unfold ord at *
  rwa [Scheme.ord_mul ha₀ hn,hz,zero_add] at h₂

theorem leftOrder (p : ℕ) [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (hu : IsAffineOpen U) (K : Frame X n) (b : X.F) (hb : b ≠ 0)
    (h : ∀ v, v ∈ M ↔ ∀ x : Γ(X.S,U), operator K p 1 (b*v*algebraMap _ X.F x) ∈ M)
    (hp : P.val ∈ U) (hm : Minimum M P m) (z : ℤ) (hz : K.K P = z) :
    ((p:ℤ)-1)*(z+m) ≤ ord P b := by
  obtain ⟨v,hv,hv',ho⟩ := hm.1
  obtain ⟨f,hf,hf',hf₀⟩ := sharpTrace (p := p) hx K P 1
  rw [hz,pow_one] at hf₀
  have hf₁ : ((p:ℤ)-1)*(1+z) ≤ ord P f := by exact_mod_cast hf₀
  have := primeStalkDVR hx P
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let t := Graphs.germ X P.val π ^ (m-1)
  have ht : t ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hπ.ne_zero)
  have hto : ord P t = m-1 := Scheme.ord_zpow_algebraMap_irreducible hπ _
  let w := (t^(p^1)*f)/(b*v)
  have heq : operator K p 1 (b*v*w) = t := by
    unfold w
    rw [mul_div_cancel₀ _ (mul_ne_zero hb hv'),operator_mul,hf,mul_one]
  by_contra! hn
  have hbad : ord P b + 1 ≤ ((p:ℤ)-1)*(z+m) := hn
  have hw : 0 ≤ ord P w := by
    unfold w
    unfold ord at *
    rw [Scheme.ord_div _ (mul_ne_zero (pow_ne_zero _ ht) hf') (mul_ne_zero hb hv'),
      Scheme.ord_mul (pow_ne_zero _ ht) hf',Scheme.ord_mul hb hv',Scheme.ord_pow,
      pow_one,hto,ho]
    linarith only [hbad,hf₁]
  have h₀ := integralTrace p hx hu K b h hp hm v hv w hw (heq.trans_ne ht)
  rw [heq,hto] at h₀
  omega

theorem rightOrder (p : ℕ) [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (hu : IsAffineOpen U) (K : Frame X n) (b : X.F) (hb : b ≠ 0)
    (h : ∀ v, v ∈ M ↔ ∀ x : Γ(X.S,U), operator K p 1 (b*v*algebraMap _ X.F x) ∈ M)
    (hl : ∀ y : X.F, y ≠ 0 → (∀ T : Prime X, T.val ∈ U →
      ∃ v ∈ M, v ≠ 0 ∧ ord T v ≤ ord T y) → y ∈ M)
    (hmin : ∀ T : Prime X, T.val ∈ U → ∃ m : ℤ, Minimum M T m)
    (hp : P.val ∈ U) (hm : Minimum M P m) (z : ℤ) (hz : K.K P = z) :
    ord P b ≤ ((p:ℤ)-1)*(z+m) := by
  by_contra! hn
  obtain ⟨v,hv,hv',ho⟩ := hm.1
  obtain ⟨u,hu',hu₀,huo⟩ := chartOrder hx hu (primeIntegral P) P hp
  have hu₁ : ord P u = -1 := by
    simp [Prime.divisor] at huo
    exact_mod_cast (show (ord P u : ℝ) = -1 by linarith only [huo])
  have hval : v*u ∈ M := by
    apply (h _).mpr
    intro a
    let s := b*(v*u)*algebraMap _ X.F a
    let y := operator K p 1 s
    by_cases hy : y = 0
    · change y ∈ M;rw [hy];exact M.zero_mem
    have hs : s ≠ 0 := fun h => hy (by simp [y,h])
    have ha : algebraMap _ X.F a ≠ 0 := right_ne_zero_of_mul hs
    apply hl y hy
    intro T hT
    by_cases ht : T = P
    · subst T
      refine ⟨v,hv,hv',?_⟩
      have h₁ := Dilution.traceOrder hx K P 1 hs hy (operator_trace K p 1 s)
      have h₂ : 0 ≤ ord P (algebraMap _ X.F a) :=
        Scheme.ord_algebraMap_section_nonneg (⟨_,hp⟩ : U) (fun h => ha (by rw [h,map_zero]))
      have h₃ : ord P s ≤ ((p:ℤ)-1)*(1+z) + p*ord P y := by
        rw [hz,pow_one,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one] at h₁
        exact_mod_cast h₁
      by_contra! hgt
      have h₄ : ord P y + 1 ≤ m := by omega
      have h₅ := mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg p)
      unfold s at h₃
      unfold ord at *
      rw [Scheme.ord_mul (mul_ne_zero hb (mul_ne_zero hv' hu₀)) ha,
        Scheme.ord_mul hb (mul_ne_zero hv' hu₀),Scheme.ord_mul hv' hu₀,hu₁,ho] at h₃
      linarith only [h₃,h₅,h₂,hn]
    obtain ⟨d,hd⟩ := hmin T hT
    obtain ⟨w,hw,hw',hwo⟩ := hd.1
    refine ⟨w,hw,hw',?_⟩
    have hsa : s = b*v*(u*algebraMap _ X.F a) := by unfold s;ring
    have h₀ : 0 ≤ ord T (u*algebraMap _ X.F a) := by
      have hu₂ := (hu' _ hT).resolve_left hu₀ T (specializes_refl _)
      simp [Prime.divisor,Ne.symm ht] at hu₂
      have ha' : 0 ≤ ord T (algebraMap _ X.F a) :=
        Scheme.ord_algebraMap_section_nonneg (⟨_,hT⟩ : U) (fun h => ha (by rw [h,map_zero]))
      unfold ord at *
      rw [Scheme.ord_mul hu₀ ha]
      exact add_nonneg (by exact_mod_cast hu₂) ha'
    rw [hwo]
    unfold y at hy ⊢
    rw [hsa] at hy ⊢
    exact integralTrace p hx hu K b h hT hd v hv _ h₀ hy
  have hbad := hm.2 _ hval (mul_ne_zero hv' hu₀)
  unfold ord at hbad ho hu₁
  rw [Scheme.ord_mul hv' hu₀,ho,hu₁] at hbad
  omega

end BCHM.Adjunction.Duality
end
