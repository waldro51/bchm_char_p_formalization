module

public import BCHM.Session2.GraphShift
public import BCHM.Session2.Uniform
import BCHM.Divisors
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith

/-! Recover an envelope on any sharp target by taking a common graph with
a terminal model. The progression at the Cartier index suffices for sharpness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n} {W : Variety k}

theorem SharpTarget.onModel (T : Target A) (ht : SharpTarget T) (E : Prime T.T) :
    IsGLB {x : ℝ | ∃ (m : ℕ) (f : T.T.F), 0 < m ∧ 1 ∣ m ∧
      f ∈ Restricted T 0 m ∧ f ≠ 0 ∧ x = (ord E f : ℝ) / m} (-T.H E) := by
  obtain ⟨x, hx⟩ := coeffExists (Modification.identity T.T) E (Session1.ampleReal T.ample)
  obtain rfl := identityCoeff _ _ hx
  exact ht _ T.normal (Modification.identity T.T) E 1 one_pos _ hx

theorem SharpTarget.effective (T : Target A) (ht : SharpTarget T)
    {D : Divisor A.X} {c : ℚ} {G : Divisor T.T} (hg : Shifted T D c G) (hD : 0 ≤ D) :
    0 ≤ G := by
  have hm : (1 : T.T.F) ∈ Restricted T D 0 := by
    refine ⟨1, ⟨1, fun x => .inr fun E _ => ?_, restrictUnit _⟩, map_one _⟩
    simpa [ord] using hD E
  have hs := shiftedUpper T D c G hg (SharpTarget.onModel T ht) 0 hm
  intro E
  simpa [ord] using sectionAtPrime hs one_ne_zero E

theorem SharpTarget.kltBound {X : Variety k} {K Λ : Divisor X} (hx : IsNormal X.S)
    (hk : Klt K Λ) (E : Prime X) : Λ E < 1 := by
  obtain ⟨_, _, hK, hc⟩ := hk X hx (Modification.identity X)
  obtain ⟨d, hd, hl⟩ := hc E
  rw [identityCoeff _ _ hd, Finsupp.add_apply, hK E E rfl, add_comm 1] at hl
  exact (add_lt_add_iff_left _).mp hl

variable (T : Target A) (M : Envelope A)
  (a : Modification W M.Z) (b : Modification W T.V)

theorem graphField (he : a.f ≫ M.r.f = b.f ≫ T.r.f) (s : A.S.F) :
    (Resolution.compose T.π b).pull (T.transport s) = a.pull (M.r.pull s) := by
  change b.pull (T.π.pull (T.π.pull.symm (T.r.pull s))) = _
  rw [RingEquiv.apply_symm_apply]
  exact (M.r.pull_comp a (Resolution.compose T.r b) he s).symm

def sharpEnvelope (ht : SharpTarget T) (hw : IsNormal W.S)
    (he : a.f ≫ M.r.f = b.f ≫ T.r.f) : Envelope A where
  T := T.T
  normal := T.normal
  τ := T.τ
  H := T.H
  ample := T.ample
  Z := M.Z
  fac := M.fac
  r := M.r
  KZ := M.KZ
  ΔZ := M.ΔZ
  crepant := M.crepant
  terminal := M.terminal
  V := W
  normalV := hw
  μ := a
  π := Resolution.compose T.π b
  comm := by rw [← Category.assoc, he, Category.assoc, T.comm, ← Category.assoc]; rfl
  upper := by
    intro Y hy v E m hm _ H d hH hd _ hmem
    obtain ⟨s, hs, hs0, rfl⟩ := hmem
    let π := Resolution.compose T.π b
    let u := Resolution.compose π v
    have hd' := (pullCoeffComposite (a := π) (b := v) (c := u) rfl T.normal hw
      (Session1.ampleReal T.ample) hH E d).mp hd
    have hres : T.transport s ∈ Restricted T 0 (m : ℕ) :=
      ⟨s, by simpa only [natCast_zsmul, add_zero] using hs, rfl⟩
    have h : -d ≤ (ord E (u.pull (T.transport s)) : ℝ) / m :=
      (ht Y hy u E 1 one_pos d hd').1 ⟨_, _, hm, one_dvd _, hres,
        (map_ne_zero _).mpr hs0, rfl⟩
    rw [le_div_iff₀ (by positivity)] at h
    change -d * m ≤ (ord E (v.pull (π.pull (T.transport s))) : ℝ) at h
    rw [graphField T M a b he s] at h
    linarith only [h]
  sharp := by
    intro H D hH hD E
    obtain ⟨Q, hQ, _⟩ := a.primeOver M.crepant.2.2.2.1.1 E
    let π := Resolution.compose T.π b
    have hval (s : A.S.F) : ord Q (π.pull (T.transport s)) = ord E (M.r.pull s) := by
      rw [graphField T M a b he, a.ord_pull M.crepant.2.2.2.1.1 hw Q E hQ]
    rw [← hD E Q hQ]
    constructor
    · rintro _ ⟨m, _, hm, _, ⟨s, hs, hs0, rfl⟩, rfl⟩
      exact (ht W hw π Q 1 one_pos _ (hH Q)).1
        ⟨m, T.transport s, hm, one_dvd _, ⟨s, by simpa only [natCast_zsmul, add_zero] using hs,
          rfl⟩, (map_ne_zero _).mpr hs0, by rw [hval]⟩
    · intro x hx
      obtain ⟨q, hq, hc⟩ := A.index
      apply (ht W hw π Q q hq _ (hH Q)).2
      rintro _ ⟨m, _, hm, hd, ⟨s, hs, rfl⟩, hs0, rfl⟩
      have hcart : Cartier (m • A.P) := by
        obtain ⟨i, rfl⟩ := hd
        rw [mul_comm, mul_smul]
        exact cartierNat hc _
      exact hx ⟨m, _, hm, hcart, ⟨s, by simpa only [natCast_zsmul, add_zero] using hs,
        (map_ne_zero _).mp hs0, rfl⟩, by rw [hval]⟩

theorem sharpTransfer (ht : SharpTarget T) (hw : IsNormal W.S)
    (he : a.f ≫ M.r.f = b.f ≫ T.r.f)
    {D : Divisor A.X} {c : ℚ} {G : Divisor T.T} (hg : Shifted T D c G) :
    (sharpEnvelope T M a b ht hw he).transfer D c G := by
  obtain ⟨d, f, s, hd, hf, hs, hg⟩ := corresponding hg
  refine ⟨d, f, s, hd, hf, hs, ?_⟩
  change Principal _ ((Resolution.compose T.π b).pull.symm (a.pull (M.r.pull s)))
  rw [← graphField T M a b he s, RingEquiv.symm_apply_apply]
  exact hg

theorem sharpCanonical [IsAlgClosed k] (hw : IsNormal W.S)
    (he : a.f ≫ M.r.f = b.f ≫ T.r.f) :
    ∃ K : Divisor W, IsCanonical K ∧ PushesTo a K M.KZ ∧
      PushesTo (Resolution.compose T.π b) K T.K.K := by
  obtain ⟨L, hl, hlr, hlπ⟩ := T.sameFrame
  have hz := M.crepant.2.2.2.1.1
  obtain ⟨K, ⟨hk, hkz⟩, _⟩ := canonicalLift a hz hw M.KZ M.crepant.1
  obtain ⟨N, ⟨hn, hnb⟩, _⟩ := canonicalLift b T.normalV hw L hl
  have heq : K = N := (canonicalLift (Resolution.compose T.r b) A.ν.normal hw
    A.R.K A.klt.1.2.1).unique
      ⟨hk, PushesTo.compose he A.ν.normal hz M.crepant.2.1 hkz⟩
      ⟨hn, PushesTo.compose rfl A.ν.normal T.normalV hlr hnb⟩
  subst N
  exact ⟨K, hk, hkz, PushesTo.compose rfl T.normal T.normalV hlπ hnb⟩

end BCHM.Comparison
end
