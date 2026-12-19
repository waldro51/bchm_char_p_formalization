module

public import BCHM.Session2.KeelerBounds
public import BCHM.Session2.KeelerLine
public import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Strict
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.Frobenius BCHM.Foundations.Rational

universe u

namespace BCHM.Comparison.Keeler

variable {k : Type u} [Field k] {X W : Variety k} {π : X.S ⟶ W.S}
  {H A D : Divisor X} {M : X.S.Modules} {hx : IsNormal X.S} {q : ℕ}

private theorem combine (hD : Cartier D) (hA : Cartier A)
    (h : Vanish (Stacks.RelativeVeryAmple.tensorModules X.S M (sheaf hx D)) (sheaf hx A) q) :
    Vanish M (sheaf hx (D+A)) q := by
  let e := Stacks.TensorSheafSpellingIso.tensorModulesAssociator X.S M
      (sheaf hx D) (sheaf hx A) ≪≫
    tensorModulesMapIso X.S (Iso.refl M) (lineAdd hx hD hA).symm
  exact IsZero.of_iso h ((Hfunctor X.S.ringCatSheaf ⊤ q).mapIso e).symm

/-- Serre vanishing on a fixed ample ray, with a fixed Cartier offset. -/
private theorem eventual [M.IsCoherent] (hx : IsNormal X.S)
    (hπ : ProjectiveOver π) (hw : IsAffine W.S) (hD : Cartier D)
    (hA : AmpleCartier π A) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Vanish M (sheaf hx (D + n • A)) q := by
  have : IsInvertibleModule X.S (sheaf hx A) := invertible hx _ hA.1
  have : IsInvertibleModule X.S (sheaf hx D) := invertible hx _ hD
  have ha := lineAmple hx hπ hw hA
  have hp := isProper_of_isProjectiveMorphism _ hπ.1
  obtain ⟨n₀,hn⟩ :=
    Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.absoluteVanishingOverAffineBase
      X.S W.S π hw (by infer_instance) hp _ ha _ (coherentTensor M (sheaf hx D)) q hq
  refine ⟨n₀, fun n h => combine hD (cartierNat hA.1 n) ?_⟩
  exact Vanish.iso (Iso.refl _) (linePow hx hA.1 n).symm (hn n h)

variable {p : ℕ} [Fact p.Prime] {hc : IsInCharacteristic X.S p}
  [AlgebraicGeometry.IsFinite (absoluteFrobenius X.S p hc)]

/-- Twisting a map out of the Frobenius pushforward by D compares cohomology
at pD and at D plus the twist on the target of the map. -/
private theorem descend [M.IsCoherent] (hq : 0 < q) (hA : Cartier A) (hD : Cartier D)
    (f : (Scheme.Modules.pushforward (absoluteFrobenius X.S p hc)).obj M ⟶
      Stacks.RelativeVeryAmple.tensorModules X.S M (sheaf hx A))
    (hk : Vanish (kernel f) (sheaf hx D) (q+1)) (hg : Vanish (cokernel f) (sheaf hx D) q)
    (h : Vanish M (sheaf hx (p • D)) q) : Vanish M (sheaf hx (A+D)) q := by
  have : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hD
  have hv := Vanish.iso (Iso.refl M) (linePow hx hD p) h
  exact combine hA hD (Vanish.transfer f hq hk hg (push hc hv))

/-- Uniform vanishing propagates from the kernel in the next degree and from
the cokernel in this degree. Choose an offset c = pb where the target twist
is (p−1)b. Twisting by bH + pʲA makes the Frobenius step go from
cH + pʲ⁺¹A to cH + pʲA. The ray A depends on N, but the offset and the
lower bound on m do not. -/
theorem Uniform.step [M.IsCoherent] (hπ : ProjectiveOver π) (hw : IsAffine W.S)
    (hH : AmpleCartier π H) (hq : 0 < q) (b : ℕ)
    (f : (Scheme.Modules.pushforward (absoluteFrobenius X.S p hc)).obj M ⟶
      Stacks.RelativeVeryAmple.tensorModules X.S M (sheaf hx (((p-1)*b) • H)))
    (hk : Uniform hx π H (q+1) (kernel f)) (hg : Uniform hx π H q (cokernel f)) :
    Uniform hx π H q M := by
  have hp : p.Prime := Fact.out
  have : IsProper π := isProper_of_isProjectiveMorphism _ hπ.1
  obtain ⟨a,ha⟩ := hk
  obtain ⟨d,hd⟩ := hg
  refine ⟨p*b + max a d + 1, fun m hm N hN hn => ?_⟩
  let t := m-p*b
  let A := t • H + N
  have ht : max a d < t := by dsimp [t]; omega
  have hA : AmpleCartier π A := ampleStep hH hN hn (by omega)
  let V (j : ℕ) := Vanish M (sheaf hx ((p*b) • H + p^j • A)) q
  have step (j : ℕ) (v : V (j+1)) : V j := by
    let D := (b + p^j*t) • H + p^j • N
    have h' : 0 < p^j := pow_pos hp.pos _
    have lt : max a d ≤ b + p^j*t :=
      le_trans ht.le (le_trans (Nat.le_mul_of_pos_left t h') (Nat.le_add_left _ _))
    have hD : Cartier D := cartierAdd (cartierNat hH.1 _) (cartierNat hN _)
    have left : p • D = (p*b) • H + p^(j+1) • A := by
      dsimp only [D,A]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        pow_succ', Nat.mul_add, ← Nat.mul_assoc, add_smul, add_assoc]
    have right : (((p-1)*b) • H) + D = (p*b) • H + p^j • A := by
      dsimp only [D,A]
      have he : (p-1)*b + b = p*b := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
      rw [add_smul, smul_add, smul_smul, ← add_assoc, ← add_assoc, ← add_smul, he, add_assoc]
    unfold V
    rw [← right]
    apply descend hq (cartierNat hH.1 _) hD f
    · exact ha _ ((le_max_left _ _).trans lt) _ (cartierNat hN _) (nefStep hn h')
    · exact hd _ ((le_max_right _ _).trans lt) _ (cartierNat hN _) (nefStep hn h')
    · rw [left]
      exact v
  obtain ⟨n,h⟩ := eventual (M := M) hx hπ hw (cartierNat hH.1 (p*b)) hA hq
  have hn' : V n := h _ (Nat.lt_pow_self hp.one_lt |>.le)
  have v₀ : V 0 := by
    suffices ∀ j : ℕ, V j → V 0 from this n hn'
    intro j
    induction j with
    | zero => exact id
    | succ j ih => exact fun v => ih (step j v)
  simpa only [V, pow_zero, one_smul, A, ← add_assoc, ← add_smul,
    show p*b + t = m by dsimp [t]; omega] using v₀

end BCHM.Comparison.Keeler

end
