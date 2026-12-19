module

public import BCHM.Session1.BoundedComparison
import BCHM.Session1.ProjectiveAmple
public import BCHM.Session1.IntersectionOrder
public import BCHM.Types.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Positivity in an effective Cartier direction, over an arbitrary field.
Compare two complete ample systems whose first terms differ by the given
direction, then take all mixed differences of the Hilbert forms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Bounded.Comparison
open BCHM.Session1 BCHM.Session1.Polar
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {H J : Divisor X} {n r : ℕ}

private lemma generating_full (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) {A : Submodule k X.F} (h : Generating H A) :
    Generating H (sections H 1) := by
  refine ⟨sections_finite hx hu hπ H 1,le_rfl,?_,?_⟩
  · intro x
    obtain ⟨t,ht,hg⟩ := h.generates x
    exact ⟨t,h.sub ht,hg⟩
  · intro m y
    obtain ⟨c,w,hw,hc⟩ := h.clears y
    have he : ∀ a : ℕ, A^a ≤ sections H 1 ^ a := by
      intro a
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ,pow_succ]; exact Submodule.smul_mono ih h.sub
    exact ⟨c,w,hw,fun i => he c (hc i)⟩

private lemma generating_multiple (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (E : Fin r → Divisor X) (he : ∀ i, IntegralAmple π (E i)) :
    ∃ d > 0, ∀ m : ℕ, 0 < m → d ∣ m → ∀ i,
      Generating (m • E i) (sections (m • E i) 1) := by
  choose b hb A ha using fun i => ample_generating hx hu hπ (he i).1 (he i).2
  refine ⟨∏ i, b i,Finset.prod_pos (fun i _ => hb i),?_⟩
  intro m hm hd i
  obtain ⟨c,hc⟩ := (Finset.dvd_prod_of_mem b (Finset.mem_univ i)).trans hd
  have hci : 0 < c := Nat.pos_of_ne_zero fun e => hm.ne' (by rw [hc,e,mul_zero])
  rw [hc,Nat.mul_comm,mul_smul]
  exact generating_full hx hu hπ ((ha i).pow hci)

private lemma ample_combine [NeZero r] {E : Fin r → Divisor X}
    (he : ∀ i, IntegralAmple π (E i)) {p : Fin r → ℕ} (h : ∀ i, 0 < p i) :
    IntegralAmple π (combine E p) :=
  IntegralAmple.sum _ (fun i => (he i).multiple (h i)) _ Finset.univ_nonempty

private lemma rank_limit (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    [NeZero r] (E : Fin r → Divisor X) (he : ∀ i, IntegralAmple π (E i))
    {d : ℕ} (hd' : 0 < d) (A : Fin r → Submodule k X.F)
    (ha : ∀ i, Generating (d • E i) (A i))
    (p : Fin r → ℕ) (h : ∀ i, 0 < p i) :
    Tendsto
      (fun m : ℕ => (Module.finrank k ((∏ i, A i ^ p i) ^ m : Submodule k X.F) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 (volume n (d • combine E p))) := by
  have hg : Generating (d • combine E p) (∏ i, A i ^ p i) := by
    unfold combine
    rw [Finset.smul_sum]
    simp_rw [smul_comm d]
    exact generating_product _ _ (fun i => (ha i).pow (h i)) _ Finset.univ_nonempty
  exact hg.growth hx hp hu hπ (volume_spec hx hu hπ hd ((ample_combine he h).multiple hd')).2

private lemma positive_volume_comparison (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (E F : Fin (r+1) → Divisor X) (he : ∀ i, IntegralAmple π (E i))
    (hf : ∀ i, IntegralAmple π (F i)) (ht : ∀ i : Fin r, F i.succ = E i.succ)
    {z : X.F} (hz : z ≠ 0) (hsec : IsSection (F 0 - E 0) ⊤ 1 z) :
    Multi.Positive n (fun p => volume n (combine F p) - volume n (combine E p)) := by
  obtain ⟨a,ha,hA⟩ := generating_multiple hx hu hπ E he
  obtain ⟨b,hb,hB⟩ := generating_multiple hx hu hπ F hf
  let d := a*b
  have hd' : 0 < d := Nat.mul_pos ha hb
  let A i := sections (d • E i) 1
  let B i := sections (d • F i) 1
  have hA' (i) : Generating (d • E i) (A i) := hA d hd' (dvd_mul_right _ _) i
  have hB' (i) : Generating (d • F i) (B i) := hB d hd' (dvd_mul_left _ _) i
  have hm (w : X.F) (hw : w ∈ A 0) : z^d * w ∈ B 0 := by
    have hz' : z^d ∈ sections (d • (F 0 - E 0)) 1 := by
      rw [section_scale]
      apply Submodule.subset_span
      simpa using section_power hsec d
    have h := sections_add _ _ (Submodule.mul_mem_mul hz' hw)
    rwa [smul_sub,sub_add_cancel] at h
  have hg := positive_product_difference A B (fun i => (hA' i).fg) (hB' 0).fg
    (fun i => by simp only [A,B,ht]) (pow_ne_zero d hz) hm _ _
    (rank_limit hx hp hu hπ hd E he hd' A hA')
    (rank_limit hx hp hu hπ hd F hf hd' B hB')
  refine (hg.scale (inv_nonneg.mpr (show 0 ≤ (d : ℝ)^n by positivity))).congr ?_
  intro p h
  rw [volume_scale hx hu hπ hd (ample_combine hf h) hd',
    volume_scale hx hu hπ hd (ample_combine he h) hd',← sub_mul,mul_comm (_ - _),
    inv_mul_cancel_left₀ (by positivity)]

private lemma diff_sub {E : Type*} [AddCommMonoid E] (f g : E → ℝ)
    (D : Fin n → E) (x : E) :
    diff (fun y => f y - g y) D x = diff f D x - diff g D x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [diff,ih,ih,diff,diff]
    abel

private lemma difference_value (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) [NeZero n] (I : IntersectionForm X n)
    (E : Fin n → Divisor X) (he : ∀ i, IntegralAmple π (E i)) :
    diff (volume n ∘ combine E) (fun i => Pi.single i 1) (fun _ => 1) = I.value E := by
  have hc : combine E ∘ (fun i => Pi.single i 1) = E := by
    funext i
    rw [Function.comp_apply,combine_single,one_smul]
  rw [diff_comp _ _ (combine_add E),hc]
  have hdiag (D : Divisor X) (h : IntegralAmple π D) :
      I.value (fun _ => D) = n.factorial * volume n D := by
    have hl := I.normalized D h.1 ⟨U,π,hu,hπ,h.2⟩
    have hh (m : ℕ) : hZero (m • D) = Module.finrank k (sections D m) := by
      rw [← section_scale]
      rfl
    simp only [hh] at hl
    exact tendsto_nhds_unique hl (by simpa only [mul_div_assoc] using
      ((volume_spec hx hu hπ I.dimension h).2.const_mul (n.factorial : ℝ)))
  have hs : Separate (IntegralAmple π) I.value := by
    intro D hd i x y h1 h2
    simpa using I.linear D i x y 1 (fun j => realCartier (hd j).1)
      (realCartier h1.1) (realCartier h2.1)
  have hbase := ample_combine he (p := fun _ => 1) (fun _ => Nat.one_pos)
  have h := diff_on (f := fun D => I.value (fun _ => D)) (g := fun D => n.factorial * volume n D)
    hdiag (fun _ _ => IntegralAmple.add) E he hbase
  rw [diff_diagonal (fun _ _ => IntegralAmple.add) hs he hbase,
    symSum_eq (I.symmetric E),diff_mul] at h
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') h).symm

private lemma integral_comparison (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (I : IntersectionForm X (r+1))
    (E F : Fin (r+1) → Divisor X) (he : ∀ i, IntegralAmple π (E i))
    (hf : ∀ i, IntegralAmple π (F i)) (ht : ∀ i : Fin r, F i.succ = E i.succ)
    {z : X.F} (hz : z ≠ 0) (hsec : IsSection (F 0 - E 0) ⊤ 1 z) :
    I.value E ≤ I.value F := by
  obtain ⟨M,hM,hp',heq⟩ := positive_volume_comparison hx hp hu hπ I.dimension E F he hf ht hz hsec
  let D : Fin (r+1) → Fin (r+1) → ℕ := fun i => Pi.single i 1
  let x : Fin (r+1) → ℕ := fun _ => 1
  have h := diff_congr (P := fun p => ∀ i, 0 < p i) heq
    (fun _ y h i => Nat.add_pos_left (h i) (y i)) D (x := x) (fun _ => Nat.one_pos)
  change diff (fun y => (volume (r+1) ∘ combine F) y - (volume (r+1) ∘ combine E) y) D x = _ at h
  simp only [diff_sub,D,x,difference_value hx hu hπ I F hf,difference_value hx hu hπ I E he,
    diff_diagonal (S := fun _ => True) (fun _ _ _ _ => trivial) hM
      (fun _ => trivial) trivial] at h
  exact sub_nonneg.mp (h.symm ▸ symSum_nonneg (S := fun _ => True) (fun B _ => hp' B)
    (D := D) (fun _ => trivial))

theorem integral_nonnegative (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (I : IntersectionForm X (r+1))
    (E : Fin r → Divisor X) (he : ∀ i, IntegralAmple π (E i))
    (J : Divisor X) (hj : Cartier J) {z : X.F} (hz : z ≠ 0) (hsec : IsSection J ⊤ 1 z) :
    0 ≤ I.value (Fin.cons J E) := by
  obtain ⟨A,hA,_⟩ := effectiveAmple hx hπ
  have ha : IntegralAmple π A := ⟨hA.1,ampleOfCartier hA⟩
  obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop (0 : ℕ)).and (ample_twists hx hu ha hj)).exists
  have h1 : ∀ i, IntegralAmple π (Fin.cons (α := fun _ => Divisor X) (d • A) E i) := by
    simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro (ha.multiple hd) he
  have h2 : ∀ i, IntegralAmple π (Fin.cons (α := fun _ => Divisor X) (J+d • A) E i) := by
    simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hd' he
  have h := integral_comparison hx hp hu hπ I _ _ h1 h2 (fun i => by simp) hz
    (by simpa using hsec)
  have hl := I.linear (Fin.cons (d • A) E) 0 J (d • A) 1 (fun i => realCartier (h1 i).1)
    (realCartier hj) (realCartier (ha.multiple hd).1)
  simp only [one_smul,one_mul,Fin.update_cons_zero] at hl
  rw [hl] at h
  exact nonneg_of_le_add_left h

end BCHM.Bounded.Comparison
end
