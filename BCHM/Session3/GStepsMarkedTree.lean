module

public import BCHM.GraphsSteps
public import BCHM.Session3.CharacterCharts
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Restrict the threshold supremum to marked points admitting a bad
character. The initial point of a failed chart may be replaced. After
a transition all earlier point ideals already vanish on the new floor,
so a replacement on that floor preserves the whole earlier history. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.MarkedTree
variable {k : Type u} [Field k] {T : Variety k} {X Y Z : Chart T}

def Live (Z : Chart T) : Prop := Z.Failed ∧ ∃ χ, BadCharacter Z χ

def Reach (Z X : Chart T) : Prop := Descendant Z X ∧ Live X

def top (Z : Chart T) (B : (T.F → ℝ) → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ X, Reach Z X ∧ s = threshold X B}

theorem Live.refl (h : Live X) : Reach X X := ⟨.refl,h⟩

theorem Reach.trans (h : Reach X Y) (h' : Reach Y Z) : Reach X Z :=
  ⟨h.1.trans h'.1,h'.2⟩

theorem Reach.step (h : Reach X Y) (he : Transition Y Z) (hz : Live Z) : Reach X Z :=
  ⟨h.1.tail ⟨he,hz.1⟩,hz⟩

/-- The point of a chart is deliberately the only part changed. -/
def atPoint (Z : Chart T) (w : Z.W.S) (h : IsClosed ({w} : Set Z.W.S))
    (hw : w ∈ Z.D.locus) : Chart T := { Z with w := w, closed := h, onFloor := hw }

/-- These inputs do not use any conclusion about towers. -/
structure Centres (T : Variety k) : Prop where
  failed (Z : Chart T) : Z.Failed → ¬ FiniteType T Z.C
  restore (Z : Chart T) : Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1
  residue (Z : Chart T) (f : T.F) (hf : f ∈ Z.A) : ∃ t : k, f - scalar T t ∈ Z.m
  unit (Z : Chart T) {f : T.F} (hf : f ∈ Z.A) (hm : f ∉ Z.m) : Z.v f = 0

theorem repoint [IsAlgClosed k] (hk : LargeConstants k)
    (H : Centres T) (hf : Z.Failed) :
    ∃ (w : Z.W.S) (h : IsClosed ({w} : Set Z.W.S)) (hw : w ∈ Z.D.locus),
      Live (atPoint Z w h hw) := by
  obtain ⟨χ,w,hχ,hbad,h,hw,hres⟩ := Session3.Descent.badCharacterProof hk Z (H.failed Z hf)
  exact ⟨w,h,hw,hf,χ,hχ,fun f hA => (hres f hA).trans
    ⟨fun h => ⟨hA,h⟩,fun h => h.2⟩,hbad⟩

theorem repoint_step [IsAlgClosed k] (hk : LargeConstants k)
    (H : Centres T) (ha : Transition X Y) (hf : Y.Failed) :
    ∃ (w : Y.W.S) (h : IsClosed ({w} : Set Y.W.S)) (hw : w ∈ Y.D.locus),
      Transition X (atPoint Y w h hw) ∧ Live (atPoint Y w h hw) := by
  obtain ⟨w,h,hw,hL⟩ := repoint hk H hf
  let U := atPoint Y w h hw
  obtain ⟨χ,hχ,hval,_⟩ := hL.2
  have hin : X.m ⊆ U.m := by
    intro f hf'
    by_contra hn
    have he := H.unit U (ha.1 hf'.1) hn
    by_cases hz : f = 0
    · subst f
      exact hn ⟨ha.1 hf'.1,0,not_isUnit_zero,by simp⟩
    exact (ha.2.2.2.1 f hf' hz).ne' he
  refine ⟨w,h,hw,⟨ha.1,Set.Subset.antisymm (fun _ hf' => ⟨hf'.1,hin hf'⟩) ?_,
    ha.2.2⟩,hL⟩
  rintro f ⟨hA,hm⟩
  obtain ⟨t,ht⟩ := H.residue X f hA
  have ht' := hin ht
  have hsub : f-scalar T t ∈ U.C := ((H.restore U).1 ▸ ht'.1 : f-scalar T t ∈
    {g ∈ U.C | 0 ≤ U.v g}).1
  have hconst : scalar T t ∈ U.C := by
    have hc : scalar T t ∈ U.A := by
      obtain ⟨F,hF⟩ := (chartBase U).1
      rw [hF]
      exact Subring.subset_closure (.inl ⟨t,rfl⟩)
    rw [(H.restore U).1] at hc
    exact hc.1
  have heq := (hχ.2 _ hsub _ hconst).1
  rw [sub_add_cancel,(hval _ hm.1).mpr hm,(hval _ ht'.1).mpr ht',hχ.1,zero_add] at heq
  simpa [← heq,scalar] using ht

private theorem denominator (Z : Chart T)
    (restore : Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1) (n : ℕ) :
    ∃ d : T.F, d ≠ 0 ∧ ∀ f ∈ Z.C, -(n:ℝ) ≤ Z.v f → d*f ∈ Z.A := by
  obtain ⟨f,_,hv⟩ := restore.2
  obtain ⟨y,hy,z,hz,hf⟩ := (chartBase Z).2 f
  have hf0 : f ≠ 0 := fun he => by simp [he,Chart.v,ord,Scheme.ord_zero] at hv
  have hz0 : z ≠ 0 := fun he => hf0 (by simp [hf,he])
  have hιz := (map_ne_zero Z.ι).mpr hz0
  have hιf := (map_ne_zero Z.ι).mpr hf0
  have hzy : 1 ≤ Z.v z := by
    rw [restore.1] at hy
    have h := hy.2
    rw [← (eq_div_iff hz0).mp hf,Chart.v,map_mul,ord,Scheme.ord_mul hιf hιz,Int.cast_add] at h
    change 0 ≤ Z.v f + Z.v z at h
    linarith
  refine ⟨z^n,pow_ne_zero _ hz0,fun g hg hle => ?_⟩
  by_cases hg0 : g = 0
  · rw [hg0,mul_zero]
    exact .inl (by simp)
  have hn := (map_ne_zero Z.ι).mpr hg0
  rw [restore.1]
  refine ⟨Or.inr fun P hP => ?_,?_⟩
  · rw [map_mul,map_pow,map_mul,map_pow]
    have hz' := (map_ne_zero Z.a.pull.symm).mpr hιz
    have hg' := (map_ne_zero Z.a.pull.symm).mpr hn
    rw [ord,Scheme.ord_mul (pow_ne_zero _ hz') hg',Scheme.ord_pow]
    have hv' : 0 ≤ ord P (Z.a.pull.symm (Z.ι z)) := by
      rcases hz with h|h
      · exact (hz' h).elim
      simpa using h P trivial
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) hv') ((hg.resolve_left hn) P hP)
  · rw [Chart.v,map_mul,map_pow,ord,Scheme.ord_mul (pow_ne_zero _ hιz) hn,Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast]
    change 0 ≤ (n:ℝ)*Z.v z + Z.v g
    linarith [mul_le_mul_of_nonneg_left hzy (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- A finite set of permitted functions, depending on the pole bound,
suffices for the entire pole module. -/
theorem pole_generators_of_restore (Z : Chart T)
    (restore : Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1) (n : ℕ) :
    ∃ F : Finset T.F, (F : Set T.F) ⊆ Z.C ∧ ∀ Y : Chart T, Z.A ⊆ Y.A →
      (F : Set T.F) ⊆ Y.A → ∀ f ∈ Z.C, -(n:ℝ) ≤ Z.v f → f ∈ Y.A := by
  letI := T.scalars
  obtain ⟨d,hd,h⟩ := denominator Z restore n
  obtain ⟨G,hG⟩ := (chartBase Z).1
  let A := Algebra.adjoin k (G : Set T.F)
  have hA : Z.A = (A : Set T.F) := by
    rw [hG]
    change (Subring.closure (Set.range (algebraMap k T.F) ∪ (G : Set T.F)) : Set T.F) = _
    rw [← Algebra.adjoin_eq_ring_closure]
    rfl
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite G.finite_toSet
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  let P : Set A := {x | x.val/d ∈ Z.C ∧ -(n:ℝ) ≤ Z.v (x.val/d)}
  obtain ⟨S,hS,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) P).mp
    (IsNoetherian.noetherian (Submodule.span A P))
  let F := S.image fun x => x.val/d
  refine ⟨F,?_,fun Y hle hF f hf hv => ?_⟩
  · rintro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (hS hz).1
  obtain ⟨E,hE⟩ := (chartBase Y).1
  let R := Subring.closure (Set.range (scalar T) ∪ (E : Set T.F))
  have hR : Y.A = (R : Set T.F) := hE
  rw [hR] at hle hF ⊢
  have hsub (x : A) (hx : x ∈ Submodule.span A (S : Set A)) : x.val/d ∈ R := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hF (Finset.mem_image_of_mem _ hx)
    | zero => simp
    | add x y _ _ h₁ h₂ =>
      change (x.val + y.val)/d ∈ R
      rw [add_div]; exact R.add_mem h₁ h₂
    | smul a x _ hx =>
      change (a.val*x.val)/d ∈ R
      rw [mul_div_assoc]
      exact R.mul_mem (hle (hA.symm ▸ (show a.val ∈ (A : Set T.F) from a.property))) hx
  let x : A := ⟨d*f,by rw [hA] at h;exact h f hf hv⟩
  have hx : x.val/d = f := by rw [show x.val = d*f from rfl,mul_comm,mul_div_cancel_right₀ _ hd]
  rw [← hx]
  exact hsub _ (by rw [← he];exact Submodule.subset_span (show x ∈ P by
    change x.val/d ∈ Z.C ∧ -(n:ℝ) ≤ Z.v (x.val/d)
    rw [hx];exact ⟨hf,hv⟩))

theorem pole_generators (H : Centres T) (Z : Chart T) (n : ℕ) :
    ∃ F : Finset T.F, (F : Set T.F) ⊆ Z.C ∧ ∀ Y : Chart T, Z.A ⊆ Y.A →
      (F : Set T.F) ⊆ Y.A → ∀ f ∈ Z.C, -(n:ℝ) ≤ Z.v f → f ∈ Y.A := by
  exact pole_generators_of_restore Z (H.restore Z) n

end BCHM.Graphs.MarkedTree
end
