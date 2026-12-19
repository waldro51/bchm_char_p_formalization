module

public import BCHM.Session5.DesLinearPull
public import BCHM.Session5.DesSlope
public import BCHM.Session1.IntersectionOrder
public import BCHM.Session1.DegreeExtension
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Intersection forms over a possibly imperfect field. The section
growth construction and projection formula use the full field degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ}

abbrev PolarizedBy (H : Divisor X) := IntegralAmple (U := specBase k) X.toSpec H

lemma specIso (k : Type u) [Field k] : IsIso (specBase k).toSpec :=
  inferInstanceAs (IsIso (𝟙 _))

lemma abs_of_polar (hp : IsHProjective X.toSpec) {H : Divisor X}
    (h : PolarizedBy H) : AbsAmple H :=
  ⟨specBase k,X.toSpec,specIso k,overSpec X hp,h.2⟩

lemma sectionRank (H : Divisor X) (m : ℕ) :
    hZero (m • H) = Module.finrank k (sections H m) := by
  rw [← section_scale]
  rfl

lemma formOfDim (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) : Nonempty (IntersectionForm X n) := by
  obtain ⟨v,hs,hl,hv⟩ := intersection_data hx hp (specIso k) (overSpec X hp) hd
  refine ⟨⟨hd,v,hs,fun A i D G c _ _ _ => hl i A D G c,fun H hc ha => ?_⟩⟩
  simp_rw [sectionRank]
  exact hv H ⟨hc,ample_at_point _ (specIso k) ha⟩

lemma normalized (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X n) :
    Degree.Normalized (U := specBase k) X.toSpec I.value := by
  refine ⟨I.linear,I.symmetric,fun H h => ?_⟩
  have ht := I.normalized H h.1 (abs_of_polar hp h)
  simp_rw [sectionRank] at ht
  exact tendsto_nhds_unique ht (by simpa only [mul_div_assoc] using
    ((volume_spec hx (specIso k) (overSpec X hp) I.dimension h).2.const_mul (n.factorial : ℝ)))

lemma projection (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hp : IsHProjective X.toSpec) (hq : IsHProjective Y.toSpec)
    (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (f : Y.S ⟶ X.S) (hk : f ≫ X.toSpec = Y.toSpec)
    (e : X.F →+* Y.F) (he : Degree.Compatible f e)
    (hf : letI := e.toAlgebra; Module.Finite X.F Y.F)
    (A : Fin n → Divisor X) (B : Fin n → Divisor Y)
    (hr : ∀ i, Restricts f (A i) (B i)) :
    letI := e.toAlgebra
    J.value B = (Module.finrank X.F Y.F : ℝ) * I.value A := by
  let := e.toAlgebra
  have : Module.Finite X.F Y.F := hf
  have : IsScalarTower k X.F Y.F := IsScalarTower.of_algebraMap_eq
    (fun x => (he.scalars hk x).symm)
  exact Degree.projection hx hy hp hq (specIso k) (overSpec X hp) (overSpec Y hq)
    I.dimension J.dimension (normalized hx hp I) (normalized hy hq J) he A B hr

def trace (hx : IsNormal X.S) (f : Y.S ⟶ X.S) (D : Divisor X) : Divisor Y :=
  if h : RCartier D then (takeRes hx f h).choose else 0

lemma trace_spec (hx : IsNormal X.S) (f : Y.S ⟶ X.S) {D : Divisor X} (hd : RCartier D) :
    Restricts f D (trace hx f D) := by
  rw [trace,dite_eq_left hd]
  exact (takeRes hx f hd).choose_spec

lemma trace_real (hx : IsNormal X.S) (f : Y.S ⟶ X.S) {D : Divisor X} (hd : RCartier D) :
    RCartier (trace hx f D) := (realRes (trace_spec hx f hd)).2

lemma trace_congr (hx : IsNormal X.S) (hy : IsNormal Y.S) (hq : IsHProjective Y.toSpec)
    (J : IntersectionForm Y n) {f : Y.S ⟶ X.S} {A : Fin n → Divisor X}
    {B C : Fin n → Divisor Y} (hb : ∀ i, Restricts f (A i) (B i))
    (hc : ∀ i, Restricts f (A i) (C i)) : J.value B = J.value C := by
  have h (i) : Restricts (𝟙 Y.S) (C i) (B i) :=
    through hx (hc i) (by rw [Category.id_comp];exact hb i)
  have he : Degree.Compatible (𝟙 Y.S) (algebraMap Y.F Y.F) := by
    unfold Degree.Compatible
    change _ = Spec.map (𝟙 (CommRingCat.of Y.F)) ≫ _
    rw [Spec.map_id,Category.id_comp,Category.comp_id]
  have ht := Degree.projection hy hy hq hq (specIso k) (overSpec Y hq) (overSpec Y hq)
    J.dimension J.dimension (normalized hy hq J) (normalized hy hq J) he C B h
  simpa using ht

lemma trace_linear (hx : IsNormal X.S) (hy : IsNormal Y.S) (hq : IsHProjective Y.toSpec)
    (J : IntersectionForm Y n) (f : Y.S ⟶ X.S) :
    Degree.LinearSlots (fun A => J.value (trace hx f ∘ A)) := by
  intro A i D G c ha hd hg
  let Z := trace hx f
  have hz : ∀ j, Restricts f (Function.update A i (D+c • G) j)
      (Function.update (Z ∘ A) i (Z D + c • Z G) j) := by
    intro j
    by_cases hj : j = i
    · rw [hj,Function.update_self,Function.update_self]
      exact restrictLinear (trace_spec hx f hd) (trace_spec hx f hg) c
    rw [Function.update_of_ne hj,Function.update_of_ne hj]
    exact trace_spec hx f (ha j)
  have hz' (j) := (realRes (hz j)).1
  have he := trace_congr hx hy hq J (B := trace hx f ∘ Function.update A i (D+c • G))
    (fun j => trace_spec hx f (hz' j)) hz
  dsimp only
  rw [he,
    J.linear (Z ∘ A) i (Z D) (Z G) c (fun j => trace_real hx f (ha j)) (trace_real hx f hd)
      (trace_real hx f hg),Function.comp_update,Function.comp_update]

end BCHM.NV.Increment
end

/-! Polarization over the ample cone, followed by extension in every
slot to real Cartier divisors. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

lemma polarizedExists (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) :
    ∃ A : Divisor X, PolarizedBy A := by
  obtain ⟨A,ha,_⟩ := effectiveAmple hx (overSpec X hp)
  exact ⟨A,ha.1,ampleOfCartier ha⟩

theorem extend_zero (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (v : (Fin n → Divisor X) → ℝ) (hl : Degree.LinearSlots v)
    (hs : ∀ A, ∀ e : Equiv.Perm (Fin n), v (A ∘ e) = v A)
    (h : ∀ A, PolarizedBy A → v (fun _ => A) = 0)
    (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) : v A = 0 := by
  obtain ⟨L,hL⟩ := polarizedExists hx hp
  have hsep : Polar.Separate PolarizedBy v := by
    intro T hT i D E hd he
    simpa only [one_smul,one_mul] using hl T i D E 1
      (fun j => realCartier (hT j).1) (realCartier hd.1) (realCartier he.1)
  have hadd : ∀ D E : Divisor X, PolarizedBy D → PolarizedBy E → PolarizedBy (D+E) :=
    fun _ _ a b => a.add b
  have basic (T : Fin n → Divisor X) (ht : ∀ i, PolarizedBy (T i)) : v T = 0 := by
    have hd := diff_on (f := fun z => v (fun _ => z)) (g := fun _ => 0) h hadd T ht hL
    have hz (r : ℕ) (P : Fin r → Divisor X) (x) :
        Polar.diff (fun _ => 0) P x = 0 := by
      induction r generalizing x with
      | zero => rfl
      | succ r ih => rw [Polar.diff,ih,ih,sub_zero]
    rw [Polar.diff_diagonal hadd hsep ht hL,Polar.symSum_eq (hs T),hz] at hd
    exact (mul_eq_zero.mp hd).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have aux (s : Finset (Fin n)) (T : Fin n → Divisor X)
      (ht : ∀ i, RCartier (T i)) (ht' : ∀ i ∉ s, PolarizedBy (T i)) : v T = 0 := by
    induction s using Finset.induction_on generalizing T with
    | empty => exact basic T (fun j => ht' j (by simp))
    | @insert i s hi ih =>
      let g := fun D => v (Function.update T i D)
      have hg (D E : Divisor X) (t : ℝ) (hd : RCartier D) (he : RCartier E) :
          g (D + t • E) = g D + t * g E := hl T i D E t ht hd he
      have ha (D : Divisor X) (hd : PolarizedBy D) : g D = 0 := by
        apply ih
        · intro j
          by_cases hj : j = i
          · rw [hj,Function.update_self];exact realCartier hd.1
          rw [Function.update_of_ne hj];exact ht j
        intro j hj
        by_cases he : j = i
        · rw [he,Function.update_self];exact hd
        rw [Function.update_of_ne he];exact ht' _ (by simp [he,hj])
      have hc (D : Divisor X) (hd : Cartier D) : g D = 0 := by
        obtain ⟨m,hp,hm⟩ := ((eventually_gt_atTop 0).and
          (ample_twists hx (specIso k) hL hd)).exists
        have he := hg D _ 1 (realCartier hd) (realCartier (hL.multiple hp).1)
        rw [one_smul,ha _ hm,ha _ (hL.multiple hp),mul_zero,add_zero] at he
        exact he.symm
      obtain ⟨r,c,M,hM,he⟩ := ht i
      have hm (u : Finset (Fin r)) : g (∑ a ∈ u,c a • M a) = 0 := by
        induction u using Finset.induction_on with
        | empty => simpa using hc _ (restrict_zero (𝟙 X.S)).1
        | @insert a u ha ih =>
          rw [Finset.sum_insert ha,add_comm,
            hg _ _ _ (realSum _ _ fun j => realSmul (realCartier (hM j)) _)
              (realCartier (hM a)),hc _ (hM a),ih,mul_zero,add_zero]
      have h' : g (T i) = 0 := he.symm ▸ hm Finset.univ
      simpa only [g,Function.update_eq_self] using h'
  exact aux Finset.univ A ha (by simp)

end BCHM.NV.Increment
end
