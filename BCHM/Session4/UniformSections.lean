module

public import BCHM.Session4.SectionVanish
import all BCHM.Session1.BBVeryAmple
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session4
open BB
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {s z : X.F} {U : X.S.Opens}

theorem extraFactor (hs : Chart H s U) (n : ℕ) (hz : IsSection (n • H) ⊤ 1 z) :
    IsSection ((n+1) • H) ⊤ 1 (z*s) ∧
      ∀ x, GeneratesAt ((n+1) • H) 1 (z*s) x → x ∈ U := by
  by_cases h0 : z = 0
  · rw [h0,zero_mul]
    exact ⟨Or.inl rfl,fun _ h => (h.1 rfl).elim⟩
  have h₁ (P : Prime X) := (unroundedSectionTest _ _ _ _ h0).mp hz P trivial
  have h₂ (P : Prime X) := (unroundedSectionTest _ _ _ _ hs.1).mp hs.2.1 P trivial
  have h₃ (P : Prime X) : (ord P (z*s) : ℝ) + (↑(1:ℕ) : ℝ) * ((n+1) • H) P =
      ((ord P z : ℝ) + (↑(1:ℕ) : ℝ) * (n • H) P) +
      ((ord P s : ℝ) + (↑(1:ℕ) : ℝ) * H P) := by
    rw [ord,Scheme.ord_mul h0 hs.1,Int.cast_add,add_smul,one_smul,Finsupp.add_apply]
    unfold ord
    ring
  refine ⟨(unroundedSectionTest _ _ _ _ (mul_ne_zero h0 hs.1)).mpr fun P _ => by
    rw [h₃]; exact add_nonneg (h₁ P) (h₂ P),?_⟩
  rintro x ⟨_,V,hv,h⟩
  apply (hs.2.2.2 x).mpr
  refine ⟨hs.1,V,hv,fun P hp => ?_⟩
  linarith [h₁ P,h₂ P,(h₃ P).symm.trans (h P hp)]

theorem uniformExtension [Nonempty U] (hs : Chart H s U)
    (S : Set Γ(X.S,U)) (hf : S.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ S, IsSection (n • H) ⊤ 1 (X.S.germToFunctionField U a * s^n) ∧
      ∀ x, GeneratesAt (n • H) 1 (X.S.germToFunctionField U a * s^n) x → x ∈ U := by
  have h (a : Γ(X.S,U)) : ∀ᶠ n : ℕ in atTop,
      IsSection (n • H) ⊤ 1 (X.S.germToFunctionField U a * s^n) := by
    by_cases ha : a = 0
    · exact Eventually.of_forall fun n => Or.inl (by simp [ha])
    exact BB.extendChart hs ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U)).mpr ha)
      ⟨a,rfl⟩
  obtain ⟨n,hn⟩ := (hf.eventually_all.mpr fun a _ => h a).exists
  refine ⟨n+1,Nat.succ_pos _,fun a ha => ?_⟩
  rw [pow_succ,← mul_assoc]
  exact extraFactor hs n (hn a ha)

/-- Enlarge a finite system of functions generating the maximal ideal
at x. Every function extends to a section vanishing on Z and every point
off Z and x is in the generation locus of an extended section. -/
theorem extendSystem (hx : IsNormal X.S) (ha : AffineSystem H)
    (hs : Chart H s U) (x : U) (hc : IsClosed ({x.val} : Set X.S))
    (Z : Set X.S) (hz : IsClosed Z) (hu : ∀ y ∈ U, y ∉ Z)
    (S : Set Γ(X.S,U)) (hf : S.Finite)
    (hm : Ideal.span S = (hs.2.2.1.primeIdealOf x).asIdeal) :
    letI : Nonempty U := ⟨x⟩
    ∃ (n : ℕ) (T : Set Γ(X.S,U)), 0 < n ∧ T.Finite ∧ S ⊆ T ∧ Ideal.span T = Ideal.span S ∧
      (∀ a ∈ T, IsSection (n • H) ⊤ 1 (X.S.germToFunctionField U a * s^n) ∧
        ∀ y ∈ Z, ¬ GeneratesAt (n • H) 1 (X.S.germToFunctionField U a * s^n) y) ∧
      ∀ y ∉ Z, y ≠ x.val → ∃ a ∈ T, GeneratesAt (n • H) 1 (X.S.germToFunctionField U a * s^n) y := by
  letI : Nonempty U := ⟨x⟩
  let O : X.S.Opens := ⟨(Z ∪ {x.val})ᶜ,(hz.union hc).isOpen_compl⟩
  obtain ⟨d,r,t,V,hd,ht,hV,hc'⟩ := prescribedBase hx ha O
  obtain ⟨n,hn,h⟩ := uniformExtension (hs.power hd) S hf
  let M := n*d
  have ht' (i) : Chart (M • H) (t i ^ n) (V i) := by
    rw [show M = n*d from rfl,mul_smul]
    exact (ht i).power hn
  have hM := Nat.mul_pos hn hd
  choose a he using fun i => affineRepresentative hx (hs.power hM) (ht' i).2.1
  refine ⟨M,S ∪ Set.range a,hM,hf.union (Set.finite_range a),Set.subset_union_left,?_,?_,?_⟩
  · refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono Set.subset_union_left)
    rintro b (hb | ⟨i,rfl⟩)
    · exact Ideal.subset_span hb
    rw [hm]
    apply not_not.mp
    intro hnot
    have hh := (chartGeneration hx (hs.power hM) (he i) x).mpr hnot
    exact hV i (((ht' i).2.2.2 x.val).mpr hh) (Or.inr rfl)
  · rintro b (hb | ⟨i,rfl⟩)
    · rw [show M = n*d from rfl,mul_smul,mul_comm n d,pow_mul]
      exact ⟨(h b hb).1,fun y hy hg => hu y ((h b hb).2 y hg) hy⟩
    rw [he]
    exact ⟨(ht' i).2.1,fun y hy hg => hV i (((ht' i).2.2.2 y).mpr hg) (Or.inl hy)⟩
  intro y hy hne
  obtain ⟨i,hi⟩ := hc' y (fun e => e.elim hy hne)
  exact ⟨a i,Or.inr (Set.mem_range_self i),by rw [he]; exact ((ht' i).2.2.2 y).mp hi⟩

end BCHM.Session4
end
