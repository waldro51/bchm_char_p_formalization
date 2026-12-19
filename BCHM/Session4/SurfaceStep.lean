module

public import BCHM.Session4.SurfaceLift
public import BCHM.Session4.DirRepresentative
public import BCHM.Session4.StageRestrict
public import BCHM.Session5.TrivialClosed
public import BCHM.Session5.DesSlicing
public import BCHM.Session5.AmpleSums
public import BCHM.Session5.Vertices
public import BCHM.Session5.Box
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Applications
open Session1 NV.Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {n : ℕ}

theorem pullPolarization (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {f : Y.S ⟶ X.S} (hf : ProjectiveOver f) [AlgebraicGeometry.IsFinite f]
    {H : Divisor X} (hh : Cartier H) (ha : AbsAmple H) :
    ∃ G, Cartier G ∧ AbsAmple G ∧ Restricts f H G := by
  obtain ⟨U,π,hu,hπ,hA⟩ := ha
  obtain ⟨m,hm,hm'⟩ := Session5.ampleMultiple (Session5.ratOfQC
    (D := H) ⟨1,one_pos,by rwa [one_smul]⟩) hA
  obtain ⟨G,hG⟩ := restrictCartier_exists hx f hh
  refine ⟨G,hG.2.1,⟨U,f ≫ π,hu,⟨IsProjectiveMorphism.comp hf.1 hπ.1,
    by rw [Category.assoc,hπ.2,hf.2]⟩,?_⟩,cartierRes hG⟩
  have h := ampleOfCartier (Directed.ample_finite_cartier hx hy hm' (restrict_nat hG m))
  have he := Session5.scaleAmple h (inv_pos.mpr (Nat.cast_pos.mpr hm : (0:ℝ) < m))
  rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at he

/-- Insert the first copy of the polarizing divisor in the first slot. -/
theorem pairLeading (I : IntersectionForm X (n+2+1)) (H A B : Divisor X) :
    I.value (Fin.cons H (Fin.cons A (Fin.cons B (fun _ => H)))) = I.pair H A B := by
  let T : Fin (n+2+1) → Divisor X := Fin.cons H (Fin.cons A (Fin.cons B (fun _ => H)))
  let j₂ := (0 : Fin (n+1)).succ.succ
  have he : T ∘ Equiv.swap 0 j₂ = Fin.cons B (Fin.cons A (fun _ => H)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change T (Equiv.swap 0 j₂ 0) = B
      rw [Equiv.swap_apply_left]
      rfl
    refine Fin.cases ?_ (fun t => ?_) j
    · have h0 : (0 : Fin (n+2)).succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : (0 : Fin (n+2)).succ ≠ j₂ := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h).symm
      change T (Equiv.swap 0 j₂ (0 : Fin (n+2)).succ) = A
      rw [Equiv.swap_apply_of_ne_of_ne h0 h2]
      rfl
    refine Fin.cases ?_ (fun s => ?_) t
    · change T (Equiv.swap 0 j₂ j₂) = H
      rw [Equiv.swap_apply_right]
      rfl
    have h₁ : s.succ.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h₂ : s.succ.succ.succ ≠ j₂ := fun h =>
      Fin.succ_ne_zero _ (Fin.succ_inj.mp (Fin.succ_inj.mp h))
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂,T]
  have h := (I.symmetric T (Equiv.swap 0 j₂)).symm
  rw [he] at h
  exact h.trans (I.pair_comm H B A)

/-- The slice is taken with multiplicity one. Its normalization computes the
polarized pairing for any representatives of the two restricted divisors. -/
theorem cutPairing (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2+1)) (M : ∀ P : Prime X, Slice P (n+2))
    {P : Prime X} {m : ℕ} {H A B : Divisor X} (hh : Cartier H)
    (hc : LinEq P.divisor (m • H))
    {G D E : Divisor (M P).Y} (hg : Restricts (M P).f H G)
    (hd : Restricts (M P).f A D) (he : Restricts (M P).f B E) :
    (M P).form.pair G D E = m * I.pair H A B := by
  let T : Fin (n+2) → Divisor X := Fin.cons A (Fin.cons B (fun _ => H))
  let S : Fin (n+2) → Divisor (M P).Y := Fin.cons D (Fin.cons E (fun _ => G))
  have hr (i : Fin (n+2)) : Restricts (M P).f (T i) (S i) := by
    refine Fin.cases hd (fun j => ?_) i
    exact Fin.cases he (fun _ => hg) j
  have ht (i) := (realRes (hr i)).1
  obtain ⟨t,ht'⟩ := hc
  have ht₀ := realCartier (BPF.cartierPrincipal ht')
  have hn := mixedZeroClosed hx hp I ⟨ht₀,fun C => BPF.degreePrincipal hx C ht'⟩ T ht
  have hc' : RCartier P.divisor := by
    simpa only [Nat.cast_smul_eq_nsmul,sub_add_cancel] using
      realAdd ht₀ (realSmul (realCartier hh) (m:ℝ))
  have hc₁ : I.value (Fin.cons P.divisor T) = m * I.pair H A B := by
    have hT : ∀ i : Fin (n+2+1), RCartier ((Fin.cons H T : Fin (n+2+1) → Divisor X) i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact realCartier hh
      · rw [Fin.cons_succ]; exact ht j
    have h := I.linear (Fin.cons H T) 0 _ _ (m:ℝ) hT ht₀ (realCartier hh)
    simp only [Fin.update_cons_zero,Nat.cast_smul_eq_nsmul,sub_add_cancel,hn,zero_add] at h
    exact h.trans (congrArg ((m:ℝ) * ·) (pairLeading I H A B))
  rw [mixedSliceWith hx hp I M hc' T ht (fun Q i => trace hx (M Q).f (T i))
    (fun _ i => trace_spec hx _ (ht i))] at hc₁
  simp only [Prime.divisor,Finsupp.support_single_ne_zero _ one_ne_zero,Finset.sum_singleton,
    Finsupp.single_eq_same,one_mul] at hc₁
  exact (trace_congr hx (M P).normal (M P).proj (M P).form hr
    (fun i => trace_spec hx _ (ht i))).trans hc₁

end BCHM.Applications
end
end
