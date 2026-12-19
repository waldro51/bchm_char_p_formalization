module

public import BCHM.Session2.ResolutionFanDesc
import BCHM.Session2.ResolutionProduct
import BCHM.Session5.JointStein
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.DirSupport
import BCHM.Session5.MovContractions
import BCHM.Session5.DesRestriction

/-! Contract the part of a crepant realization outside the prescribed
rays. A sum of the exceptional parts is ample on the joint factor,
and adding any one extra summand still gives an ample class. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FanBase
open Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}

theorem joint [IsAlgClosed k] {r : ℕ} (g : Modification X W)
    (hx : IsNormal X.S) (B : Fin r → Divisor X)
    (h : ∀ i, SemiampleQ g.f (B i)) :
    ∃ (T : Variety k) (a : Modification X T) (b : Modification T W),
      IsNormal T.S ∧ a.f ≫ b.f = g.f ∧ ∀ c : Fin r → ℝ, (∀ i, 0 < c i) →
      ∃ M : Divisor T, Ample b.f M ∧ PullsTo a M (∑ i, c i • B i) := by
  obtain ⟨T,f,q,L,hf,hq,hcomp,hr,ha'⟩ := Session5.semiampleStein g.projective hx B h
  have hbi : IsBirational (f ≫ q) := by rw [hcomp]; exact g.birational
  have : Surjective f := ⟨hf.2.2.1⟩
  have hq' := Resolution.birational_of_section f q hbi
  have hf' : IsBirational f := by
    have hη : genericPoint X.S ∈ genericPoints X.S := by rw [genericPoints_eq_singleton]; rfl
    have hi : f (genericPoint X.S) = genericPoint T.S := by
      refine IsGenericPoint.eq ?_ (genericPoint_spec T.S)
      simpa only [Set.image_univ,f.denseRange.closure_range] using
        (genericPoint_spec X.S).image f.continuous
    refine Resolution.generic_birational f hi ?_
    have h := hbi.isIso_stalkMap _ hη
    rw [Scheme.Hom.stalkMap_comp] at h
    have := hq'.isIso_stalkMap (f (genericPoint X.S))
      (by rw [genericPoints_eq_singleton, Set.mem_singleton_iff]; exact hi)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (q.stalkMap (f (genericPoint X.S))) _ _ h
  obtain ⟨a, rfl⟩ := Resolution.modification_of_birational f hf.1 hf'
  obtain ⟨b, rfl⟩ := Resolution.modification_of_birational q hq hq'
  exact ⟨T,a,b,hf.2.1,hcomp,fun c hc => Session5.amplePull a hq hf.2.1
    (ha' c hc) (Session5.restrictWeighted Finset.univ (fun i => (hr i).2) c)⟩

theorem isoCoheight {a : Modification Y X} (Q : Prime Y)
    (h : IsoAt a.f (a.f Q.val)) : Order.coheight (a.f Q.val) = 1 := by
  obtain ⟨U, hu, hi⟩ := h
  let y : (a.f ⁻¹ᵁ U).toScheme := ⟨Q.val, hu⟩
  calc
    _ = Order.coheight ((a.f ∣_ U) y) := by
      rw [← morphismRestrict_base_coe a.f U y]
      exact coheight_eq_of_isOpenImmersion U.ι
    _ = Order.coheight y := coheight_eq_of_isOpenImmersion (a.f ∣_ U)
    _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι).symm
    _ = 1 := Q.property


theorem contract [IsAlgClosed k] (F : Fan m) (E : Fin (m+1) → Prime Y)
    (hE : separated E) (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hY : QFactorial Y) (hX : QFactorial X) (S A : Prime X)
    (hs : PullsTo a S.divisor (first F E)) (ha : PullsTo a A.divisor (second F E)) :
    ∃ (T : Variety k) (g : Modification Y T) (q : Modification T X),
      IsNormal T.S ∧ g.f ≫ q.f = a.f ∧ (∀ i, Desc g (E i).divisor) ∧
      ∀ P : Prime Y, P ∉ Set.range E → IsoAt q.f (a.f P.val) := by
  obtain ⟨T,g,q,ht,he,h⟩ := joint a hy (part F E)
    (generated F E hE a hx hy hY S A (hX _ (primeIntegral S)) (hX _ (primeIntegral A)) hs ha)
  obtain ⟨H,hH,hp⟩ := h (fun _ => 1) (fun _ => one_pos)
  simp only [one_smul] at hp
  have hD : Desc g (∑ i, part F E i) := ⟨H,ampleReal hH,hp⟩
  have hpart (i : Fin (m+1)) : Desc g (part F E i) := by
    obtain ⟨M,hM,hm⟩ := h (fun j => 1 + if j = i then 1 else 0) (by
      intro j; split <;> norm_num)
    simp only [add_smul,one_smul,ite_smul,zero_smul,Finset.sum_add_distrib] at hm
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hm
    have hd : Desc g ((∑ j, part F E j) + part F E i) := ⟨M,ampleReal hM,hm⟩
    simpa only [add_sub_cancel_left] using hd.sub hD
  have hf := Desc.over hx ht he (realCartierOfFactorial hX _) hs
  have hs' := Desc.over hx ht he (realCartierOfFactorial hX _) ha
  refine ⟨T,g,q,ht,he,recover F E hf hs' hpart,fun P hP => ?_⟩
  have hn : PullsTo g (-H) (-(∑ i, part F E i)) := by
    simpa only [neg_one_smul,zero_add] using pullbackLinear g 0 _ 0 _ (NV.pullsZero g) hp (-1)
  have hle : 0 ≤ -(∑ i, part F E i) := neg_nonneg.mpr (Finset.sum_nonpos fun i _ =>
    nonpos F E hE i)
  let id := Modification.identity X
  have he' : g.f ≫ q.f = a.f ≫ id.f := by change _ = a.f ≫ 𝟙 _; rwa [Category.comp_id]
  have ho : (0 : Divisor Y) P = (-(∑ i, part F E i)) P := by
    simp [off F E P hP]
  rw [show a.f P.val = q.f (g.f P.val) by rw [← he]; rfl]
  exact (Directed.isoOfZeroOnGraph g a q id he' ht hx hy (NV.contractionOfModification q hx)
    (NV.contractionOfModification id hx) (by simpa only [neg_neg] using hH)
    (Scaling.ample_id hx realZero) hn (NV.pullsZero a) hle P ho).1

end BCHM.Comparison.FanBase
end
end
