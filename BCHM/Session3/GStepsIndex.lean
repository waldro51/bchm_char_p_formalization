module

public import BCHM.Session3.GStepsIndexBoundary
public import BCHM.Session3.GStepsIndexRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Adjunction on the normalization of a maximizing divisor and
localization of its adjoint equation at the generic point of the centre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Index
open Session4 Inversion
variable {k : Type u} [Field k] {X Y T C : Variety k} {p s : ℕ} {x : X.S}

open Scheme.IdealSheafData in
private theorem centre (f : T.S ⟶ X.S) (hp : ProjectiveOver f)
    (he : f (genericPoint T.S) = x) :
    ∃ (C : Variety k) (j : C.S ⟶ X.S) (π : T.S ⟶ C.S),
      IsClosedImmersion j ∧ j ≫ X.toSpec = C.toSpec ∧ j (genericPoint C.S) = x ∧
      ProjectiveOver π ∧ Function.Surjective π ∧ π ≫ j = f ∧
      topologicalKrullDim C.S = topologicalKrullDim (closure ({x} : Set X.S)) := by
  obtain ⟨C,j,hj,hc,him⟩ := NV.pointClosure x
  have := isProper_of_isProjectiveMorphism f hp.1
  have heq : Set.range f = Set.range j := by
    rw [him]
    refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr ⟨_,he⟩)
      f.isClosedMap.isClosed_range)
    rintro _ ⟨z,rfl⟩
    rw [← he]
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes z).map f.continuous)
  have hker : j.ker ≤ f.ker := by
    rw [← map_bot f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ,heq]
    exact j.range_subset_ker_support
  let π := IsClosedImmersion.lift j f hker
  have hπ : π ≫ j = f := IsClosedImmersion.lift_fac j f hker
  have hs : Function.Surjective π := by
    intro y
    obtain ⟨z,hz⟩ := heq.ge (Set.mem_range_self y)
    exact ⟨z,j.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply,hπ,hz])⟩
  have : Surjective π := ⟨hs⟩
  have hη : π (genericPoint T.S) = genericPoint C.S := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec C.S)
    simpa only [Set.image_univ,hs.denseRange.closure_range] using
      (genericPoint_spec T.S).image π.continuous
  have hproj : ProjectiveOver π :=
    ⟨IsProjectiveMorphism.of_comp π j (by rw [hπ];exact hp.1),
      by rw [← hj.2,← Category.assoc,hπ,hp.2]⟩
  exact ⟨C,j,π,hc,hj.2,by rw [← hη,← Scheme.Hom.comp_apply,hπ,he],hproj,hs,hπ,
    (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr him)).isHomeomorph.topologicalKrullDim_eq⟩

private theorem dimension_fibre {Z : Variety C.F}
    (hd : Order.coheight x = s+1)
    (ht : topologicalKrullDim X.S = topologicalKrullDim T.S + 1)
    (hc : topologicalKrullDim C.S = topologicalKrullDim (closure ({x} : Set X.S)))
    (hz : topologicalKrullDim T.S = topologicalKrullDim Z.S + topologicalKrullDim C.S) :
    topologicalKrullDim Z.S = s := by
  obtain ⟨m,hm⟩ := dimensionNatural C
  obtain ⟨n,hn⟩ := dimensionNatural Z
  rw [dimensionAt X x,hd,← hc,hz,hm,hn] at ht
  have h : m+(s+1) = n+m+1 := by exact_mod_cast ht
  rw [hn,show n = s by omega]

private theorem residue_canonical {P : Prime Y} {N : PrimeNormalization P}
    {K : Divisor Y} {L : Divisor N.T} (h : ResiduePair N K L) : IsCanonical L := by
  obtain ⟨d,_,_,_,_,_,-,-,-,-,-,hL⟩ := h
  exact ⟨d,hL.1,_,hL.2.1,hL.2.2⟩

/-- Assemble the index equation using two adjunction inputs. The
ordinary fibre may be inseparable over the function field of the centre. -/
theorem assemble [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hn : IsNormal X.S)
    (K B G : Divisor X) (hk : IsCanonical K) (he : 0 ≤ B) (hr : RationalDiv B)
    (hc : QCartier (K+B)) (V : Set X.F) (hs : LinearSystem G V)
    (x : X.S) (h : Component (BaseSet G V) x) (s : ℕ) (hs' : 0 < s)
    (hd : Order.coheight x = s+1) (g : Modification Y X) (D : Divisor Y)
    (hg : GraphModel G V g D) (P : Prime Y) (hx : g.f P.val = x) (hw : 0 < D P)
    (t : ℚ) (ht : LogDiscrepancy g K B P ((t:ℝ)*D P))
    (hm : ∀ E : Prime Y, g.f E.val = x → 0 < D E → ∀ d,
      LogDiscrepancy g K B E d → d ≤ (t:ℝ)*D E)
    (cover : ∀ S : Closeds X.S, x ∉ S →
      ∃ E : Divisor X, Cartier E ∧ 0 ≤ E ∧ x ∉ support E ∧ (S : Set X.S) ⊆ support E)
    (ordinary : ∀ {T C : Variety k} (π : T.S ⟶ C.S), IsNormal T.S → ProjectiveOver π →
      Function.Surjective π → ∃ (Z : Variety C.F) (i : Z.S ⟶ T.S),
        IsNormal Z.S ∧ IsHProjective Z.toSpec ∧
        IsPullback i Z.toSpec π (C.S.fromSpecStalk (genericPoint C.S)) ∧
        Function.Injective i ∧ i (genericPoint Z.S) = genericPoint T.S ∧
        topologicalKrullDim T.S = topologicalKrullDim Z.S + topologicalKrullDim C.S)
    (eff : ∀ K B : Divisor Y, IsCanonical K → 0 ≤ B → RationalDiv B →
      B P = 0 → QCartier (K+P.divisor+B) → ∀ N : PrimeNormalization P,
        ∃ L Θ, IsDifferent N K B L Θ ∧ 0 ≤ Θ)
    (dual : ∀ {T C : Variety k}, IsNormal T.S → ∀ π : T.S ⟶ C.S, ProjectiveOver π →
      DenseRange π → ∀ (Z : Variety C.F) (i : Z.S ⟶ T.S),
      IsPullback i Z.toSpec π (C.S.fromSpecStalk (genericPoint C.S)) →
      topologicalKrullDim Z.S = s → ∀ K : Divisor T, IsCanonical K →
        ∃ L : Divisor Z, DualityTest s L ∧
          ∀ (P : Prime Z) (Q : Prime T), i P.val = Q.val → L P = K Q) :
    ∃ (C : Variety k) (i : C.S ⟶ X.S), IsClosedImmersion i ∧ i ≫ X.toSpec = C.toSpec ∧
      i (genericPoint C.S) = x ∧ ∃ (Z : Variety C.F) (L M Θ : Divisor Z),
        IsNormal Z.S ∧ IsHProjective Z.toSpec ∧ topologicalKrullDim Z.S = s ∧
        DualityTest s L ∧ GeneratedAmple M ∧ 0 ≤ Θ ∧
        ∃ m : ℕ, 0 < m ∧ LinEq (m • (L+Θ+(t:ℝ) • M)) 0 := by
  obtain ⟨N,hν,_,hdim⟩ := normalizeFloor P
  obtain ⟨H,M,hH,hM,ha,hpos,hmP,hgen⟩ := free_graph_part hn hs hg P
  obtain ⟨J,hJ,hamp,hfree⟩ := moving_part N hg.1 ha hpos hmP hgen
  obtain ⟨K',A,F,hK',hF,hFr,hFP,hq,hA,heq⟩ :=
    make_boundary hn he hc hs h hg hx ht hm cover
  obtain ⟨L,Θ,⟨-,K'',⟨u,hu⟩,hres,hr⟩,hΘ⟩ := eff K' F hK' hF hFr hFP hq N
  have hpr := add_proper hr hJ (t:ℝ)
  have hz : (K''+P.divisor+F+(t:ℝ) • M) P = 0 := by
    have hm : M P = 0 := by_contra fun hne => hmP (support_of_coeff hne)
    rw [Finsupp.add_apply,adjoint_zero hg.1 N hres hFP,Finsupp.smul_apply,hm,smul_zero,zero_add]
  have hrel := equation_over_centre N hn hg.1 hx (scale_sum hc hH t)
    (pullbackLinear _ _ _ _ _ hA hM _) hz hu.1 (by
      intro Q hQ
      have h1 := hu.2 Q
      have h2 := heq Q hQ
      simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h1 h2 ⊢
      linarith only [h1,h2]) hpr
  have hv : ProjectiveOver (N.ν ≫ g.f) :=
    ⟨IsProjectiveMorphism.comp hν.1 g.projective.1,
      by rw [Category.assoc,g.projective.2,hν.2]⟩
  obtain ⟨C,j,π,hcl,hj,hxj,hπ,hsπ,hfac,hc⟩ :=
    centre _ hv (by rw [Scheme.Hom.comp_apply,(generic_prime N).1,hx])
  obtain ⟨Z,i,hz,hpZ,hcart,-,hη,hZ⟩ := ordinary π N.normal hπ hsπ
  have hdZ := dimension_fibre hd (by rw [← dimensionOfModification g]; exact hdim) hc hZ
  have hdual := dual N.normal π hπ hsπ.denseRange Z i hcart hdZ L (residue_canonical hres)
  obtain ⟨L',J',Θ',hd',hJ',hΘ',hl⟩ :=
    on_normalization i hpZ hη hcart hfac hxj hdual hamp hfree hΘ hrel
  exact ⟨C,j,hcl,hj,hxj,Z,L',J',Θ',hz,hpZ,hdZ,hd',hJ',hΘ',hl⟩

end BCHM.Graphs.Index
end
