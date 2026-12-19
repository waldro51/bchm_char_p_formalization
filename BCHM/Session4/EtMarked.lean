module

public import BCHM.Session4.DirLow
public import BCHM.Session4.StageIdeal
import BCHM.Session4.NonLocus
import BCHM.Applications
import BCHM.Session4.ExResolvedBoundary
import BCHM.Session4.Strict
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.Subboundary

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4.EtaleChange

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

/-- Enlarge the open in a dlt witness so that it contains the generic point. -/
theorem dltOpen {K B : Divisor X} (h : Dlt K B) :
    ∃ V : X.S.Opens, genericPoint X.S ∈ V ∧ (∀ x ∈ V, SNCAt B x) ∧
      ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X) (E : Prime W),
        LogDiscrepancy a K B E 0 → a.f E.val ∈ V := by
  obtain ⟨V,hV,hz⟩ := h.2
  obtain ⟨U,hU,hreg⟩ := Applications.regularLocus X
  let Z : Closeds X.S := ⟨support B,supportClosed B⟩
  refine ⟨V ⊔ (U ⊓ Z.compl),Or.inr ⟨hU,Session3.genericOutside B⟩,?_,
    fun W hw a E he => Or.inl (hz W hw a E he)⟩
  intro x hx
  rcases hx with hx|⟨hx,hout⟩
  · exact hV x hx
  have hr := (hreg x).mp hx
  letI := hr
  let R := X.S.presheaf.stalk x
  obtain ⟨s, hcard, hspan⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)
    ).exists_span_finset_card_eq_spanFinrank
  let t : Fin s.card → R := fun i => (s.equivFin.symm i).val
  have he : Set.range t = (s : Set R) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact (s.equivFin.symm i).property
    · intro hy
      exact ⟨s.equivFin ⟨y,hy⟩,by simp [t]⟩
  have noPrime (P : {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus}) : False :=
    hout (Set.mem_iUnion₂.mpr ⟨P.val,Finsupp.mem_support_iff.mpr P.property.1,P.property.2⟩)
  refine ⟨hr,s.card,t,?_,?_,fun P => (noPrime P).elim,?_,?_⟩
  · change ringKrullDim R = _
    rw [hcard,IsRegularLocalRing.spanFinrank_maximalIdeal]
  · rw [he]
    exact hspan
  · intro P
    exact (noPrime P).elim
  · intro P
    exact (noPrime P).elim

/-- Adjoining a closed subset away from a point leaves the strict
crossing equation at that point unchanged. -/
theorem strictSupAway (Z C : Closeds X.S) (x : X.S) (hx : x ∉ C)
    (h : StrictAt X.S Z x) : StrictAt X.S (Z ⊔ C) x := by
  obtain ⟨hr,A,hA,n,t,J,hd,hs,he⟩ := h
  have ht := (IdealSheafData.stalk_eq_top_iff_notMem_support
    (Scheme.IdealSheafData.vanishingIdeal C) x).mpr
    (by change x ∉ ((Scheme.IdealSheafData.vanishingIdeal C).support : Set X.S)
        rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal])
  have hl : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Z ⊔ C)) x =
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal Z) x ⊓
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal C) x := by
    rw [Scheme.IdealSheafData.vanishingIdeal_sup]
    simp_rw [IdealSheafData.stalk_eq_map_germ _ x A hA]
    exact @IsLocalization.map_inf _ _ (A.2.primeIdealOf ⟨x,hA⟩).asIdeal.primeCompl
      (X.S.presheaf.stalk x) _ (X.S.presheaf.algebra_section_stalk ⟨x,hA⟩)
      (A.2.isLocalization_stalk ⟨x,hA⟩) _ _
  refine ⟨hr,A,hA,n,t,J,hd,hs,?_⟩
  rw [← IdealSheafData.stalk_eq_map_germ _ x A hA,hl,ht,inf_top_eq,
    IdealSheafData.stalk_eq_map_germ _ x A hA,he]

/-- Resolve the pair and the complement of the dlt open together.
On the resulting regular model one can add a positive Cartier
perturbation supported on the preimage of that complement. -/
theorem markedModel {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : Dlt K B) :
    ∃ (V : X.S.Opens) (W : Variety k) (a : Modification W X) (L G F : Divisor W) (ε : ℝ),
      (∀ x ∈ V, SNCAt B x) ∧ IsNormal W.S ∧ IsCanonical L ∧
      PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
      (∀ x, SNCAt G x) ∧ (∀ E, G E ≤ 1) ∧
      Cartier F ∧ 0 ≤ F ∧ support F = a.f ⁻¹' (V : Set X.S)ᶜ ∧
      0 < ε ∧ (∀ x, SNCAt (G+ε • F) x) ∧ ∀ E, (G+ε • F) E ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨V,hη,hV,hZero⟩ := dltOpen h
  let Z : Closeds X.S := ⟨support B,supportClosed B⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V.compl
  have hI : I.support = V.compl := 
    Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal V.compl)
  have hZ : Z ≠ ⊤ := fun he =>
    Session3.genericOutside B (show genericPoint X.S ∈ Z from by rw [he]; trivial)
  have hIne : I.support ≠ ⊤ := by
    intro he
    apply (show genericPoint X.S ∉ V.compl from fun hz => hz hη)
    rw [← hI,he]
    trivial
  let M : Markings X := ⟨{Z},by simpa using hZ,{I},by simpa using hIne,∅,∅,by simp⟩
  have hM : M.closedUnion = Z ⊔ V.compl := by
    simp [M,Markings.closedUnion,hI]
  have hgood : M.GoodOn V := by
    refine ⟨fun x hx => ?_,?_,by simp [M],by simp [M]⟩
    · rw [hM]
      exact strictSupAway Z V.compl x (fun hc => hc hx)
        (Directed.strict_of_snc h.1.2.1.1 B x (hV x hx))
    · intro J hJ y hy
      obtain rfl : J = I := Finset.mem_singleton.mp hJ
      obtain ⟨U,hu,hyU,hle⟩ := exists_isAffineOpen_mem_and_subset hy
      let A : X.S.affineOpens := ⟨U,hu⟩
      refine ⟨A,hyU,1,one_mem _,?_⟩
      rw [Ideal.span_singleton_one]
      apply top_unique
      rw [← Ideal.span_singleton_one,Ideal.span_singleton_le_iff_mem]
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
      intro z hz
      exact (hz (hle (A.property.range_fromSpec.subset (Set.mem_range_self z)))).elim
  have hX := h.1.2.1
  obtain ⟨W,a,_,hw,_,_,hInv,⟨T,hT,hlocus,hstrict⟩,_⟩ :=
    simultaneousResolution hfrob hX.1 M V hgood
  obtain ⟨F,hF⟩ := idealDivisorExists (I.comap a.f) (hInv I (Finset.mem_singleton_self I))
  obtain ⟨hFe,hFs⟩ := idealSupport hw hF
  have hFv : support F = a.f ⁻¹' (V : Set X.S)ᶜ := by
    rwa [Scheme.IdealSheafData.support_comap,hI] at hFs
  have hFc : Cartier F := by
    intro x
    obtain ⟨A,hA,t,_,ht,hFt⟩ := hF x
    have : Nonempty A.val := ⟨⟨x,hA⟩⟩
    exact ⟨A.val,W.S.germToFunctionField A.val t,hA,
      by rwa [← W.S.algebraMap_germ_eq_germToFunctionField hA],
      by simpa only [← W.S.algebraMap_germ_eq_germToFunctionField hA] using hFt⟩
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift a hX.1 hw K hX.2.1
  obtain ⟨J,hJ,_,hj⟩ := pullbackExists hX.1 hw a _ hX.2.2
  let G := J-L
  have hG : PullsTo a (K+B) (L+G) := by simpa [G] using hJ
  have hDisc (E : Prime W) : LogDiscrepancy a K B E (1-G E) :=
    ⟨L,hL,hl,by simpa only [Finsupp.add_apply,show 1+L E-(1-G E) = L E+G E by ring] using hG E⟩
  have hGle (E : Prime W) : G E ≤ 1 := by
    obtain ⟨d,hd,hd₀⟩ := h.1.2.2 W hw a E
    rwa [← discrepancyUnique hX hw (hDisc E) hd,sub_nonneg] at hd₀
  have hGsupport : support G ⊆ T := by
    refine resolvedSupportOfPush a (B := B) (G := G)
      (fun P E he => by simp [G,hj P E he,hl P E he]) T ?_ hlocus
    intro x hx
    apply hT
    rw [hM]
    exact Or.inl hx
  have hFsupport : support F ⊆ T := by
    intro x hx
    apply hT
    rw [hM]
    exact Or.inr (hFv.subset hx)
  have hSNC (t : ℝ) (x : W.S) : SNCAt (G+t • F) x :=
    sncAtOfStrictAt hw T _ ((supportAddSmulSubset G F t).trans
      (Set.union_subset hGsupport hFsupport)) x (hstrict x)
  obtain ⟨ε,hε,hSmall⟩ := Session4.upperPerturbation G F
  refine ⟨V,W,a,L,G,F,ε,hV,hw,hL,hl,hG,fun x => ?_,hGle,hFc,hFe,hFv,hε,hSNC ε,?_⟩
  · simpa using hSNC 0 x
  intro E
  by_cases he : G E < 1
  · simpa only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using (hSmall E he).le
  have heq : G E = 1 := le_antisymm (hGle E) (le_of_not_gt he)
  have hz : LogDiscrepancy a K B E 0 := by simpa [heq] using hDisc E
  have hv := hZero W hw a E hz
  have hFz : F E = 0 := by
    by_contra hn
    have hm : E.val ∈ support F := by
      change E.val ∈ ⋃ P ∈ F.support, P.locus
      exact Set.mem_iUnion₂.mpr ⟨E,Finsupp.mem_support_iff.mpr hn,
        subset_closure (Set.mem_singleton E.val)⟩
    exact (show a.f E.val ∉ V from hFv.subset hm) hv
  simp [heq,hFz]

end BCHM.Session4.EtaleChange
end
