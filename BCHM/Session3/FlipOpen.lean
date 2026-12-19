module

public import BCHM.Types.Graphs
public import BCHM.Session3.SpreadGeometry
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Restriction of Weil divisors along open immersions. A flip found
after restricting to a base open is a flip on the corresponding open of
the original target. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Open
open Graphs
variable {k : Type u} [Field k] {X Y W T Z : Variety k}

def prime (i : Y.S ⟶ X.S) [IsOpenImmersion i] : Prime Y ↪ Prime X :=
  ⟨fun P => ⟨i P.val,(coheight_eq_of_isOpenImmersion i).trans P.property⟩,
    fun _ _ h => Subtype.ext (i.isOpenEmbedding.injective (congrArg Subtype.val h))⟩

def divisor (i : Y.S ⟶ X.S) [IsOpenImmersion i] (D : Divisor X) : Divisor Y :=
  D.comapDomain (prime i) (prime i).injective.injOn

@[simp] theorem coeff (i : Y.S ⟶ X.S) [IsOpenImmersion i] (D : Divisor X) (P : Prime Y) :
    divisor i D P = D (prime i P) := rfl

theorem prime_comp (i : Y.S ⟶ X.S) (j : Z.S ⟶ Y.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (P : Prime Z) :
    prime (j ≫ i) P = prime i (prime j P) := Subtype.ext rfl

theorem dominant (i : Y.S ⟶ X.S) [IsOpenImmersion i] : IsDominant i :=
  ((tfae_isDominant_of_isIntegral i).out 1 2).mpr (genericPoint_eq_of_isOpenImmersion i)

theorem cartier (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X} (hd : Cartier D) :
    Cartier (divisor i D) := by
  have := dominant i
  intro y
  obtain ⟨V,z,hv,hz,h⟩ := hd (i y)
  refine ⟨i ⁻¹ᵁ V,dominantFunctionFieldMap i z,hv,(map_ne_zero _).mpr hz,fun P hp => ?_⟩
  rw [coeff,h (prime i P) hp,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

theorem factorial (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hf : QFactorial X) : QFactorial Y := by
  intro D hd
  let G := D.embDomain (prime i)
  have hG : IntegralDiv G := by
    intro P
    by_cases h : P ∈ Set.range (prime i)
    · obtain ⟨Q,rfl⟩ := h
      simpa only [G,Finsupp.embDomain_apply_self] using hd Q
    · exact ⟨0,by simp [G,Finsupp.embDomain_of_notMem_range _ _ _ h]⟩
  obtain ⟨n,hn,hc⟩ := hf _ hG
  refine ⟨n,hn,?_⟩
  have he : divisor i (n • G) = n • D := by
    ext P
    simp [G,Finsupp.nsmul_apply]
  rw [← he]
  exact cartier i hc

theorem proper (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X} {G : Divisor Y} :
    ProperRestriction i D G ↔ RCartier D ∧ ∀ P : Prime Y, G P = D (prime i P) := by
  have := dominant i
  constructor
  · rintro ⟨n,c,A,hA,e,h⟩
    refine ⟨⟨n,c,A,hA,e⟩,fun P => ?_⟩
    obtain ⟨a,b,ha,hb⟩ := h P
    rw [hb,e,Finset.sum_apply']
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨⟨V,hv,_,hV⟩,hr,_⟩ := ha l
    rw [Finsupp.smul_apply,smul_eq_mul,hV (prime i P) hv,
      Session1.restrict_unique hr (restrictsDominant i _),ord,ord,
      ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  · rintro ⟨⟨n,c,A,hA,e⟩,h⟩
    refine ⟨n,c,A,hA,e,fun P => ?_⟩
    choose V a hv hn he using fun l => hA l (i P.val)
    refine ⟨a,fun l => dominantFunctionFieldMap i (a l),
      fun l => ⟨⟨_,hv l,hn l,he l⟩,restrictsDominant i _,(map_ne_zero _).mpr (hn l)⟩,?_⟩
    rw [h,e,Finset.sum_apply']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.smul_apply,smul_eq_mul,he l (prime i P) (hv l),ord,ord,
      ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl

theorem proper_comp {i : Y.S ⟶ X.S} {j : Z.S ⟶ Y.S} [IsOpenImmersion i] [IsOpenImmersion j]
    {D : Divisor X} {G : Divisor Y} {F : Divisor Z}
    (h : ProperRestriction i D G) (h' : ProperRestriction j G F) : ProperRestriction (j ≫ i) D F := by
  obtain ⟨hc,he⟩ := (proper i).mp h
  exact (proper _).mpr ⟨hc,fun P => by rw [((proper j).mp h').2,he,prime_comp]⟩

theorem flip_image (a : Modification X W) (b : Modification Y T)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hj : j ≫ W.toSpec = T.toSpec)
    (he : i ≫ a.f = b.f ≫ j) (hr : Set.range i = a.f ⁻¹' Set.range j)
    {K B : Divisor X} {L G : Divisor Y} (hk : ProperRestriction i K L)
    (hb : ProperRestriction i B G) {V : T.S.Opens} (h : FlipOn b L G V) :
    FlipOn a K B (j ''ᵁ V) := by
  obtain ⟨M,N,u,v,c,A,D,hu,hv,hu',hv',e,huv,hvV,hA,hD,hf⟩ := h
  refine ⟨M,N,u ≫ i,v ≫ j,c,A,D,inferInstance,inferInstance,
    by rw [Category.assoc,hi,hu'],by rw [Category.assoc,hj,hv'],?_,?_,?_,
    proper_comp hk hA,proper_comp hb hD,hf⟩
  · rw [Category.assoc,he,← Category.assoc,e,Category.assoc]
  · change Set.range (i ∘ u) = a.f ⁻¹' (j '' (V : Set T.S))
    rw [Set.range_comp,huv]
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,hy,congrArg (fun g : Y.S ⟶ W.S => g y) he.symm⟩
    · rintro x ⟨t,ht,et⟩
      obtain ⟨y,rfl⟩ := (show x ∈ Set.range i by rw [hr]; exact ⟨t,et⟩)
      have hy : b.f y = t := j.isOpenEmbedding.injective
        ((congrArg (fun g : Y.S ⟶ W.S => g y) he.symm).trans et.symm)
      exact ⟨y,show b.f y ∈ V from hy.symm ▸ ht,rfl⟩
  · change Set.range (j ∘ v) = j '' (V : Set T.S)
    rw [Set.range_comp,hvV]

end BCHM.Session3.Open
end
