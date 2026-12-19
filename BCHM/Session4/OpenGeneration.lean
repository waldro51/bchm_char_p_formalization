module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.OpenMargin
public import BCHM.Session4.GlobalStein
public import BCHM.Session4.DirAmple
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session4
open Session3.Open Session1 BPF
variable {k : Type u} [Field k] {X Y U V : Variety k}
   {K B L : Divisor X} {π : X.S ⟶ U.S} {ρ : Y.S ⟶ V.S}

def ChartPower (π : X.S ⟶ U.S) (L : Divisor X) (A : U.S.Opens) (n : ℕ) : Prop :=
  ∀ x : X.S, π x ∈ A → ∃ s, IsSection L (π ⁻¹ᵁ A) n s ∧ GeneratesAt L n s x

/-- A generator on an open subvariety gives an element of the original function
field with the same vanishing inequalities at every prime of this open. -/
theorem chartPowerOfOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hv : IsAffine V.S) (A : U.S.Opens) (hr : Set.range i = π ⁻¹' (A : Set U.S))
    (hs : SemiampleQ ρ (divisor i L)) : ∃ n : ℕ, 0 < n ∧ ChartPower π L A n := by
  obtain ⟨n,hn,_,hgen⟩ := hs
  have := dominant i
  refine ⟨n,hn,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := (show x ∈ Set.range i from hr.symm ▸ (show x ∈ π ⁻¹' (A : Set U.S) from hx))
  obtain ⟨s,hs,hg⟩ := hgen ⟨⊤,isAffineOpen_top V.S⟩ y trivial
  obtain ⟨s,rfl⟩ := (open_bijective i).2 s
  obtain ⟨hnz,O,hy,ho⟩ := hg
  have hnz' : s ≠ 0 := (map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mp hnz
  refine ⟨s,Or.inr (fun P hp => ?_),(generates i y).mp ⟨hnz,O,hy,fun P hp => ?_⟩⟩
  · obtain ⟨Q,rfl⟩ := prime_of_image i P (by rw [hr];exact hp)
    have ht := (hs.resolve_left hnz) Q trivial
    rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at ht
    simp only [coeff,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] at ht
    change (0 : ℤ) ≤ Scheme.ord s (i Q.val) + ⌊(n:ℝ) * L (prime i Q)⌋
    exact ht
  · simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using ho P hp

/-- Take a common multiple on a finite subcover, then clear the remaining
poles by a function on the specified affine base open. -/
theorem semiampleOfChartPower (hx : IsNormal X.S) (hl : QCartier L)
    (h : ∀ V : U.S.affineOpens, (V.1 : Set U.S).Nonempty →
      ∃ n : ℕ, 0 < n ∧ ChartPower π L V.1 n) : SemiampleQ π L := by
  obtain ⟨r,hr,hL⟩ := hl
  have localPower (x : X.S) : ∃ (A : U.S.affineOpens) (n : ℕ),
      π x ∈ A.1 ∧ 0 < n ∧ ChartPower π L A.1 n := by
    obtain ⟨A,ha,hxA,_⟩ := exists_isAffineOpen_mem_and_subset
      (show π x ∈ (⊤ : U.S.Opens) from trivial)
    obtain ⟨n,hn,hg⟩ := h ⟨A,ha⟩ ⟨π x,hxA⟩
    exact ⟨⟨A,ha⟩,n,hxA,hn,hg⟩
  choose A n hA hn hg using localPower
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (π ⁻¹ᵁ (A x).1 : Set X.S)) (fun x => (π ⁻¹ᵁ (A x).1).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hA x⟩)
  let d := ∏ x ∈ S, n x
  refine ⟨d*r,Nat.mul_pos (Finset.prod_pos fun x _ => hn x) hr,?_,fun V x hxV => ?_⟩
  · rw [← smul_smul]
    intro x
    obtain ⟨W,t,hw,ht,he⟩ := hL x
    refine ⟨W,t^d,hw,pow_ne_zero _ ht,fun P hP => ?_⟩
    have he' := he P hP
    rw [Finsupp.smul_apply,nsmul_eq_mul,he']
    simp [ord,Scheme.ord_pow]
  · obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    obtain ⟨s,hs,hgen⟩ := hg y x hxy
    have hd : n y ∣ d := Finset.dvd_prod_of_mem n hy
    obtain ⟨g,hs',hg'⟩ := Directed.raise_generator _ _ _ _ _ (dvd_mul_of_dvd_left hd r) s hs hgen
    exact Directed.extend_generator hx V _ x hxV hxy _ g hs' hg'

variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p]

/-- Reduction to affine contractions. The only data carried along by the
base condition are the dimension of the target and bigness of the weight. -/
theorem localizeMarginBounded (hd : InScope p X) (h : Margin π K B L) (hc : Contraction π)
    (hlocal : ∀ {Y V : Variety k} {ρ : Y.S ⟶ V.S} {J G D : Divisor Y}, InScope p Y →
      topologicalKrullDim Y.S ≤ topologicalKrullDim X.S →
      Margin ρ J G D → Contraction ρ → IsAffine V.S →
      topologicalKrullDim V.S = topologicalKrullDim U.S →
      (Big π L → Big ρ D) → SemiampleQ ρ D) : SemiampleQ π L := by
  apply semiampleOfChartPower h.1.1.1 h.2.1
  rintro ⟨A,ha⟩ hA
  obtain ⟨u,hu⟩ := id hA
  obtain ⟨x,rfl⟩ := hc.2.2.1 u
  have hT : ((π ⁻¹ᵁ A) : Set X.S).Nonempty := ⟨x,hu⟩
  let Y := openPart X (π ⁻¹ᵁ A) hT
  let V := openPart U A hA
  let i : Y.S ⟶ X.S := (π ⁻¹ᵁ A).ι
  let j : V.S ⟶ U.S := A.ι
  let ρ : Y.S ⟶ V.S := π ∣_ A
  have hy : IsNormal Y.S := normalOpenPart X h.1.1.1 _
  have hv : IsAffine V.S := ha
  have hc' : Contraction ρ := contractionOpen hc A hA hT
  have hd' : InScope p Y := ⟨hd.1,
    i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans_lt hd.2⟩
  have he : i ≫ π = ρ ≫ j := (morphismRestrict_ι π A).symm
  have hr : Set.range i = π ⁻¹' Set.range j := by
    unfold i j
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    rfl
  have := finiteTypeStructure U
  have hdim : topologicalKrullDim V.S = topologicalKrullDim U.S :=
    (topologicalKrullDim_eq_of_isOpen k U.S U.toSpec A A.isOpen hA).symm
  exact chartPowerOfOpen i hv A (π ⁻¹ᵁ A).range_ι
    (hlocal hd' i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
      (onOpenMargin hy hc.1 hc'.1 i j rfl he hr h) hc' hv hdim
      (onOpenBig i j he hr))

theorem localizeMargin (hd : InScope p X) (h : Margin π K B L) (hc : Contraction π)
    (hlocal : ∀ {Y V : Variety k} {ρ : Y.S ⟶ V.S} {J G D : Divisor Y}, InScope p Y →
      Margin ρ J G D → Contraction ρ → IsAffine V.S →
      topologicalKrullDim V.S = topologicalKrullDim U.S →
      (Big π L → Big ρ D) → SemiampleQ ρ D) : SemiampleQ π L := by
  exact localizeMarginBounded hd h hc (fun hdim _ => hlocal hdim)

end BCHM.Session4
end
end
