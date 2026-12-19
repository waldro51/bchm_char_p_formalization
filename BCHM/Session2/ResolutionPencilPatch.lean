module

public import BCHM.Session2.ResolutionPencilLift
public import BCHM.Session3.FlipOpen
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.LocalFlips
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Glue local lists of lifted sections. To express compatibility on
overlaps we use the order of their differences from the same rational
representatives at the generic point of the transformed prime. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session3.Open
variable {k : Type u} [Field k] {X Y Z : Variety k} {r n : ℕ}

def Same (P : Prime X) (u v : X.F) : Prop := u = v ∨ 1 ≤ ord P (u-v)

theorem Same.compare {P : Prime X} {u v w : X.F} (h : Same P u w) (h' : Same P v w) (hx : IsNormal X.S) :
    Same P u v := by
  by_cases he : u = v
  · exact .inl he
  refine .inr ?_
  have he' : u-w + -(v-w) ≠ 0 := by rw [← sub_eq_add_neg,sub_sub_sub_cancel_right];exact sub_ne_zero.mpr he
  rcases h with e|hu
  · rcases h' with e'|h'
    · exact False.elim (he (e.trans e'.symm))
    · rw [e,← neg_sub,ord,Scheme.ord_neg]
      exact h'
  rcases h' with e|h'
  · rwa [e]
  have := primeDVR hx P
  have hh := Scheme.ord_add (x := P.val) he'
  rw [Scheme.ord_neg,← sub_eq_add_neg,sub_sub_sub_cancel_right] at hh
  exact (le_min hu h').trans hh

def Family (P : Prime X) (D : Divisor X) (b : Fin r → X.F) (n : ℕ) (U : X.S.Opens)
    (d : ℕ) (f : Fin r → X.F) : Prop :=
  (∀ i, IsSection D U (n*d) (f i)) ∧
    (∀ x ∈ P.locus, x ∈ U → ∃ i, GeneratesAt D (n*d) (f i) x) ∧
    ∀ i, Same P (f i) ((b i)^d)

def At (P : Prime X) (D : Divisor X) (b : Fin r → X.F) (n : ℕ) (x : X.S) : Prop :=
  ∃ (U : X.S.Opens) (m : ℕ), x ∈ U ∧ 0 < m ∧
    ∀ d : ℕ, m ∣ d → ∃ f, Family P D b n U d f

theorem patch {P : Prime X} {D : Divisor X} {b : Fin r → X.F}
    (hxN : IsNormal X.S) (hq : QCartier D) (hz : D P = 0) (hn : 0 < n) (h : ∀ x ∈ P.locus, At P D b n x)
    {q : ℕ} (hp : 0 < q) : GeneratedOn (q • D) P.locus := by
  obtain ⟨a,ha,hA⟩ := hq
  choose U m hu hm hl using fun x : P.locus => h x.val x.property
  have := X.compact
  have : CompactSpace P.locus := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let V (x : P.locus) : Opens P.locus :=
    ⟨Subtype.val ⁻¹' (U x : Set X.S),(U x).isOpen.preimage continuous_subtype_val⟩
  obtain ⟨d,hd,hcov⟩ := Session3.Models.common_multiple V hu m hm
  let I := {x : P.locus // m x ∣ d}
  let c := d*a*q
  let t := n*(d*a)
  choose f hf using fun x : I => hl x.val c
    (x.property.trans (dvd_mul_of_dvd_left (dvd_mul_right d a) q))
  have ht : t*q = n*c := by unfold t c; ring
  have he : t • q • D = n • (d*q) • (a • D) := by
    rw [← mul_smul,ht,← mul_smul,← mul_smul,show n * c = n * (d*q) * a by unfold c; ring]
  refine ⟨t,I,fun i => U i.val,r,f,Nat.mul_pos hn (Nat.mul_pos hd ha),?_,?_,
    fun i j => ?_,fun i x hx hx' => ?_,fun i j l x hx _ _ => ?_⟩
  · rw [he]
    exact cartierNat (cartierNat hA _) _
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := hcov ⟨x,hx⟩
    exact ⟨⟨y,hy'⟩,hy⟩
  · rw [sectionOn,← mul_smul,ht]
    exact sectionOn.mp ((hf i).1 j)
  · obtain ⟨j,hj⟩ := (hf i).2.1 x hx hx'
    exact ⟨j,by simpa [GeneratesAt,Finsupp.nsmul_apply,nsmul_eq_mul,← ht,mul_assoc] using hj⟩
  · rcases ((hf i).2.2 l).compare ((hf j).2.2 l) hxN with hEq|ho
    · exact .inl (sub_eq_zero.mpr hEq)
    refine .inr ⟨P,specializes_iff_mem_closure.mpr hx,?_⟩
    rw [Finsupp.nsmul_apply,Finsupp.nsmul_apply,hz,smul_zero,smul_zero,add_zero,Int.cast_pos]
    omega

theorem At.ofChart {p : ℕ} [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    {P : Prime X} {D : Divisor X} {b : Fin r → X.F}
    (ν : Normalization P Y) (hl : Adjunction.LiftInTwo ν) (hq : QCartier P.divisor)
    (him : Set.range ν.ι = P.locus) (hz : D P = 0) {M : Divisor Y} (hr : Restriction ν.ι D M)
    (s : Fin r → Y.F) (hs : ∀ i, s i ≠ 0) (hres : ∀ i, RestrictsFunction ν.ι (b i) (s i))
    (hsec : ∀ i, IsSection M ⊤ n (s i)) (hgen : ∀ y : Y.S, ∃ i, GeneratesAt M n (s i) y)
    (x : X.S) (hx' : x ∈ P.locus) : At P D b n x := by
  obtain ⟨h,hh,hc,_,he⟩ := hr
  obtain ⟨U,m,hU,hm,hlift⟩ := liftChart hp hx ν hl hq hz hc he s hs hsec ⟨x,hx'⟩
  refine ⟨U,h*m,hU,Nat.mul_pos hh hm,?_⟩
  rintro _ ⟨d,rfl⟩
  rw [mul_assoc]
  choose f hf using hlift (m*d) (dvd_mul_right m d)
  refine ⟨f,fun i => ?_,fun y hy hy' => ?_,fun i => ?_⟩
  · rw [← mul_assoc,mul_comm n]
    exact (hf i).1
  · obtain ⟨z,rfl⟩ := him.symm.subset hy
    obtain ⟨i,hi⟩ := hgen z
    rw [← mul_assoc,mul_comm n]
    exact ⟨i,(hf i).2.2 z hy' hi⟩
  · by_cases e : f i = b i ^ (h*(m*d))
    · exact .inl e
    apply Or.inr
    apply (restrictZeroIff hx ν (sub_ne_zero.mpr e)).mp
    obtain ⟨a,ha,ha'⟩ := (hf i).2.1
    obtain ⟨t,ht,ht'⟩ := restrictPow (hres i) (h*(m*d))
    exact ⟨a-t,by rw [map_sub,ha,ht],by rw [map_sub,ha',ht',sub_self]⟩

private theorem primeMap (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (V : Y.S.Opens) (P : Prime X) (hp : P.val ∈ i ''ᵁ V) :
    ∃ Q : Prime Y, prime i Q = P ∧ Q.val ∈ V := by
  obtain ⟨y,hy,he⟩ := hp
  change i y = P.val at he
  exact ⟨⟨y,by rw [← coheight_eq_of_isOpenImmersion i,he,P.property]⟩,Subtype.ext he,hy⟩

theorem At.ofOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (Q : Prime Y) {D : Divisor X} {b : Fin r → X.F}
    (y : Y.S) (h : At Q (divisor i D) (fun j => dominantFunctionFieldMap i (b j)) n y) :
    At (prime i Q) D b n (i y) := by
  obtain ⟨U,m,hU,hm,hl⟩ := h
  refine ⟨i ''ᵁ U,m,⟨y,hU,rfl⟩,hm,fun d hd => ?_⟩
  obtain ⟨f,hf,hg,hs⟩ := hl d hd
  choose s he using fun j => (open_bijective i).surjective (f j)
  have hord (P : Prime Y) (j) : ord (prime i P) (s j) = ord P (f j) := by
    rw [← he j,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  refine ⟨s,fun j => ?_,?_,fun j => ?_⟩
  · by_cases h0 : s j = 0
    · exact .inl h0
    have hf0 : f j ≠ 0 := (he j) ▸ (map_ne_zero _).mpr h0
    refine .inr fun P hP => ?_
    obtain ⟨A,rfl,hA⟩ := primeMap i U P hP
    rw [hord]
    exact (hf j).resolve_left hf0 A hA
  · rintro _ hx ⟨z,hz,rfl⟩
    have hQ : z ∈ Q.locus := specializes_iff_mem_closure.mp
      (i.isOpenEmbedding.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hx))
    obtain ⟨j,hf0,V,hV,hgen⟩ := hg z hQ hz
    refine ⟨j,fun e => hf0 (by rw [← he,e,map_zero]),i ''ᵁ V,⟨z,hV,rfl⟩,fun P hP => ?_⟩
    obtain ⟨A,rfl,hA⟩ := primeMap i V P hP
    rw [hord]
    exact hgen A hA
  · have ht := hs j
    simp only [Same,← he,← map_pow,← map_sub,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion,
      (dominantFunctionFieldMap i).injective.eq_iff] at ht
    exact ht

end BCHM.Comparison.PencilReturn
end
end
