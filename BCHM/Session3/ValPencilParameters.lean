module

public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith

/-! # Local parameters of the primitive pencil

Let `t,u` be the first two parameters of a regular local ring. The ambient
ring is a localization of `R[Q][T]` over the closed point, with `T` in the
prime. The two equations `t - T^a Q^d` and `u - T^b Q^c` replace the first
two parameters. This argument applies both to the generic point of the
torus over the given point and to its closed points. -/

@[expose] public noncomputable section
open IsLocalRing Polynomial
open Stacks.QuasiregularSequence (ofList_cons_sup)
open Stacks.RegularLocalRing.QuasiRegular (spanFinrank_ofList_le)
open scoped Classical
universe u
namespace BCHM.Session3.PencilRing

/-- The generators and their number will both matter after changing coordinates. -/
def Parameters {R : Type*} [CommRing R] [IsLocalRing R] (xs : List R) : Prop :=
  Ideal.ofList xs = maximalIdeal R ∧ ringKrullDim R = xs.length

section Polynomial

variable {R : Type*} [CommRing R]

private lemma firstVariable [IsLocalRing R] [IsNoetherianRing R] {xs : List R}
    (h : Parameters xs) (p : Ideal R[X]) [p.IsPrime] (hp : p.comap C = maximalIdeal R) :
    ∃ ys : List R[X], p = Ideal.ofList (xs.map C ++ ys) ∧
      (↑((xs.map C ++ ys).length) : ℕ∞) ≤ p.height := by
  let q := (maximalIdeal R).map C
  have hdim : (xs.length : ℕ∞) = q.height := by
    unfold q
    rw [Polynomial.height_map_C]
    apply WithBot.coe_injective
    exact h.2.symm.trans maximalIdeal_height_eq_ringKrullDim.symm
  have hq : q ≤ p := by
    unfold q
    rw [← hp]
    exact Ideal.map_comap_le
  by_cases he : p = q
  · refine ⟨[],?_,?_⟩
    · rw [List.append_nil, ← Ideal.map_ofList,h.1]
      exact he
    · simpa only [List.append_nil,List.length_map,he] using hdim.le
  have hm : (p.comap C).IsMaximal := by rw [hp]; infer_instance
  obtain ⟨y,_,hy⟩ := Polynomial.exists_monic_span_sup_map_eq R p hm (by rwa [hp])
  refine ⟨[y],?_,?_⟩
  · rw [Ideal.ofList_append, ← Ideal.map_ofList,h.1]
    simpa [hp,ofList_cons_sup] using hy
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,
      Nat.cast_add,Nat.cast_one,hdim]
    exact Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hq (Ne.symm he))

set_option maxHeartbeats 500000 in
private lemma lastVariable [IsNoetherianRing R] (p : Ideal R[X]) [p.IsPrime]
    (hp : Polynomial.X ∈ p) :
    p = Ideal.span {Polynomial.X} ⊔ (p.comap C).map C ∧ (p.comap C).height + 1 ≤ p.height := by
  have hle : (p.comap C).map C ≤ p := Ideal.map_comap_le
  have hx : Ideal.span {Polynomial.X} ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hp
  constructor
  · refine le_antisymm (fun f hf => ?_) (sup_le hx hle)
    have hsub : f - C (f.coeff 0) ∈ Ideal.span {Polynomial.X} :=
      Ideal.mem_span_singleton.mpr Polynomial.X_dvd_sub_C
    have hc : f.coeff 0 ∈ p.comap C := by
      simpa only [Ideal.mem_comap,sub_sub_cancel] using p.sub_mem hf (hx hsub)
    exact Submodule.mem_sup.mpr ⟨_,hsub,_,Ideal.mem_map_of_mem C hc,sub_add_cancel _ _⟩
  · have hne : (p.comap C).map C ≠ p := by
      intro he
      have hm : Polynomial.X ∈ (p.comap C).map C := he.symm ▸ hp
      have h1 := Ideal.mem_map_C_iff.mp hm 1
      exact (show (p.comap C).IsPrime from inferInstance).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simpa using h1))
    let q := p.comap C
    have : (q.map C).LiesOver q := ⟨le_antisymm Ideal.le_comap_map (fun x hx => by
      have hz := Ideal.mem_map_C_iff.mp (show C x ∈ q.map C from hx) 0
      simpa using hz)⟩
    have he : (q.map C).height = q.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q (q.map C),
        Polynomial.algebraMap_eq,Ideal.map_quotient_self,Ideal.height_bot,add_zero]
    exact (congrArg (· + 1) he.symm).le.trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne))

private lemma localizedParameters [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] {xs : List R}
    (he : p = Ideal.ofList xs) (hle : (xs.length : ℕ∞) ≤ p.height) :
    IsRegularLocalRing (Localization.AtPrime p) ∧
      Parameters (xs.map (algebraMap _ (Localization.AtPrime p))) := by
  let A := Localization.AtPrime p
  have hs : Ideal.ofList (xs.map (algebraMap R A)) = maximalIdeal A := by
    rw [← Ideal.map_ofList,← he, Localization.AtPrime.map_eq_maximalIdeal]
  have hdim : ((xs.length : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [← maximalIdeal_height_eq_ringKrullDim,← IsLocalization.height_under p.primeCompl,
      IsLocalization.AtPrime.under_maximalIdeal _ p]
    exact WithBot.coe_le_coe.mpr hle
  have hn : (maximalIdeal A).spanFinrank ≤ xs.length := by
    rw [← hs]
    simpa only [List.length_map] using
      spanFinrank_ofList_le (xs.map (algebraMap R A))
  have hle' : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) ≤ xs.length := by exact_mod_cast hn
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A (hle'.trans hdim),hs,?_⟩
  rw [List.length_map]
  exact le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal A).trans hle') hdim

/-- The coefficient map from the base to the two-variable local model. -/
abbrev base (p : Ideal R[X][X]) [p.IsPrime] : R →+* Localization.AtPrime p :=
  (algebraMap R[X][X] (Localization.AtPrime p)).comp (C.comp C)

abbrev tau (p : Ideal R[X][X]) [p.IsPrime] : Localization.AtPrime p :=
  algebraMap R[X][X] (Localization.AtPrime p) Polynomial.X

abbrev ratio (p : Ideal R[X][X]) [p.IsPrime] : Localization.AtPrime p :=
  algebraMap R[X][X] (Localization.AtPrime p) (C Polynomial.X)

private lemma ambient [IsLocalRing R] [IsNoetherianRing R] {xs : List R} (h : Parameters xs)
    (p : Ideal R[X][X]) [p.IsPrime] (hp : (p.comap C).comap C = maximalIdeal R) (ht : Polynomial.X ∈ p) :
    IsRegularLocalRing (Localization.AtPrime p) ∧
    ∃ ys : List (Localization.AtPrime p), Parameters (xs.map (base p) ++ tau p :: ys) := by
  obtain ⟨l,hl,hd⟩ := firstVariable h (p.comap C) hp
  obtain ⟨he,hgt⟩ := lastVariable p ht
  let zs := (xs.map (C.comp C : R →+* R[X][X])) ++ Polynomial.X :: l.map C
  have hzs : p = Ideal.ofList zs := by
    rw [he,hl,Ideal.map_ofList,List.map_append,List.map_map]
    dsimp only [zs]
    rw [Ideal.ofList_append,Ideal.ofList_append,ofList_cons_sup]
    rw [sup_left_comm]
    rfl
  have hle : (zs.length : ℕ∞) ≤ p.height := by
    apply le_trans _ hgt
    apply le_trans _ (add_le_add_left hd 1)
    simp [zs,add_assoc]
  obtain ⟨hr,hs⟩ := localizedParameters p hzs hle
  refine ⟨hr,(l.map C).map (algebraMap R[X][X] (Localization.AtPrime p)),?_⟩
  unfold zs at hs
  rw [List.map_append,List.map_cons,List.map_map] at hs
  exact hs

end Polynomial

section Quotient

variable {R : Type*} [CommRing R]

private lemma replace (t z : R) (I : Ideal R) (hz : z ∈ I) :
    Ideal.span {t-z} ⊔ I = Ideal.span {t} ⊔ I := by
  apply le_antisymm
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self t))
      (Ideal.mem_sup_right hz)
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    have h : t-z+z ∈ Ideal.span {t-z} ⊔ I :=
      Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right hz)
    rwa [sub_add_cancel] at h

private lemma changePair [IsLocalRing R] {t u : R} {xs : List R}
    (h : Parameters (t :: u :: xs)) (z w : R) (hz : z ∈ Ideal.ofList xs)
    (hw : w ∈ Ideal.ofList xs) : Parameters ((t-z) :: (u-w) :: xs) := by
  refine ⟨?_,h.2⟩
  rw [← h.1,ofList_cons_sup,ofList_cons_sup,replace _ _ _ hw,replace _ _ _ (Ideal.mem_sup_right hz),
    ofList_cons_sup t,ofList_cons_sup u]

private lemma quotientPair [IsRegularLocalRing R] {t u : R} {xs : List R}
    (h : Parameters (t :: u :: xs)) :
    IsRegularLocalRing (R ⧸ Ideal.ofList [t,u]) ∧
    ∃ hq : IsLocalRing (R ⧸ Ideal.ofList [t,u]),
      @Parameters _ _ hq (xs.map (Ideal.Quotient.mk (Ideal.ofList [t,u]))) := by
  let I := Ideal.ofList [t,u]
  have hmin : (t :: u :: xs).length = (maximalIdeal R).spanFinrank := by
    exact_mod_cast h.2.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have hq := ((Stacks.RegularLocalRing.RegularSequence.solution R).1 _ h.1 hmin).2 2 (by simp)
  change IsRegularLocalRing (R ⧸ I) ∧ ringKrullDim (R ⧸ I) + (↑(2 : ℕ)) = ringKrullDim R at hq
  have := hq.1
  refine ⟨hq.1,inferInstance,?_,?_⟩
  · have hm := congrArg (Ideal.map (Ideal.Quotient.mk I)) h.1
    have he : Ideal.ofList (t :: u :: xs) = I ⊔ Ideal.ofList xs :=
      Ideal.ofList_append [t,u] xs
    rw [he,Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_ofList,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hm
    exact hm
  · have hd := hq.2.trans h.2
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
    have hd' : (maximalIdeal (R ⧸ I)).spanFinrank + 2 = (t :: u :: xs).length := by
      exact_mod_cast hd
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,List.length_map]
    exact congrArg Nat.cast (Nat.add_right_cancel (show
      (maximalIdeal (R ⧸ I)).spanFinrank + 2 = xs.length + 2 from hd'))

/-- Defining ideal of the primitive chart in the local polynomial ring. -/
abbrev equations (p : Ideal R[X][X]) [p.IsPrime] (t u : R) (a b c d : ℕ) :=
  Ideal.ofList [base p t - tau p ^ a * ratio p ^ d, base p u - tau p ^ b * ratio p ^ c]

theorem regularQuotient [IsLocalRing R] [IsNoetherianRing R] {t u : R} {xs : List R}
    (h : Parameters (t :: u :: xs))
    (p : Ideal R[X][X]) [p.IsPrime] (hp : (p.comap C).comap C = maximalIdeal R) (ht : Polynomial.X ∈ p)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c d : ℕ) :
    let I := equations p t u a b c d
    IsRegularLocalRing (Localization.AtPrime p ⧸ I) ∧
      ∃ (h : IsLocalRing (Localization.AtPrime p ⧸ I)) (ys : List (Localization.AtPrime p ⧸ I)),
        @Parameters _ _ h
          (xs.map ((Ideal.Quotient.mk I).comp (base p)) ++ (Ideal.Quotient.mk I) (tau p) :: ys) := by
  obtain ⟨hr,ys,hs⟩ := ambient h p hp ht
  rw [List.map_cons,List.map_cons,List.cons_append,List.cons_append] at hs
  let zs := xs.map (base p) ++ tau p :: ys
  have hm : tau p ∈ Ideal.ofList zs := Ideal.subset_span (by simp [zs])
  have h' := changePair hs (tau p ^ a * ratio p ^ d) (tau p ^ b * ratio p ^ c)
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hm a ha))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hm b hb))
  obtain ⟨hq,hl,hs'⟩ := quotientPair h'
  refine ⟨hq,hl,ys.map (Ideal.Quotient.mk (equations p t u a b c d)),?_⟩
  rw [List.map_append,List.map_map,List.map_cons] at hs'
  exact hs'

end Quotient
end BCHM.Session3.PencilRing
end
