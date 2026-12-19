module

public import BCHM.Session2.ResolutionPencilUnit
import Mathlib.Data.Set.Card
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! On the pencil torus, a simple crossing chart on the base
lifts to another simple crossing chart. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


variable {B : Pencil J} {S A : Prime B.Y}

theorem local_set (h : Blown J B.r)
    (hs' : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (ha' : PullsTo B.r D.A.divisor (A.divisor + J.b • B.E.divisor))
    {y : B.Y.S} (hy : y ∉ S.locus ∪ A.locus)
    {n : ℕ} (s : Fin n → X.S.presheaf.stalk (B.r.f y))
    (hd : ringKrullDim (X.S.presheaf.stalk (B.r.f y)) = n)
    (hs : Ideal.span (Set.range s) = maximalIdeal _)
    (i j : Fin n) (hij : i ≠ j)
    (hi : LocalEquation D.S.divisor (B.r.f y) (atField X (B.r.f y) (s i)))
    (hj : LocalEquation D.A.divisor (B.r.f y) (atField X (B.r.f y) (s j))) :
    ∃ Z, Parameters B.Y y Z ∧
      (∃ u ∈ Z, LocalEquation B.E.divisor y (atField B.Y y u)) ∧
      ∀ k, k ≠ i → k ≠ j → B.r.f.stalkMap y (s k) ∈ Z := by
  let f := (B.r.f.stalkMap y).hom
  let w := s '' ({i,j} : Set (Fin n))ᶜ
  have hw : w.Finite := (Set.toFinite _).image s
  have hsize : w.ncard ≤ n-2 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_compl,Set.ncard_pair hij,Nat.card_eq_fintype_card,Fintype.card_fin]
  have hm (k) : s k ∈ maximalIdeal _ := by rw [← hs];exact Ideal.mem_span_range_self
  have hwm : w ⊆ (maximalIdeal (X.S.presheaf.stalk (B.r.f y)) : Set _) := by rintro x ⟨k,_,rfl⟩;exact hm k
  have hb (a b : B.Y.S.presheaf.stalk y)
      (hi : ∃ i' j' : ℕ, f (s i) = a^i'*b^j') (hj : ∃ i' j' : ℕ, f (s j) = a^i'*b^j') :
      Axes f a b w := by
    refine ⟨hwm,hs.ge.trans (Ideal.span_mono ?_)⟩
    rintro _ ⟨k,rfl⟩
    by_cases hki : k = i
    · subst k
      exact Or.inr ⟨hm _,hi⟩
    by_cases hkj : k = j
    · subst k
      exact Or.inr ⟨hm _,hj⟩
    exact Or.inl ⟨k,by simp [hki,hkj],rfl⟩
  have hn : 2 ≤ n := by omega
  have ho (Z : Set (B.Y.S.presheaf.stalk y)) (hz : f '' w ⊆ Z) (k) (hki : k ≠ i) (hkj : k ≠ j) :
      f (s k) ∈ Z := hz ⟨_,⟨k,by simp [hki,hkj],rfl⟩,rfl⟩
  obtain ⟨u,v,hc,hu,h₁,h₂,he⟩ := local_axis h hs' ha' hy hi hj (hm i)
  obtain ⟨Z,hZ,hu',_,hz⟩ := local_parameters B.r B.gx.1 y (h.degree y) hw hd hn hsize hc
    (hb u v h₁ h₂) hu
  exact ⟨Z,hZ,⟨u,hu',he⟩,ho Z hz⟩

theorem simple (h : Blown J B.r) (hs : B.r.f S.val = D.S.val) (ha : B.r.f A.val = D.A.val)
    (hs' : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (ha' : PullsTo B.r D.A.divisor (A.divisor + J.b • B.E.divisor))
    {G : Divisor B.Y} (hg : PushesTo B.r G (D.S.divisor+D.A.divisor+D.B))
    {y : B.Y.S} (hy : y ∉ S.locus ∪ A.locus)
    (hx : SNCAt (D.S.divisor+D.A.divisor+D.B) (B.r.f y)) : SNCAt G y := by
  by_cases hc : B.r.f y ∈ D.S.locus ∩ D.A.locus
  case neg => exact away_snc B.gx.1 h.exceptional (h.away y hc) hg hc hx
  obtain ⟨_,n,t,hd,ht,j,hj,he⟩ := hx
  let T := {P : Prime X // (D.S.divisor + D.A.divisor + D.B) P ≠ 0 ∧ B.r.f y ∈ P.locus}
  let s : T := ⟨D.S,by simp [Prime.divisor,D.distinct.symm,D.floor.2.1],hc.1⟩
  let l : T := ⟨D.A,by simp [Prime.divisor,D.distinct,D.floor.2.2.1],hc.2⟩
  have hne : j s ≠ j l := fun e => D.distinct (congrArg Subtype.val (hj e))
  obtain ⟨Z,hZ,hu,hr⟩ := local_set h hs' ha' hy t hd ht (j s) (j l) hne (he s) (he l)
  refine hZ.snc fun P hp hyP => ?_
  by_cases hexc : Order.coheight (B.r.f P.val) = 1
  case neg => rw [h.unique B.exceptional hexc];exact hu
  let Q : Prime X := ⟨_,hexc⟩
  have hn := D.dlt.1.2.1.1
  have hS : D.S ≠ Q := fun e => hy (Or.inl (by
    rw [(B.r.primeOver hn D.S).unique hs (show B.r.f P.val = D.S.val from congrArg Subtype.val e.symm)]
    exact hyP))
  have hA : D.A ≠ Q := fun e => hy (Or.inr (by
    rw [(B.r.primeOver hn D.A).unique ha (show B.r.f P.val = D.A.val from congrArg Subtype.val e.symm)]
    exact hyP))
  have hp' : (D.S.divisor+D.A.divisor+D.B) Q ≠ 0 := by rw [← hg _ P rfl];exact hp
  let R : T := ⟨Q,hp',specializes_iff_mem_closure.mp
    ((specializes_iff_mem_closure.mpr hyP).map B.r.f.continuous)⟩
  have hq : C.x ∉ Q.locus := fun h => hp' (by simp [Prime.divisor,hS,hA,no_boundary C Q h])
  exact ⟨_,hr (j R) (fun e => hS (congrArg Subtype.val (hj e.symm)))
    (fun e => hA (congrArg Subtype.val (hj e.symm))),strict_equation (P := P) (Q := Q)
      B.gx.1 h.exceptional rfl (he R) (Or.inr hq)⟩

end BCHM.Comparison.PencilBlowup
end
end

