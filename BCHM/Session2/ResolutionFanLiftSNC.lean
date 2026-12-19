module

public import BCHM.Session2.ResolutionFanParameters
import BCHM.Divisors
import BCHM.Session3.ParameterForms
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Transport of the simple crossing charts. All non-axis branches
through the point are unchanged, since their generic equations
are units over the generic crossing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

variable {C : Crossing D} {E : Fin (m+1) → Prime Y} {y : Y.S} {P : Prime Y} {Q : Prime X}

theorem strict_equation (hnorm : IsNormal Y.S)
    (hex : ∀ L : Prime Y, Order.coheight (a.f L.val) ≠ 1 → a.f L.val = C.x) (e : a.f P.val = Q.val)
    {s : X.S.presheaf.stalk (a.f y)}
    (hs : LocalEquation Q.divisor (a.f y) (atField X (a.f y) s))
    (hv : a.f y ∉ D.S.locus ∩ D.A.locus ∨ C.x ∉ Q.locus) :
    LocalEquation P.divisor y (atField Y y (a.f.stalkMap y s)) := by
  obtain ⟨U,hU,hs⟩ := hs
  have hx := D.dlt.1.2.1.1
  change LocalEquation P.divisor y (algebraMap _ Y.S.functionField (a.f.stalkMap y s))
  rw [a.pull_stalk]
  apply equation_of_generization _ _ ((map_ne_zero_iff _ a.pull.injective).mpr hs.1)
  intro L hl
  have hm := (hl.map a.f.continuous).mem_open U.isOpen hU
  by_cases hh : Order.coheight (a.f L.val) = 1
  · let R : Prime X := ⟨_,hh⟩
    rw [a.ord_pull hx hnorm L R rfl,← hs.2 R hm]
    have hiff : P = L ↔ Q = R := ⟨fun eq => Subtype.ext (e.symm.trans
      (congrArg (fun T : Prime Y => a.f T.val) eq)),fun eq => (a.primeOver hx Q).unique e
        (congrArg Subtype.val eq.symm)⟩
    simp only [Prime.divisor,Finsupp.single_apply,hiff]
  have hl' := hex L hh
  have hn : C.x ∉ Q.locus := hv.resolve_left fun h =>
    h (by rw [C.cut];exact specializes_iff_mem_closure.mp (hl' ▸ hl.map a.f.continuous))
  have hne : P ≠ L := fun eq => hh (by rw [← eq,e,Q.property])
  have hf : LocalEquation Q.divisor C.x 1 := by simpa using away Q hn 1
  obtain ⟨V,hV,hf⟩ := hf
  have he := (hs.pullCoeff a L hm).unique (hf.pullCoeff a L (by rwa [hl'])) hx
  change P.divisor L = (ord L (a.pull (atField X (a.f y) s)) : ℝ)
  rw [he]
  simp [Prime.divisor,hne,ord]

theorem away_snc (hnorm : IsNormal Y.S)
    (hex : ∀ L : Prime Y, Order.coheight (a.f L.val) ≠ 1 → a.f L.val = C.x)
    (hiso : Function.Bijective (a.f.stalkMap y).hom) {G : Divisor Y}
    (hg : PushesTo a G (D.S.divisor+D.A.divisor+D.B))
    (hy : a.f y ∉ D.S.locus ∩ D.A.locus)
    (hs : SNCAt (D.S.divisor+D.A.divisor+D.B) (a.f y)) : SNCAt G y := by
  obtain ⟨_,n,t,hd,ht,j,hj,he⟩ := hs
  let e := RingEquiv.ofBijective _ hiso
  have hb : Parameters Y y (Set.range (e ∘ t)) := by
    refine ⟨Set.finite_range _,?_,?_⟩
    · rw [Set.range_comp,← Ideal.map_span,ht,map_ringEquiv_maximalIdeal]
    rw [← e.ringKrullDim,hd]
    exact_mod_cast (show (Set.range (e ∘ t)).ncard ≤ n by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.finite_univ (α := Fin n))).trans (by simp [Set.ncard_univ,Nat.card_eq_fintype_card]))
  refine hb.snc fun P hp hyP => ?_
  have hm := (specializes_iff_mem_closure.mpr hyP).map a.f.continuous
  have hc : Order.coheight (a.f P.val) = 1 := by
    by_contra hn
    have hh := hex P hn
    exact hy (by rw [C.cut];exact specializes_iff_mem_closure.mp (hh ▸ hm))
  let Q : Prime X := ⟨_,hc⟩
  let R : {L : Prime X // (D.S.divisor+D.A.divisor+D.B) L ≠ 0 ∧ a.f y ∈ L.locus} :=
    ⟨Q,by rw [← hg _ P rfl];exact hp,specializes_iff_mem_closure.mp hm⟩
  exact ⟨_,⟨j R,rfl⟩,strict_equation (P := P) (Q := Q) hnorm hex rfl (he R) (Or.inl hy)⟩

theorem Realized.strict (h : Realized C F a N E) (e : a.f P.val = Q.val)
    {s : X.S.presheaf.stalk (a.f y)}
    (hs : LocalEquation Q.divisor (a.f y) (atField X (a.f y) s))
    (hv : a.f y ∉ D.S.locus ∩ D.A.locus ∨ C.x ∉ Q.locus) :
    LocalEquation P.divisor y (atField Y y (a.f.stalkMap y s)) := by
  exact strict_equation h.model.normal (h.model.exceptional C) e hs hv

theorem Realized.snc_away (h : Realized C F a N E) {G : Divisor Y}
    (hg : PushesTo a G (D.S.divisor+D.A.divisor+D.B))
    (hy : a.f y ∉ D.S.locus ∩ D.A.locus)
    (hs : SNCAt (D.S.divisor+D.A.divisor+D.B) (a.f y)) : SNCAt G y := by
  exact away_snc h.model.normal (h.model.exceptional C) (h.model.away y hy) hg hy hs

theorem Realized.snc (h : Realized C F a N E) {G : Divisor Y}
    (hg : PushesTo a G (D.S.divisor+D.A.divisor+D.B))
    (hs : SNCAt (D.S.divisor+D.A.divisor+D.B) (a.f y)) : SNCAt G y := by
  by_cases hy : a.f y ∈ D.S.locus ∩ D.A.locus
  case neg => exact h.snc_away hg hy hs
  obtain ⟨_,n,t,hd,ht,j,hj,he⟩ := hs
  let T := {P : Prime X // (D.S.divisor + D.A.divisor + D.B) P ≠ 0 ∧ a.f y ∈ P.locus}
  let S : T := ⟨D.S,by simp [Prime.divisor,D.distinct.symm,D.floor.2.1],hy.1⟩
  let A : T := ⟨D.A,by simp [Prime.divisor,D.distinct,D.floor.2.2.1],hy.2⟩
  have hne : j S ≠ j A := fun e => D.distinct (congrArg Subtype.val (hj e))
  obtain ⟨i,u,v,Z,hc,hZ,hu,hv,hr⟩ := h.model.cone y t hd ht (j S) (j A) hne hy (he S) (he A)
  obtain ⟨hu',hv'⟩ := hc.equations h
  refine hZ.snc fun P hp hyP => ?_
  by_cases hm : P ∈ Set.range E
  · obtain ⟨l,rfl⟩ := hm
    rcases hc.locate (specializes_iff_mem_closure.mpr hyP) (h.weight l) with rfl|rfl
    · exact ⟨u,hu (equation_nonunit one_pos hyP (by simpa [atField] using hu')),hu'⟩
    exact ⟨v,hv (equation_nonunit one_pos hyP (by simpa [atField] using hv')),hv'⟩
  have hh : Order.coheight (a.f P.val) = 1 := by_contra fun hn => hm (h.exceptional _ hn)
  let Q : Prime X := ⟨_,hh⟩
  have hx := D.dlt.1.2.1.1
  have hS : D.S ≠ Q := fun e => hm ⟨0,(a.primeOver hx D.S).unique h.centres.1
    (congrArg Subtype.val e.symm)⟩
  have hA : D.A ≠ Q := fun e => hm ⟨Fin.last m,(a.primeOver hx D.A).unique h.centres.2.1
    (congrArg Subtype.val e.symm)⟩
  have hp' : (D.S.divisor+D.A.divisor+D.B) Q ≠ 0 := by rw [← hg _ P rfl];exact hp
  let R : T := ⟨Q,hp',specializes_iff_mem_closure.mp
    ((specializes_iff_mem_closure.mpr hyP).map a.f.continuous)⟩
  have hn : C.x ∉ Q.locus := fun h => hp' (by simp [Prime.divisor,hS,hA,no_boundary C Q h])
  exact ⟨_,hr (j R) (fun e => hS (congrArg Subtype.val (hj e.symm)))
    (fun e => hA (congrArg Subtype.val (hj e.symm))),h.strict (P := P) (Q := Q) rfl
      (he R) (Or.inr hn)⟩

end BCHM.Comparison.FanBlowup
end
end

