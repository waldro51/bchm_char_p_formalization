module

public import BCHM.Session1.CriticalAdjunction
public import BCHM.Session3.GStepsInversionEndpoint

import all BCHM.Session3.GStepsInversion
import all BCHM.Session3.GStepsTransport
import all BCHM.Session3.GStepsInversionEndpoint
import Mathlib.Tactic.Abel
import BCHM.Session3.Rational
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

/-! Inversion with an exceptional endpoint in the ambient dimension.
We use the normalized branch only for the dlt and coefficient tests.
The exceptional program is supplied below by the two-floor comparison. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Inversion
open Session1 Session4 ExceptionalSteps
variable {k : Type u} [Field k] {X Y W T : Variety k} {K B C : Divisor X}
    {p : ℕ} {S : Prime X} {N : PrimeNormalization S}
theorem of_boundary_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (hx : QFactorial X) (h : Plt K S.divisor) (he : 0 ≤ B) (hr : RationalDiv B)
    (hs : B S = 0) {L Θ : Divisor N.T} (ha : IsDifferent N K B L Θ) (hk : KltPair L Θ)
    (step : ∀ C : Divisor X, RationalDiv C → C S = 0 → IsBoundary (S.divisor+C) →
      IsDifferent N K C L Θ → Along K (S.divisor+C) S.locus false) :
    Along K (S.divisor+B) S.locus false := by
  let meets := fun P : Prime X => (S.locus ∩ P.locus).Nonempty
  let C := B.filter meets
  have hc (P : Prime X) : C P = if meets P then B P else 0 := Finsupp.filter_apply _ _ _
  have hz : S.locus ⊆ (support (B-C))ᶜ := by
    intro x hx hmem
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hmem
    exact Finsupp.mem_support_iff.mp hP (by simp [hc,show meets P from ⟨x,hx,hxP⟩])
  have hC : RationalDiv C := by
    intro P
    by_cases hm : meets P
    · rw [hc,ite_eq_left hm]; exact hr P
    · exact ⟨0,by simp [hc,hm]⟩
  have hq : QCartier (B-C) := by
    apply rationalCartierOfReal (realCartierOfFactorial hx _)
    intro P
    obtain ⟨q,hq⟩ := hr P
    obtain ⟨r,hr⟩ := hC P
    exact ⟨q-r,by simp [hq,hr]⟩
  have hs' : C S = 0 := by simp [hc,hs]
  have hb : IsBoundary (S.divisor+C) := by
    constructor
    · intro P
      by_cases e : S = P
      · subst P; simp [Prime.divisor,hs']
      by_cases hm : meets P
      · simpa [Prime.divisor,e,hc,hm] using he P
      simp [Prime.divisor,e,hc,hm]
    · intro P
      by_cases e : S = P
      · subst P; simp [Prime.divisor,hs']
      by_cases hm : meets P
      · simpa [Prime.divisor,e,hc,hm] using
          (Bounded.Meeting.meetingCoefficientCritical hp K B h hx he hs N L Θ ha hk P hm).le
      simp [Prime.divisor,e,hc,hm]
  obtain ⟨_,K',hl,hres,hpr⟩ := ha
  have h' := subtract_proper hpr (proper_away (N := N) _ hq hz)
  rw [show K'+S.divisor+B-(B-C) = K'+S.divisor+C by abel,sub_zero] at h'
  exact extend_along hx (step C hC hs' hb ⟨hs',K',hl,hres,h'⟩) (by simpa using hz)
end BCHM.Graphs.Inversion
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Inversion
open Session1 Session4 ExceptionalSteps
variable {k : Type u} [Field k] {X Y W T : Variety k} {K B C : Divisor X}
    {p : ℕ} {S : Prime X} {N : PrimeNormalization S}
    {f : Y.S ⟶ X.S} {r : ℕ}
variable {a : Modification Y X}
attribute [local instance] Variety.scalars
variable [IsAlgClosed k] [CharP k p]
theorem separates_exceptional_through_char (hp : p.Prime) (hd : ThroughChar p X)
    (h : SubPair K (S.divisor+B)) (hs : B S = 0)
    {L Θ : Divisor N.T} (hres : ResiduePair N K L)
    (hr : ProperRestriction N.ν (K+S.divisor+B) (L+Θ)) (hk : KltPair L Θ)
    (R : FullFloor a K (S.divisor+B)) (hne : Nef a.f (R.L+R.G))
    {E : Prime Y} (he : a.f E.val = S.val) (P : Prime Y) (hex : Exceptional a P) :
    Disjoint E.locus P.locus := by
  have hy := R.dlt.1.2.1.1
  have hd' : ThroughChar p Y := ⟨hd.1,by rw [dimensionOfModification a]; exact hd.2⟩
  have hEP : E ≠ P := by rintro rfl; exact hex (by rw [he]; exact S.property)
  have hq : QCartier P.divisor := by
    apply R.fac
    intro F
    by_cases g : P = F
    · exact ⟨1,by simp [Prime.divisor,g]⟩
    · exact ⟨0,by simp [Prime.divisor,g]⟩
  obtain ⟨M,_,him,_⟩ := normalizeFloor E
  obtain ⟨b,hsq⟩ := normalized_square h.1 he M N
  obtain ⟨L',hL',hlift,hm⟩ := residue_frames M b h.1 hy he hsq hres
    R.dlt.1.2.1.2.1 R.canonical
  let C := R.G-E.divisor
  have hC : E.divisor+C = R.G := by simp [C]
  have hE : R.G E = 1 := by rw [R.boundary S E he]; simp [Prime.divisor,hs]
  have hz : C E = 0 := by simp [C,Prime.divisor,hE]
  have hD : Dlt R.L (E.divisor+C) := hC.symm ▸ R.dlt
  have hlin : LinEq R.L R.L := ⟨1,one_ne_zero,by simp [ord]⟩
  obtain ⟨Θ',hrr⟩ := Bounded.Meeting.restrictBranch R.L C hD.1 hz M R.L L' hlin hm
  have hfloor := (Bounded.Meeting.dltAdjunctionCritical hp hd' R.L C hD hz R.fac M L' Θ'
    ⟨hz,R.L,hlin,hm,hrr⟩).2.2.2
  rw [add_assoc,hC] at hrr
  rw [add_assoc] at hr
  have hle : R.L + R.G ≤ R.D := sub_nonpos.mp (nefSign h R hne)
  apply Set.disjoint_iff_inter_eq_empty.mpr
  by_contra hn
  obtain ⟨Q,hQ⟩ := Adjunction.branchMeetsPrime hy M.normal E P hEP hq M.ν him.ge
    (Set.nonempty_iff_ne_empty.mpr hn)
  have hcP : C P = 1 := by simp [C,R.floor P hex,Prime.divisor,hEP]
  have hmem : Q.val ∈ FloorLocus Θ' := by
    rw [hfloor]
    exact Set.mem_iUnion₂.mpr ⟨P,hcP,hQ⟩
  obtain ⟨Q',hQ',hsp⟩ := Set.mem_iUnion₂.mp hmem
  obtain ⟨v,hv,hcmp⟩ := compare_restrictions M b hsq h.1 hy h.2.2
    (by rw [← add_assoc]; exact adjoint_zero h.1 N hres hs) hr R.pull hle hrr Q'
  obtain ⟨J,hJ,hpush,hlog⟩ := hk.2.2 M.T M.normal b
  have hj : J = L' := (canonicalLift b N.normal M.normal L hk.1.2.1).unique
    ⟨hJ,hpush⟩ ⟨hL',hlift⟩
  obtain ⟨δ,hδ,hlt⟩ := hlog Q'
  rw [hv.unique hδ N.normal,Finsupp.add_apply,hQ',← hj,add_comm] at hcmp
  exact hlt.not_ge hcmp

end BCHM.Graphs.Inversion
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Inversion
open Session1 Session4 ExceptionalSteps
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
    {K B C : Divisor X} {p : ℕ} [CharP k p] {S : Prime X} {N : PrimeNormalization S}
    {a : Modification Y X}
theorem lcNear_of_exceptional_through_char (hp : p.Prime) (hd : ThroughChar p X)
    (hx : QFactorial X) (h : Plt K S.divisor) (he : 0 ≤ B) (hr : RationalDiv B)
    (hs : B S = 0) {L Θ : Divisor N.T} (ha : IsDifferent N K B L Θ) (hk : KltPair L Θ)
    (endpoint : ∀ {Y : Variety k} (a : Modification Y X), IsNormal X.S → Regular Y →
      QFactorial Y → ∀ L G : Divisor Y, Dlt L G → RationalDiv G → ∀ {r : ℕ} (E : Fin r → Prime Y),
      Enumerates a E → (∀ i, G (E i) = 1) → AmpleFraction a.f G →
      ∃ (φ : BirationalContraction a.f) (L' G' : Divisor φ.Y), QFactorial φ.Y ∧
        TransformsTo φ L L' ∧ TransformsTo φ G G' ∧ Dlt L' G' ∧ Nef φ.ρ (L'+G'))
    (sat : ∀ {Y : Variety k} (a : Modification Y X), Contraction a.f → IsNormal Y.S →
      ∀ D : Divisor Y, 0 ≤ D → Nef a.f (-D) → ∀ x : X.S, IsClosed ({x} : Set X.S) →
      x ∈ a.f '' support D → a.f ⁻¹' {x} ⊆ support D) :
    Along K (S.divisor+B) S.locus false := by
  refine of_boundary_through_char hp hd hx h he hr hs ha hk ?_
  intro C hC hS hb hres
  obtain ⟨_,K',⟨t,ht⟩,hres,hpr⟩ := hres
  have hK := h.1.2.1.2.1
  have hK' : IsCanonical K' := by simpa only [add_sub_cancel] using hK.changeFrame ht
  apply along_principal (canonicalRatio K K' hK hK')
  have hn := h.1.2.1.1
  have hsub : SubPair K' (S.divisor+C) := ⟨hn,hK',realCartierOfFactorial hx _⟩
  have hrat : RationalDiv (S.divisor+C) := by
    intro P
    obtain ⟨q,hq⟩ := hC P
    by_cases g : S = P
    · exact ⟨1+q,by simp [Prime.divisor,g,hq]⟩
    · exact ⟨q,by simp [Prime.divisor,g,hq]⟩
  obtain ⟨Y,a,R,J,_,_,_,hJ,hrG,hsnc⟩ := initialFullFloor hp hsub hb hrat
  obtain ⟨U,hU,hUrat,_,hD⟩ := ample_variation hp R
  obtain ⟨A,hA,-⟩ := pushforwardUnique a hn R.dlt.1.2.1.1 U
  have hAn : 0 ≤ A := by
    intro P
    obtain ⟨Q,hQ,-⟩ := a.primeOver hn P
    rw [← hA P Q hQ]
    exact hU Q
  have hAS : A S = 0 := by
    obtain ⟨Q,hQ,-⟩ := a.primeOver hn S
    have hone : R.G Q = 1 := by rw [R.boundary S Q hQ]; simp [Prime.divisor,hS]
    have heq := ((hD 1 one_pos le_rfl).2.2 Q).mpr hone
    simpa [hone,hA S Q hQ] using heq
  obtain ⟨r,Θ',hr,hr',hpr',hk'⟩ := small_restriction hp hn (realCartierOfFactorial hx A)
    hAn hAS hpr hk
  let C' := C+(r:ℝ) • A
  let G := R.G+(r:ℝ) • U
  have hsub' : SubPair K' (S.divisor+C') := ⟨hn,hK',realCartierOfFactorial hx _⟩
  have hG : PushesTo a G (S.divisor+C') := by
    intro P Q he
    simp only [C',G,Finsupp.add_apply,Finsupp.smul_apply,R.boundary P Q he,hA P Q he,add_assoc]
  have hGr : RationalDiv G := by
    intro P
    obtain ⟨q,hq⟩ := hrG P
    obtain ⟨s,hs⟩ := hUrat P
    exact ⟨q+r*s,by simp [G,hq,hs]⟩
  obtain ⟨hD,hfrac,hfloor⟩ := hD (r:ℝ) hr hr'
  have hf (Q : Prime Y) (he : Exceptional a Q) : G Q = 1 := (hfloor Q).mpr (R.floor Q he)
  obtain ⟨m,E,hE⟩ := enumerate_floor (a := a) J hJ
  obtain ⟨φ,L',G',hfac,hL,hG',hdlt,hne⟩ := endpoint a hn (fun x => (hsnc x).1) R.fac
    R.L G hD hGr E hE (fun i => hf _ ((hE.2 _).mp (Set.mem_range_self i))) hfrac
  obtain ⟨b,R',hne⟩ := transfer hsub' R.canonical hG hf φ hfac hL hG' hdlt hne
  obtain ⟨F,hF,-⟩ := b.primeOver hn S
  apply along_mono (C := S.divisor+C') hsub
    (add_le_add_right (le_add_of_nonneg_right (smul_nonneg hr.le hAn)) _)
  exact along_of_separated hsub' R' hne hF
    (separates_exceptional_through_char hp hd hsub' (by simp [C',hS,hAS]) hres hpr' hk' R' hne hF)
    (sat b (Session3.Models.contractionOfModification b hn) R'.dlt.1.2.1.1)

end BCHM.Graphs.Inversion
end
