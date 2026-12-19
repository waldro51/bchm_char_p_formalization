module

import BCHM.Session4.Mobile
public import BCHM.Session3.GStepsTransport
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Dilution
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session4.AdjointPush
public import BCHM.Session4.StageEquivalence
public import BCHM.Session4.DirAmple
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Adding a small ample divisor on the resolution permits the use of
the exceptional endpoint with ample fractional part. The normalized
different remains klt for this perturbation. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Inversion
open Session1 Session4 ExceptionalSteps
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
    {K B C : Divisor X} {p : ℕ} [CharP k p] {S : Prime X} {N : PrimeNormalization S}
    {a : Modification Y X}

omit [IsAlgClosed k] in
theorem add_proper {f : Y.S ⟶ X.S} {D E : Divisor X} {G H : Divisor Y}
    (hd : ProperRestriction f D G) (he : ProperRestriction f E H) (t : ℝ) :
    ProperRestriction f (D+t • E) (G+t • H) := by
  obtain ⟨m,c,A,ha,rfl,h⟩ := hd
  obtain ⟨n,b,B,hb,rfl,g⟩ := he
  refine ⟨m+n,Fin.append c (fun i => t*b i),Fin.append A B,?_,?_,fun Q => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hb]
  · simp [Fin.sum_univ_add,Finset.smul_sum,mul_smul]
  obtain ⟨a,s,hs,hG⟩ := h Q
  obtain ⟨a',s',hs',hH⟩ := g Q
  refine ⟨Fin.append a a',Fin.append s s',?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hs _
    · simpa using hs' _
  · rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hG,hH,Fin.sum_univ_add,Finset.mul_sum]
    simp only [Fin.append_left,Fin.append_right,mul_assoc]

private theorem small_restriction (hp : p.Prime) (hx : IsNormal X.S) (hc : RCartier C)
    (he : 0 ≤ C) (hC : C S = 0) {L Θ : Divisor N.T}
    (hr : ProperRestriction N.ν (K+S.divisor+B) (L+Θ)) (hk : KltPair L Θ) :
    ∃ (t : ℚ) (Θ' : Divisor N.T), 0 < (t:ℝ) ∧ (t:ℝ) ≤ 1 ∧
      ProperRestriction N.ν (K+S.divisor+(B+(t:ℝ) • C)) (L+Θ') ∧ KltPair L Θ' := by
  obtain ⟨J,hJ⟩ := Adjunction.properReal hx (generic_prime N).1 C hc hC
  have hcar : RCartier J := by
    obtain ⟨r,c,A,F,hF,-,h⟩ := restrictProper hx (g := N.ν) hJ
    exact ⟨r,c,F,fun i => (hF i).2.1,h⟩
  have hpos : 0 ≤ J := by
    intro Q
    obtain ⟨r,c,A,_,ha,hQ⟩ := hJ
    obtain ⟨u,v,hu,hv⟩ := hQ Q
    rw [Finsupp.zero_apply,hv]
    refine nonnegative_restriction hx c Q u v (f := N.ν) (fun i => ?_) C he (fun P hP => ?_)
    · obtain ⟨⟨_,_,ht,_⟩,hres,hv⟩ := hu i
      exact ⟨ht,hres,hv⟩
    · rw [ha,Finset.sum_apply']
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨U,hU,_,heq⟩ := (hu i).1
      rw [Finsupp.smul_apply,smul_eq_mul,heq P (hP.mem_open U.isOpen hU)]
  obtain ⟨δ,hδ,hopen⟩ := kltSmallAddition hp L Θ J hk hcar hpos
  obtain ⟨t,ht,hu⟩ := exists_rat_btwn (lt_min hδ zero_lt_one)
  exact ⟨t,Θ+(t:ℝ) • J,ht,(lt_min_iff.mp hu).2.le,
    by simpa only [add_assoc] using add_proper hr hJ (t:ℝ),
    hopen _ ht.le (lt_min_iff.mp hu).1.le⟩

/-- The finite list of exceptional divisors comes from a single
Cartier divisor supplied by the resolution. -/
private theorem enumerate_floor (J : Divisor Y)
    (hJ : ∀ P : Prime Y, J P ≠ 0 ↔ Exceptional a P) :
    ∃ (r : ℕ) (E : Fin r → Prime Y), Enumerates a E := by
  let e := (Fintype.equivFin (↥J.support)).symm
  refine ⟨_,fun i => (e i).val,Subtype.val_injective.comp e.injective,fun P => ?_⟩
  change _ ↔ Exceptional a P
  rw [← hJ,← Finsupp.mem_support_iff]
  exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property,
    fun h => ⟨e.symm ⟨P,h⟩,by simp⟩⟩

private theorem ample_variation (hp : p.Prime) (R : FullFloor a K B) :
    ∃ C : Divisor Y, 0 ≤ C ∧ RationalDiv C ∧ Ample a.f C ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → Dlt R.L (R.G+t • C) ∧ AmpleFraction a.f (R.G+t • C) ∧
        ∀ Q, (R.G+t • C) Q = 1 ↔ R.G Q = 1 := by
  have hy := R.dlt.1.2.1.1
  obtain ⟨A,hA,-⟩ := effectiveAmple hy a.projective
  have hAs := Directed.semiample_of_ample hy _ (ampleOfCartier hA)
  obtain ⟨C,hC,hl,hq,-,hD⟩ := Dilution.dltPerturbation hp a.f a.projective R.L R.G A
    R.dlt hAs 1 one_pos
  have hc := BPF.ampleOfRealEquivalent hy a.projective
    (realCartierOfFactorial R.fac C) (ampleOfCartier hA) hl
  refine ⟨C,hC,hq (Directed.ample_multiple hy _ hA),hc,?_⟩
  intro t ht ht'
  obtain ⟨hd,_,hf⟩ := hD t ht.le (by simpa using ht')
  refine ⟨hd,⟨t • C,smul_nonneg ht.le hC,Session4.ampleScale hc ht,?_⟩,hf⟩
  intro Q
  rw [Fraction,Finsupp.filter_apply]
  split
  · rw [Finsupp.add_apply]
    exact le_add_of_nonneg_left (R.dlt.1.1 Q)
  · rename_i hnot
    have hQ := not_not.mp hnot
    have h1 := (hf Q).mp hQ
    rw [Finsupp.add_apply,h1] at hQ
    linarith


private theorem transfer (h : SubPair K B) {L G : Divisor Y}
    (hLp : PushesTo a L K) (hGp : PushesTo a G B)
    (hf : ∀ Q, Exceptional a Q → G Q = 1) (φ : BirationalContraction a.f)
    {L' G' : Divisor φ.Y} (hfac : QFactorial φ.Y)
    (hL : TransformsTo φ L L') (hG : TransformsTo φ G G')
    (hdlt : Dlt L' G') (hne : Nef φ.ρ (L'+G')) :
    ∃ (b : Modification φ.Y X) (R : FullFloor b K B), Nef b.f (R.L+R.G) := by
  have := φ.b.birational.isDominant
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational φ.ρ φ.projective
    (Resolution.birational_of_section φ.b.f φ.ρ
      (by rw [← φ.overBase]; exact φ.a.birational.comp a.birational))
  have hcomp (E : Prime φ.W) (P : Prime Y) (Q : Prime φ.Y)
      (hP : φ.a.f E.val = P.val) (hQ : φ.b.f E.val = Q.val) : a.f P.val = b.f Q.val := by
    rw [← hP, ← hQ, ← Scheme.Hom.comp_apply, φ.overBase, Scheme.Hom.comp_apply, hb]
  have hpush {F : Divisor Y} {F' : Divisor φ.Y} {F₀ : Divisor X}
      (ht : TransformsTo φ F F') (hp : PushesTo a F F₀) : PushesTo b F' F₀ := by
    intro S Q hS
    obtain ⟨E, hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime Y := ⟨φ.a.f E.val, φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    exact (ht E P Q rfl hE).trans (hp S P ((hcomp E P Q rfl hE).trans hS))
  have hfloor (Q : Prime φ.Y) (hQ : Exceptional b Q) : G' Q = 1 := by
    obtain ⟨E, hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime Y := ⟨φ.a.f E.val, φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    have hP : Exceptional a P := by
      change Order.coheight (a.f P.val) ≠ 1
      rwa [hcomp E P Q rfl hE]
    exact (hG E P Q rfl hE).trans (hf P hP)
  obtain ⟨D,hD,-⟩ := pullbackExists h.1 φ.normal b _ h.2.2
  refine ⟨b,⟨L',G',hdlt,hfac,hpush hL hLp,hpush hG hGp,hfloor,D,hD⟩,?_⟩
  change Nef b.f (L'+G')
  rwa [hb]

private theorem along_mono (h : SubPair K B) (hle : B ≤ C)
    (hc : Along K C S.locus false) : Along K B S.locus false := by
  obtain ⟨hc,V,hV,hp⟩ := hc
  refine ⟨h,V,hV,fun W hw a E hE => ?_⟩
  obtain ⟨d,⟨L,hl,hpush,hd⟩,hn,-⟩ := hp W hw a E hE
  obtain ⟨M,hm,_⟩ := pullbackExists h.1 hw a _ (realSub hc.2.2 h.2.2)
  have hpos := (hm E).nonneg h.1 (sub_nonneg.mpr (add_le_add_right hle K))
  refine ⟨d+M E,⟨L,hl,hpush,?_⟩,add_nonneg hn hpos,by simp⟩
  have he := hd.add_smul (hm E) (-1)
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at he
  exact he

/-- The exceptional endpoint is only needed on a regular resolution with
a rational boundary containing a relatively ample fractional summand.
After pushing down that summand, choose its size using openness of klt
on the normalized component and finally lower the ambient boundary. -/
theorem lcNear_of_exceptional (hp : p.Prime) (hd : InRange p X)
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
  refine of_boundary hp hd hx h he hr hs ha hk ?_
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
    (separates_exceptional hp hd hsub' (by simp [C',hS,hAS]) hres hpr' hk' R' hne hF)
    (sat b (Session3.Models.contractionOfModification b hn) R'.dlt.1.2.1.1)

end BCHM.Graphs.Inversion
end
