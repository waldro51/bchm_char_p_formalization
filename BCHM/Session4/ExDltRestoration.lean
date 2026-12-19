module

public import BCHM.Types.Directed
public import BCHM.Session4.NonLocus
import BCHM.Session4.DirSNC
import BCHM.Session4.DirLow
import BCHM.Session2.DilutionDescent
import Mathlib.Tactic.Abel
import BCHM.Session4.ExDimension
import BCHM.Session4.ExGraph
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.DirSupport
import BCHM.Session4.ExSNC
import BCHM.Session4.Strict
import BCHM.Session1.ProjectiveAmple
import BCHM.Session3.GStepsSupport
import BCHM.Session5.MovContractions
import BCHM.Session5.DesModels
import BCHM.Session5.Ample

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

/-- A prime through the centre of a divisorial place has positive
pullback coefficient on a Q-factorial variety. -/
theorem positivePullbackAtPrime (f : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hfac : QFactorial X) (P : Prime X) (E : Prime Y) (hPE : f.f E.val ∈ P.locus)
    {d : ℝ} (hPull : PullbackCoeff f P.divisor E d) : 0 < d := by
  have hQ : QCartier P.divisor := hfac P.divisor <| by
    intro Q
    by_cases hQ : P = Q
    · exact ⟨1,by simp [Prime.divisor,hQ]⟩
    · exact ⟨0,by simp [Prime.divisor,hQ]⟩
  have hPeff : (0 : Divisor X) ≤ P.divisor := fun Q => by
    simp only [Finsupp.zero_apply,Prime.divisor,Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨G,hG,_,_⟩ := pullbackExists hx hy f P.divisor (realCartierOfFactorial hfac _)
  have hMem : E.val ∈ support G := by
    rw [Graphs.pull_support_eq hx hy hQ hPeff hG]
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),hPE⟩
  obtain ⟨Q,hQ,hQe⟩ := Set.mem_iUnion₂.mp hMem
  have he : Q = E := by
    have hg := specializes_iff_mem_closure.mpr hQe
    have hle := Scheme.le_iff_specializes.mpr hg
    by_contra hne
    have hlt := lt_of_le_not_ge hle (fun hr => hne (Subtype.ext
      (hg.antisymm (Scheme.le_iff_specializes.mp hr)).eq))
    have hh := Order.coheight_add_one_le hlt
    rw [E.property,Q.property] at hh
    norm_num at hh
  rw [hPull.unique (hG E) hx]
  exact ((hG E).nonneg hx hPeff).lt_of_ne (Finsupp.mem_support_iff.mp (he ▸ hQ)).symm

/-- The pullback of an effective divisor has positive coefficient at a
place centred in its support on a Q-factorial base. -/
theorem positivePullbackOnSupport (f : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hfac : QFactorial X) {D : Divisor X} (hD : 0 ≤ D) (E : Prime Y)
    (hE : f.f E.val ∈ support D) {d : ℝ} (hPull : PullbackCoeff f D E d) : 0 < d := by
  obtain ⟨P,hP,hPE⟩ := Set.mem_iUnion₂.mp hE
  have hDP : 0 < D P := (hD P).lt_of_ne (Finsupp.mem_support_iff.mp hP).symm
  let G := D-D P • P.divisor
  have hG : 0 ≤ G := by
    intro Q
    by_cases hpq : P = Q
    · subst Q
      simp [G,Prime.divisor]
    · simpa [G,Prime.divisor,hpq] using hD Q
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx hy f P.divisor (realCartierOfFactorial hfac _)
  obtain ⟨B,hB,_,_⟩ := pullbackExists hx hy f G (realCartierOfFactorial hfac _)
  have hp := positivePullbackAtPrime f hx hy hfac P E hPE (hA E)
  have hz := (hB E).nonneg hx hG
  have hc := (hB E).add_smul (hA E) (D P)
  rw [show G+D P • P.divisor = D by unfold G; abel] at hc
  rw [hPull.unique hc hx]
  exact add_pos_of_nonneg_of_pos hz (mul_pos hDP hp)

/-- No zero-discrepancy place of a Q-factorial dlt pair is centred in
the fractional boundary. Increase only that fractional boundary on a
dlt resolution. -/
theorem zeroPlaceOffFraction {p : ℕ} [CharP k p] (hp : p.Prime) (hfac : QFactorial X)
    {K B : Divisor X} (h : Dlt K B) (g : Modification Y X) (hy : IsNormal Y.S)
    (E : Prime Y) (hZero : LogDiscrepancy g K B E 0) : g.f E.val ∉ support (Fraction B) := by
  let F := Fraction B
  have hF : 0 ≤ F := by
    intro P
    change (0 : ℝ) ≤ Fraction B P
    rw [Fraction,Finsupp.filter_apply]
    split_ifs <;> first | exact h.1.1 P | exact le_rfl
  have hFr := realCartierOfFactorial hfac F
  have hs := h.1.2.1
  obtain ⟨W,a,L,G,hLG,hL,hG,_,hGmax,_,C,hC,hCunit,hSnc⟩ :=
    Directed.resolve_dlt_pencil hp h F hFr hF le_rfl
  obtain ⟨ε,hε,hεbound⟩ := upperPerturbation G C
  have hB' : SubPair K (B+ε • F) := ⟨hs.1,hs.2.1,realCartierOfFactorial hfac _⟩
  have hL' : SubPair L (G+ε • C) := ⟨hLG.1,hLG.2.1,by
    rw [← add_assoc]
    exact Session1.realAdd hLG.2.2 (Session1.realSmul (pullRCartier a hs.1 hLG.1 hFr hC) ε)⟩
  have hG' : PullsTo a (K+(B+ε • F)) (L+(G+ε • C)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hG hC ε
  have hLC : SubLC K (B+ε • F) := (Dilution.subLcCrepant a hB' hL' hL hG').mpr <|
    (sncSubLC L _ hL' (hSnc ε)).mpr fun P => by
      rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      by_cases hP : G P = 1
      · simp [hP,hCunit P hP]
      · exact (hεbound P ((hGmax P).lt_of_ne hP)).le
  intro hE
  obtain ⟨M,hM,_,_⟩ := pullbackExists hs.1 hy g F hFr
  have hMpos := positivePullbackOnSupport g hs.1 hy hfac hF E hE (hM E)
  obtain ⟨L',hL',hL'push,hEq⟩ := hZero
  have hLog : LogDiscrepancy g K (B+ε • F) E (-(ε*M E)) := by
    refine ⟨L',hL',hL'push,?_⟩
    simpa only [add_assoc,sub_zero,sub_neg_eq_add] using hEq.add_smul (hM E) ε
  obtain ⟨d,hd,hd₀⟩ := hLC.2 Y hy g E
  have he := discrepancyUnique hB' hy hLog hd
  rw [← he] at hd₀
  exact (neg_lt_zero.mpr (mul_pos hε hMpos)).not_ge hd₀

/-- Away from the images of the exceptional primes, a projective
modification to a Q-factorial base is an isomorphism at a given place centre. -/
theorem isoAtPlaceOutsideExceptional (f : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hfac : QFactorial X) {T : Variety k} (g : Modification T X)
    (hT : IsNormal T.S) (E : Prime T)
    (hAway : ∀ Q : Prime Y, Exceptional f Q → g.f E.val ∉ f.f '' Q.locus) :
    IsoAt f.f (g.f E.val) := by
  obtain ⟨A,hA,_⟩ := Session1.effectiveAmple hy f.projective
  have hAr := Session1.realCartier hA.1
  obtain ⟨H,hH,_⟩ := pushforwardUnique f hx hy A
  have hHr := realCartierOfFactorial hfac H
  obtain ⟨D,hD,hDr,hDp⟩ := pullbackExists hx hy f H hHr
  let N := D-A
  have hNr : RCartier N := Session1.realSub hDr hAr
  have hN₀ : PushesTo f N 0 := fun P Q hp => by
    simp [N,hDp P Q hp,hH P Q hp]
  have hNample : Ample f.f (-N) := by
    have hNegR : RCartier (-N) := by simpa only [N,neg_sub] using Session1.realSub hAr hDr
    apply (ampleConeCriterion _ f.projective hy _ hNegR).mpr
    intro α hα hα₀
    have he (C : Curve Y) (hC : C.Vertical f.f) : degree C (-N) = degree C A := by
      rw [show -N = A-D by simp [N],degreeSub hy C hAr hDr,
        degreePullConstant f hx hy C hC hHr hD,sub_zero]
    rw [Session1.cone_eq hNegR hAr he hα]
    exact (ampleConeCriterion _ f.projective hy _ hAr).mp (Session1.ampleOfCartier hA) α hα hα₀
  have hN : 0 ≤ N := negativity f hx hy N 0 (Session5.nefOfAmple hNample) hN₀ le_rfl
  obtain ⟨V,r,s,hV,hr⟩ := commonModel hx f g
  obtain ⟨P,hP⟩ := (s.primeOver hT E).exists
  have hCentre : f.f (r.f P.val) = g.f E.val := by
    rw [← Scheme.Hom.comp_apply,hr,Scheme.Hom.comp_apply,hP]
  have hOut : r.f P.val ∉ support N := by
    intro hMem
    obtain ⟨Q,hQ,hz⟩ := Set.mem_iUnion₂.mp hMem
    have hExc : Exceptional f Q := by
      intro hq
      exact (Finsupp.mem_support_iff.mp hQ) (hN₀ ⟨f.f Q.val,hq⟩ Q rfl)
    exact hAway Q hExc ⟨r.f P.val,hz,hCentre⟩
  obtain ⟨M,hM,_,_⟩ := pullbackExists hy hV r N hNr
  have hM₀ : M P = 0 := by
    by_contra hn
    exact hOut (Graphs.pull_support_subset hy hM (Graphs.support_of_coeff hn))
  have hMeff : 0 ≤ M := effectivePullback r hy hV N M hNr hN hM
  let b := composeModification r f
  let id := Modification.identity X
  have hComm : r.f ≫ f.f = b.f ≫ id.f := by change b.f = b.f ≫ 𝟙 _; simp
  have hIso := (Directed.isoOfZeroOnGraph r b f id hComm hy hx hV (NV.contractionOfModification f hx)
    (NV.contractionOfModification id hx) hNample (Scaling.ample_id hx Session1.realZero)
    hM (NV.pullsZero b) hMeff P (by simpa using hM₀.symm)).1
  rwa [hCentre] at hIso

/-- A crepant extraction preserves dlt if it is locally an isomorphism
at every centre of a zero-discrepancy place. -/
theorem dltCrepantNearZeros (a : Modification Y X) {K B : Divisor X} {L G : Divisor Y}
    (h : Dlt K B) (hSub : SubPair L G) (hG : 0 ≤ G)
    (hK : PushesTo a L K) (hGb : PushesTo a G B) (hPull : PullsTo a (K+B) (L+G))
    (hIso : ∀ (T : Variety k) (hT : IsNormal T.S) (g : Modification T X) (E : Prime T),
      LogDiscrepancy g K B E 0 → IsoAt a.f (g.f E.val)) : Dlt L G := by
  have hs := h.1.2.1
  have hLC : LC L G := by
    refine ⟨hG,hSub,?_⟩
    intro T hT b E
    obtain ⟨d,hd,hpos⟩ := h.1.2.2 T hT (composeModification b a) E
    exact ⟨d,(crepantDiscrepancy a b _ rfl hT K B L G hs hSub hK hPull E d).mpr hd,hpos⟩
  obtain ⟨V,hV,hzero⟩ := h.2
  let isoOpen : X.S.Opens := ⟨{x | IsoAt a.f x},by
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨O,hO,hi⟩ := hx
    exact ⟨O,fun y hy => ⟨O,hy,hi⟩,O.isOpen,hO⟩⟩
  refine ⟨hLC,a.f ⁻¹ᵁ (V ⊓ isoOpen),fun y hy => ?_,fun T hT b E hd => ?_⟩
  · exact Directed.snc_up a hs.1 hGb y hy.2 (hV _ hy.1)
  · let g := composeModification b a
    have hd' : LogDiscrepancy g K B E 0 :=
      (crepantDiscrepancy a b g rfl hT K B L G hs hSub hK hPull E 0).mp hd
    exact ⟨hzero T hT g E hd',hIso T hT g E hd'⟩

end BCHM.Session4
end
end
