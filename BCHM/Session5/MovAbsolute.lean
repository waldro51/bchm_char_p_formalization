module

public import BCHM.Session5.Ample
public import BCHM.Session5.DesFreePull
public import BCHM.Session5.MovBases
import BCHM.Session2.FoundationsLift
import BCHM.Session4.DirAmple
import BCHM.Session5.DesNef
import BCHM.Session5.GlobalFrames
import BCHM.Session5.Principal
import BCHM.Session5.Relative
import BCHM.Session5.TwistDescent
import BCHM.Session5.Twists
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! An absolutely nef and relatively ample divisor becomes ample
after adding the pullback of any ample polarization on the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {f : X.S ⟶ Z.S}

lemma nonnegativeRay (hp : ProjectiveOver π) (hx : IsNormal X.S) {D : Divisor X}
    (hn : Nef π D) {α : CurveClass X} (hα : α ∈ Cone π) : 0 ≤ α D :=
  cone_nonneg hn.1 ((nefCurveCriterion _ hp hx _ hn.1).mp hn) hα

set_option maxHeartbeats 1000000 in
lemma ignoresTwist (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hz : ProjectiveOver ζ) (hd : IsNormal Z.S) (hs : Function.Surjective f)
    (he : f ≫ ζ = π) {H : Divisor Z} {G : Divisor X} (hh : Ample ζ H)
    (hg : Restricts f H G) {α : CurveClass X} (hα : α ∈ Cone π) (h0 : α G = 0)
    {M : Divisor X} (hm : BaseTwist f M) : α M = 0 := by
  obtain ⟨L,hL,hl⟩ := Session5.descendTwist f (𝟙 Z.S) hs (D := M)
    (by rw [Category.comp_id];exact hm)
  have hr : Restricts f L M :=
    ⟨1,fun _ => 1,fun _ => L,fun _ => M,fun _ => hl,by simp,by simp⟩
  obtain ⟨ε,hε,h⟩ := ampleOpen ζ hz hd H L hh (realCartier hL.1)
  have hgn := nefOfRestriction hd hx hp hz f he (Session5.nefOfAmple hh) hg
  have ht (t : ℝ) (ht : |t| < ε) : 0 ≤ t * α M := by
    have hn := nefOfRestriction hd hx hp hz f he
      (Session5.nefOfAmple (h t ht)) (restrictLinear hg hr t)
    have hle := nonnegativeRay hp hx hn hα
    rwa [cone_linear hx hgn.1 (realCartier hm.1) t hα,h0,zero_add] at hle
  obtain ⟨t,ht',hte⟩ := exists_between hε
  have hp' := ht t (by rwa [abs_of_pos ht'])
  have hn' := ht (-t) (by rwa [abs_neg,abs_of_pos ht'])
  exact (mul_eq_zero.mp (show t * α M = 0 by linarith)).resolve_left ht'.ne'

lemma coneZero (hx : IsNormal X.S) {α : CurveClass X} (hα : α ∈ Cone π) :
    α 0 = 0 := by
  have h := cone_linear hx realZero realZero 1 hα
  simpa using h.symm

lemma relativeNonneg (hx : IsNormal X.S) {α : CurveClass X} (hα : α ∈ Cone π)
    (h : ∀ M : Divisor X, BaseTwist f M → α M = 0) {D : Divisor X}
    (hd : AmpleCartier f D) : 0 ≤ α D := by
  obtain ⟨m,hm,hgen⟩ := Directed.ample_multiple hx D hd
  obtain ⟨M,N,hM,hsp⟩ := Session5.generatedTwist hx hgen
  have hcart : Cartier (m • D + N • M) := by
    intro x
    obtain ⟨s,hs⟩ := hsp x
    obtain ⟨hu,O,ho,hs'⟩ := (show GeneratesAt _ 1 s.f x from hs)
    refine ⟨O,s.f⁻¹,ho,inv_ne_zero hu,fun P hp => ?_⟩
    have he := hs' P hp
    rw [Nat.cast_one,one_mul] at he
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    unfold ord at he
    linarith
  have hle : 0 ≤ α (m • D + N • M) := by
    refine cone_nonneg (realCartier hcart) (fun C _ => ?_) hα
    obtain ⟨s,hs⟩ := hsp (C.f (genericPoint C.T.S))
    exact sectionDegree hx C hcart ((unroundedSectionTest _ _ _ _ s.ne).mpr
      (fun P _ => by simpa only [Nat.cast_one,one_mul] using s.nn P)) hs
  have hscale := cone_linear hx realZero (realCartier hd.1) (m : ℝ) hα
  rw [zero_add,coneZero hx hα,zero_add] at hscale
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    cone_linear hx (realSmul (realCartier hd.1) _) (realCartier hM.1) _ hα,h M hM,
    mul_zero,add_zero,hscale] at hle
  exact nonneg_of_mul_nonneg_right hle (Nat.cast_pos.mpr hm)

lemma relativeRealNonneg (hx : IsNormal X.S) {α : CurveClass X} (hα : α ∈ Cone π)
    (h : ∀ M : Divisor X, BaseTwist f M → α M = 0) {D : Divisor X}
    (hd : Ample f D) : 0 ≤ α D := by
  obtain ⟨n,c,L,hL,rfl⟩ := hd
  suffices ∀ s : Finset (Fin (n+1)), 0 ≤ α (∑ i ∈ s, c i • L i) by exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,coneZero hx hα]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm,
      cone_linear hx (realSum _ _ fun j => realSmul (realCartier (hL j).2.1) _)
        (realCartier (hL i).2.1) _ hα]
    exact add_nonneg ih (mul_nonneg (hL i).1.le (relativeNonneg hx hα h (hL i).2))

set_option maxHeartbeats 1000000 in
theorem ampleAfterBase (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hz : ProjectiveOver ζ) (hd : IsNormal Z.S) (hf : ProjectiveOver f)
    (hs : Function.Surjective f) (he : f ≫ ζ = π)
    {H : Divisor Z} {G D : Divisor X} (hh : Ample ζ H) (hg : Restricts f H G)
    (hd' : Ample f D) (hn : Nef π D) : Ample π (D+G) := by
  have hgn := nefOfRestriction hd hx hp hz f he (Session5.nefOfAmple hh) hg
  refine (ampleConeCriterion π hp hx _ (realAdd hn.1 hgn.1)).mpr ?_
  intro α hα hne
  have h₁ := nonnegativeRay hp hx hn hα
  have h₂ := nonnegativeRay hp hx hgn hα
  have heq := cone_linear hx hn.1 hgn.1 1 hα
  rw [one_smul,one_mul] at heq
  by_contra! h
  have h0 : α G = 0 := by linarith
  have ht (M) (h : BaseTwist f M) := ignoresTwist hp hx hz hd hs he hh hg hα h0 h
  obtain ⟨A,hA,_⟩ := effectiveAmple hx hp
  have ha := ampleOfCartier hA
  have hpos := (ampleConeCriterion π hp hx _ (ampleReal ha)).mp ha α hα hne
  obtain ⟨ε,hε,hopen⟩ := ampleOpen f hf hx _ A hd' (ampleReal ha)
  obtain ⟨t,ht',hte⟩ := exists_between hε
  have hle := relativeRealNonneg hx hα (f := f) (fun M h => ht M h)
    (hopen (-t) (by rwa [abs_neg,abs_of_pos ht']))
  rw [cone_linear hx hn.1 (ampleReal ha) (-t) hα] at hle
  linarith [mul_pos ht' hpos]

end BCHM.NV.MovingPlace
end

/-! Nefness below and semiampleness above a projective surjection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] {X Z U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {f : X.S ⟶ Z.S}

lemma reflectsNef [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hz : ProjectiveOver ζ) (hd : IsNormal Z.S) (hf : ProjectiveOver f)
    (hs : Function.Surjective f) (he : f ≫ ζ = π) {D : Divisor Z} {G : Divisor X}
    (hD : RCartier D) (hg : Restricts f D G) (hn : Nef π G) : Nef ζ D := by
  refine (nefCurveCriterion ζ hz hd _ hD).mpr fun C hv => ?_
  obtain ⟨A,g,hg',hgs,hdiag⟩ := Foundations.coverLift f hf hs C
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,hdiag,Category.assoc,hf.2,A.overK]
  have hA : A.Vertical π := by
    intro x y
    rw [← he]
    change ζ ((A.f ≫ f) x) = ζ ((A.f ≫ f) y)
    rw [← hdiag];exact hv (g x) (g y)
  obtain ⟨d,e,hd',he',hd''⟩ := coverDegree g hgs
  have hle := (nefCurveCriterion _ hπ hx _ hn.1).mp hn A hA
  change 0 ≤ mapDeg A A.f G at hle
  rw [mapDegRestriction hx hx hd A A.overK hf.2 hg,← hdiag,
    mapDegCover hx hd hd A C C.overK hk hgs d e he' hd'' hD] at hle
  exact nonneg_of_mul_nonneg_right hle (Nat.cast_pos.mpr hd')

lemma generatedSurjective (hs : Function.Surjective f) (hz : IsNormal Z.S)
    {D : Divisor Z} {G : Divisor X} (h : Generated ζ D) (hp : ProperRestriction f D G) :
    Generated (f ≫ ζ) G := by
  obtain ⟨φ,hφ,he⟩ := surjectiveFieldMap hs
  refine ⟨properCartier hs hz hp h.1, fun V y hyV => ?_⟩
  obtain ⟨s,hu,hs0,O,ho,hg⟩ := h.2 V (f y) hyV
  have hs' := (map_ne_zero φ).mpr hs0
  refine ⟨φ s,(unroundedSectionTest _ _ _ _ hs').mpr ?_,hs',f ⁻¹ᵁ O,ho,fun F hf => ?_⟩
  · intro P hP
    obtain ⟨t,ht⟩ := frames_of_cartier h.1 (f P.val)
    obtain ⟨A,hA,ht',ht''⟩ := properFrame hs hz hp φ hφ ht
    obtain ⟨z,hz⟩ := multiplyGerm hz (V := ζ ⁻¹ᵁ V.val) (x := f P.val) hP
      (m := 1) (by simpa only [one_smul] using ht) hu
    have heq := (he P.val z).symm
    rw [hz,map_mul] at heq
    have hn : f.stalkMap P.val z ≠ 0 := fun h0 => mul_ne_zero ht' hs'
      (heq.symm.trans (by rw [h0,map_zero]))
    have h0 := Scheme.ord_algebraMap_nonneg hn
    rw [heq,Scheme.ord_mul ht' hs',add_comm] at h0
    rw [Nat.cast_one,one_mul,ht'' P hA]
    exact_mod_cast h0
  · have ht : LocalEquation D (f F.val) s⁻¹ := by
      refine ⟨O,hf,inv_ne_zero hs0,fun P hP => ?_⟩
      simpa only [Nat.cast_one,one_mul,ord,Scheme.ord_inv,Int.cast_neg] using
        eq_neg_of_add_eq_zero_right (by simpa using hg P hP : (ord P s : ℝ) + D P = 0)
    obtain ⟨A,hA,_,heq⟩ := properFrame hs hz hp φ hφ ht
    simp [heq F hA,ord]

lemma principalRelative {D G : Divisor X} (h : D-G ∈ principalSpace X) :
    RelLinEq π D G := by
  obtain ⟨n,c,J,hJ,h⟩ := h
  rw [sub_zero] at h
  exact ⟨n,c,J,fun i => by obtain ⟨_,hi⟩ := hJ i;exact Session5.principalTwist hi π,h⟩

lemma ampleSurjective (hs : Function.Surjective f) (hz : IsNormal Z.S)
    {D : Divisor Z} {G : Divisor X} (h : Ample ζ D) (hg : Restricts f D G) :
    Semiample (f ≫ ζ) G := by
  obtain ⟨n,c,L,hL,rfl⟩ := h
  choose B hb hB using fun i => properCartierExists hs hz (hL i).2.1
  refine ⟨n+1,c,B,fun i => ⟨(hL i).1,?_⟩,
    principalRelative (principalDifference hs hz hg (properSum hB c Finset.univ))⟩
  obtain ⟨m,hm,hg'⟩ := Directed.ample_multiple hz _ (hL i).2
  exact ⟨m,hm,generatedSurjective hs hz hg' (properNat (hB i) m)⟩

lemma restrictCombination {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {D : ι → Divisor Z} {G : ι → Divisor X} (h : ∀ i, Restricts f (D i) (G i)) :
    Restricts f (∑ i ∈ s, c i • D i) (∑ i ∈ s, c i • G i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm,add_comm (c i • G i)]
    exact restrictLinear ih (h i) _

end BCHM.NV.MovingPlace
end

/-! Correct a relatively ample model by a single additional ample base
polarization. This works simultaneously on all models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] {X Z U V W : Variety k}

lemma pullSemiample (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {π : X.S ⟶ U.S} {D : Divisor X} {G : Divisor W}
    (hs : Semiample π D) (hd : RCartier D) (hp : PullsTo a D G) :
    Semiample (a.f ≫ π) G := by
  obtain ⟨n,c,L,hL,m,d,B,hB,he⟩ := hs
  choose M hM hmc _ using fun i => pullbackExists hx hw a (L i) (by
    obtain ⟨r,hr,h⟩ := (hL i).2
    have hc := realSmul (realCartier h.1) ((r:ℝ)⁻¹)
    rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (Nat.cast_pos.mpr hr).ne',
      one_smul] at hc)
  choose H hH hHP using fun i => Session5.upTwist a hx hw (hB i)
  refine ⟨n,c,M,fun i => ⟨(hL i).1,?_⟩,m,d,H,hH,?_⟩
  · obtain ⟨r,hr,h⟩ := (hL i).2
    exact ⟨r,hr,generatedPull a hx hw h (pullsMultiple a (hM i) r)⟩
  · have h₁ := pullbackLinear a _ _ _ _ hp (Session5.sumPull Finset.univ c hM) (-1)
    rw [neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg,he] at h₁
    exact equalPulls hx hw (show RCartier _ from ⟨m,d,B,fun i => (hB i).1,rfl⟩)
      h₁ (Session5.sumPull Finset.univ d hHP)

lemma descendRelative {g : X.S ⟶ Z.S} (b : Z.S ⟶ U.S) (hs : Function.Surjective g)
    {D : Divisor X} (h : RelLinEq (g ≫ b) D 0) :
    ∃ J, RelLinEq b J 0 ∧ Restricts g J D := by
  obtain ⟨n,c,A,hA,hD⟩ := h
  choose H hH he using fun i => Session5.descendTwist g b hs (hA i)
  rw [sub_zero] at hD
  refine ⟨_,⟨n,c,H,hH,sub_zero _⟩,?_⟩
  rw [hD]
  exact restrictCombination _ c (fun i => ⟨1,fun _ => 1,fun _ => H i,fun _ => A i,
    fun _ => he i,by simp,by simp⟩)

variable [IsAlgClosed k]

set_option maxHeartbeats 1000000 in
lemma baseCorrection {b : Z.S ⟶ U.S} (hb : ProjectiveOver b) (hz : IsNormal Z.S)
    {ν : V.S ⟶ U.S} (f : Z.S ⟶ V.S) (hf : ProjectiveOver f) (he : f ≫ ν = b)
    (hv : IsNormal V.S) {L J G : Divisor Z} {H : Divisor V}
    (hl : Ample b L) (hj : RelLinEq b J 0) (hh : RCartier H)
    (hg : Restricts f H G) (c : ℝ) : Ample f (L+J+c • G) := by
  have hJ := numericalOfLinear b hb hz _ _ hj
  rw [NumEq,sub_zero] at hJ
  have hG : RCartier G := by
    obtain ⟨n,d,A,B,h,-,h'⟩ := hg
    exact ⟨n,d,B,fun i => (h i).2.1,h'⟩
  have hL : Ample f L := by
    have hc : Cone f ⊆ Cone b := by
      apply closure_mono
      rintro _ ⟨n,C,d,h,rfl⟩
      exact ⟨n,C,d,fun i => ⟨by rw [← he]; exact fun x y => congrArg ν ((h i).1 x y),
        (h i).2⟩,rfl⟩
    exact (ampleConeCriterion _ hf hz _ (ampleReal hl)).mpr fun α hα hne =>
      (ampleConeCriterion _ hb hz _ (ampleReal hl)).mp hl α (hc hα) hne
  have hr := realAdd (realAdd (ampleReal hl) hJ.1) (realSmul hG c)
  refine (ampleConeCriterion _ hf hz _ hr).mpr fun α hα hne => ?_
  have heq : α (L+J+c • G) = α L := by
    refine cone_eq hr (ampleReal hl) (fun C hC => ?_) hα
    have h0 : degree C G = 0 := (mapDegRestriction hz hz hv C C.overK hf.2 hg).trans
      (mapDegVertical hz C (f := C.f ≫ f) hC hh)
    have hb' : C.Vertical b := by rw [← he]; exact fun x y => congrArg ν (hC x y)
    rw [linearDegree hz C _ _ _ (realAdd (ampleReal hl) hJ.1) hG,h0,mul_zero,add_zero]
    simpa [hJ.2 C hb'] using linearDegree hz C L J 1 (ampleReal hl) hJ.1
  rw [heq]
  exact (ampleConeCriterion _ hf hz _ (ampleReal hl)).mp hL α hα hne

set_option maxHeartbeats 1600000 in
theorem freeCorrectedModel {B : Variety k}
    {π : X.S ⟶ B.S} {ζ : Z.S ⟶ B.S} {β : V.S ⟶ B.S}
    (hp : ProjectiveOver π) (hz : ProjectiveOver ζ) (hv : ProjectiveOver β)
    (hx : IsNormal X.S) (hn : IsNormal V.S)
    {b : Z.S ⟶ U.S} (hb : ProjectiveOver b)
    {ν : V.S ⟶ U.S} {f : Z.S ⟶ V.S} (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hfb : f ≫ ν = b) (hβ : f ≫ β = ζ) {g : X.S ⟶ Z.S} (hg : Contraction g)
    (hπ : g ≫ ζ = π) {L : Divisor Z} {H : Divisor V} {R J G : Divisor X}
    (hl : Ample b L) (hr : Restricts g L R) (hj : RelLinEq (g ≫ b) J 0)
    (hh : Ample β H) (hH : Cartier H)
    (hG : ProperRestriction (g ≫ f) H G) (c : ℝ)
    (hnef : Nef π (c • G + (R+J))) :
    Nef π ((c+1) • G + (R+J)) ∧ Semiample π ((c+1) • G + (R+J)) := by
  have hC := hg.2.1
  have hsur := hg.2.2.1
  obtain ⟨M,hM,hM'⟩ := properCartierExists hs hn hH
  obtain ⟨G',_,hG'⟩ := properCartierExists hsur hC hM
  have hge := properUnique (hs.comp hsur : Function.Surjective (g ≫ f)) hn
    (properComposition hs hsur hn hC hM' hG') hG
  subst G'
  obtain ⟨T,hT,hT'⟩ := descendRelative b hsur hj
  have hgm := properToRestricts hsur hC hG'
  have hr' := restrictLinear hr hT' 1
  rw [one_smul,one_smul] at hr'
  have hc := restrictLinear hr' hgm c
  have hA := baseCorrection hb hC f hf hfb hn hl hT (ampleReal hh)
    (properToRestricts hs hn hM') c
  rw [add_comm] at hnef
  have hn' := reflectsNef hp hx hz hC hg.1 hsur hπ (ampleReal hA) hc hnef
  have ha := ampleAfterBase hz hC hv hn hf hs hβ hh (properToRestricts hs hn hM') hA hn'
  have hr'' := restrictLinear hc hgm 1
  rw [one_smul,one_smul,show R+J+c • G+G = (c+1) • G + (R+J) by module] at hr''
  refine ⟨nefOfRestriction hC hx hp hz g hπ (Session5.nefOfAmple ha) hr'',?_⟩
  rw [← hπ]
  exact ampleSurjective hsur hC ha hr''

end BCHM.NV.MovingPlace
end
