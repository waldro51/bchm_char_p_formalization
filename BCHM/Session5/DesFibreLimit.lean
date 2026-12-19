module

import BCHM.Session5.DesNef
import BCHM.Session5.MovDegrees
import BCHM.Session5.MovNef
public import BCHM.Session5.DesFibreTransport
public import BCHM.Session5.DesBirational
public import BCHM.Session5.MovCovers
import BCHM.Session2.DilutionRegular
import BCHM.Session2.Sections
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
public import BCHM.Session5.MovConcavity
public import BCHM.Session5.DesMargin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel

/-! Mixed degree of the trace on a normalized general fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] {Y X Z W F T U : Variety k}
variable {b : Modification Y W} {c : Modification Y Z}
variable {a : Modification T F} {e : F.S ⟶ W.S} {r : T.S ⟶ Z.S}
variable {n : ℕ} {I : IntersectionForm T (n+1)} {J : IntersectionForm F (n+1)}
variable {H : Divisor F} {A : Divisor T} {D M : Divisor Z}

lemma src {f : X.S ⟶ Y.S} {D : Divisor Y} {E : Divisor X} (h : Restricts f D E) :
    RCartier D := by
  obtain ⟨n,c,U,V,h,e,_⟩ := h
  exact ⟨n,c,U,fun i => (h i).1,e⟩

lemma tgt {f : X.S ⟶ Y.S} {D : Divisor Y} {E : Divisor X} (h : Restricts f D E) :
    RCartier E := by
  obtain ⟨n,c,U,V,h,_,e⟩ := h
  exact ⟨n,c,V,fun i => (h i).2.1,e⟩

lemma resCartier {f : X.S ⟶ Y.S} {D : Divisor Y} {E : Divisor X} (h : RestrictsCartier f D E) :
    Restricts f D E :=
  ⟨1,fun _ => 1,fun _ => D,fun _ => E,fun _ => h,by simp,by simp⟩

lemma resZero (f : X.S ⟶ Y.S) : Restricts f 0 0 :=
  ⟨0,0,0,0,fun i => Fin.elim0 i,by simp,by simp⟩

lemma trace (b : Modification Y W) (c : Modification Y Z)
    (hw : Regular W) (hy : IsNormal Y.S) (hz : IsNormal Z.S) (hd : Cartier D) :
    ∃ (L : Divisor Y) (B : Divisor W), PullsTo c D L ∧ PushesTo b L B ∧ Cartier B := by
  have hn := normalOfRegular hw
  obtain ⟨L,hl,_,_⟩ := pullbackExists hz hy c _ (realCartier hd)
  obtain ⟨B,hB,_⟩ := pushforwardUnique b hn hy L
  refine ⟨L,B,hl,hB,?_⟩
  have hL := pullCartier hz hy hd hl
  have hint (P : Prime W) : ∃ m : ℤ, B P = m := by
    obtain ⟨Q,hQ⟩ := liftPrime b hn P
    rw [← hB P Q hQ]
    exact Comparison.integralOfCartier hL Q
  choose m hm using hint
  have he : B = ∑ P ∈ B.support, m P • P.divisor := by
    ext P
    rw [Finset.sum_apply',Finset.sum_eq_single P]
    · simp [Prime.divisor,hm]
    · intro Q _ hne
      simp [Prime.divisor,hne]
    · intro hP
      simp [Prime.divisor,← hm,Finsupp.notMem_support_iff.mp hP]
  rw [he]
  exact Comparison.cartierSum _ _ fun P =>
    Comparison.cartierInt (Dilution.primeCartierOnRegular hn hw P) _

def Estimate (b : Modification Y W) (c : Modification Y Z) (e : F.S ⟶ W.S) (r : T.S ⟶ Z.S)
    (I : IntersectionForm T (n+1)) (J : IntersectionForm F (n+1))
    (A : Divisor T) (H : Divisor F) (D : Divisor Z) : Prop :=
  ∃ (L : Divisor Y) (B : Divisor W) (E : Divisor F) (G : Divisor T),
    PullsTo c D L ∧ PushesTo b L B ∧ Restricts e B E ∧ Restricts r D G ∧ 0 ≤ E ∧
      q J E H ≤ q I G A

lemma qZero (I : IntersectionForm T (n+1)) (ha : RCartier A) : q I 0 A = 0 := by
  simpa using (qLinear I realZero realZero ha 1).symm

lemma Estimate.zero (ha : RCartier A) (hh : RCartier H) : Estimate b c e r I J A H 0 :=
  ⟨0,0,0,0,pullsZero _,fun _ _ _ => rfl,resZero _,resZero _,le_rfl,
    by rw [qZero _ ha,qZero _ hh]⟩

lemma Estimate.linear (ha : RCartier A) (hh : RCartier H)
    (hd : Estimate b c e r I J A H D) (hm : Estimate b c e r I J A H M)
    (t : ℝ) (ht : 0 ≤ t) : Estimate b c e r I J A H (D + t • M) := by
  obtain ⟨L,B,E,G,hl,hb,he,hg,hE,h⟩ := hd
  obtain ⟨L',B',E',G',hl',hb',he',hg',hE',h'⟩ := hm
  refine ⟨L+t • L',B+t • B',E+t • E',G+t • G',pullbackLinear c _ _ _ _ hl hl' t,
    fun P Q hQ => ?_,restrictLinear he he' t,restrictLinear hg hg' t,
    add_nonneg hE (smul_nonneg ht hE'),?_⟩
  · rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hb P Q hQ,hb' P Q hQ]
  rw [qLinear J (tgt he) (tgt he') hh,qLinear I (tgt hg) (tgt hg') ha]
  exact add_le_add h (mul_le_mul_of_nonneg_left h' ht)

lemma Estimate.scale (ha : RCartier A) (hh : RCartier H)
    (hd : Estimate b c e r I J A H D) {t : ℝ} (ht : 0 ≤ t) :
    Estimate b c e r I J A H (t • D) := by
  simpa using Estimate.linear ha hh (Estimate.zero ha hh) hd t ht

lemma Estimate.sum (ha : RCartier A) (hh : RCartier H)
    {ι : Type*} {D : ι → Divisor Z} (h : ∀ i, Estimate b c e r I J A H (D i)) (s : Finset ι) :
    Estimate b c e r I J A H (∑ i ∈ s,D i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Estimate.zero (b:=b) (c:=c) (r:=r) (e:=e) (I:=I) (J:=J) ha hh)
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using Estimate.linear ha hh (h i) ih 1 zero_le_one

lemma Estimate.twist (h : Square b c a e r) (hw : Regular W) (hy : IsNormal Y.S)
    (hz : IsNormal Z.S) (hf : IsNormal F.S) (ha : RCartier A) (hh : RCartier H)
    {π : Z.S ⟶ U.S} (hv : ∀ x y, π (r x) = π (r y)) (hd : BaseTwist π D)
    (t : ℝ) : Estimate b c e r I J A H (t • D) := by
  obtain ⟨L,B,hl,hb,hB⟩ := trace b c hw hy hz hd.1
  obtain ⟨hc,ι,V,s,hV,he,_⟩ := hd
  have hu : π (r (genericPoint T.S)) ∈ iSup V := by rw [hV];trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hu
  have hr (x : T.S) : r x ∈ π ⁻¹ᵁ V i := by
    change π (r x) ∈ V i
    rwa [hv x (genericPoint T.S)]
  obtain ⟨G,hG⟩ := InFrame.exists hz hc (f:=r) (t:=s i) ⟨_,hr _,he i⟩
  have hz' : G = 0 := by
    ext Q
    obtain ⟨w,hw,_,hw'⟩ := hG.2.2.2 Q (s i) ⟨_,hr _,he i⟩
    have h1 : RestrictsFunction r (s i / s i) 1 :=
      ⟨1,by rw [map_one,div_self (he i).1],map_one _⟩
    rw [hw',restrict_unique hw h1]
    simp [ord]
  subst G
  obtain ⟨E,hE,hp⟩ := h.push (normalOfRegular hw) hy hz hf hl hb hB hG
  have hz'' : E = 0 := by
    ext P
    obtain ⟨Q,hQ⟩ := liftPrime a hf P
    exact (hp P Q hQ).symm
  subst E
  refine ⟨t • L,t • B,0,0,?_,fun P Q hQ => ?_,?_,?_,le_rfl,by rw [qZero _ hh,qZero _ ha]⟩
  · simpa using pullbackLinear c _ _ _ _ (pullsZero c) hl t
  · rw [Finsupp.smul_apply,Finsupp.smul_apply,hb P Q hQ]
  · simpa using restrictLinear (resZero e) (resCartier hE) t
  · simpa using restrictLinear (resZero r) (resCartier hG.restrict) t

end BCHM.NV.GeneralFibre
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {Y Z W F T U : Variety k}
variable {b : Modification Y W} {c : Modification Y Z}
variable {a : Modification T F} {e : F.S ⟶ W.S} {r : T.S ⟶ Z.S}
variable {n : ℕ} {I : IntersectionForm T (n+1)} {J : IntersectionForm F (n+1)}
variable {H : Divisor F} {A : Divisor T} {D : Divisor Z} {π : Z.S ⟶ U.S}

lemma Estimate.generatedTrace (h : Square b c a e r) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (hz : IsNormal Z.S) (hf : IsNormal F.S) (ht : IsNormal T.S)
    (pf : IsHProjective F.toSpec) (pt : IsHProjective T.toSpec)
    (hh : AbsAmple H) (ch : Cartier H) (ha : PullsTo a H A) (hna : AbsNef A)
    (hv : ∀ x y, π (r x) = π (r y)) (hd : Generated π D)
    {L : Divisor Y} {B : Divisor W} (hl : PullsTo c D L) (hb : PushesTo b L B)
    (hB : Cartier B) :
    Estimate b c e r I J A H D := by
  obtain ⟨V,hV,hη,_⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top (π (r (genericPoint T.S))))
  have hr (x : T.S) : r x ∈ π ⁻¹ᵁ V := by
    change π (r x) ∈ V
    rwa [hv x (genericPoint T.S)]
  have hg (x : T.S) := hd.2 ⟨V,hV⟩ (r x) (hr x)
  obtain ⟨s,hs,hs'⟩ := hg (genericPoint T.S)
  obtain ⟨G,hG⟩ := InFrame.exists hz hd.1 (f:=r) (inverseFrame hs')
  obtain ⟨E,hE,hp⟩ := h.push hw hy hz hf hl hb hB hG
  have hnn := hG.actual hz hr hs hs'.1
  have hgen := hG.generated hz hr hg
  have hnef : AbsNef G := by
    refine ⟨realCartier hG.2.1,fun C => ?_⟩
    obtain ⟨s,hs,hg⟩ := hgen (C.f (genericPoint C.T.S))
    exact sectionDegree ht C hG.2.1 hs hg
  refine ⟨L,B,E,G,hl,hb,resCartier hE,resCartier hG.restrict,?_,
    freeLower hf pf a ht pt I J ha hh ch hna (pullCartier hf ht ch ha)
      hG.2.1 hE.2.1 hp hgen hnef⟩
  intro P
  obtain ⟨Q,hQ⟩ := liftPrime a hf P
  exact (hnn Q).trans_eq (hp P Q hQ)

lemma Estimate.generated (h : Square b c a e r) (hw : Regular W) (hy : IsNormal Y.S)
    (hz : IsNormal Z.S) (hf : IsNormal F.S) (ht : IsNormal T.S)
    (pf : IsHProjective F.toSpec) (pt : IsHProjective T.toSpec)
    (hh : AbsAmple H) (ch : Cartier H) (ha : PullsTo a H A) (hna : AbsNef A)
    (hv : ∀ x y, π (r x) = π (r y)) (hd : Generated π D) :
    Estimate b c e r I J A H D := by
  obtain ⟨L,B,hl,hb,hB⟩ := trace b c hw hy hz hd.1
  exact Estimate.generatedTrace h (normalOfRegular hw) hy hz hf ht pf pt hh ch ha hna hv hd hl hb hB

lemma Estimate.semiample (h : Square b c a e r) (hw : Regular W) (hy : IsNormal Y.S)
    (hz : IsNormal Z.S) (hf : IsNormal F.S) (ht : IsNormal T.S)
    (pf : IsHProjective F.toSpec) (pt : IsHProjective T.toSpec)
    (hh : AbsAmple H) (ch : Cartier H) (ha : PullsTo a H A) (hna : AbsNef A)
    (hv : ∀ x y, π (r x) = π (r y)) (hd : Semiample π D) :
    Estimate b c e r I J A H D := by
  obtain ⟨n,c₁,M,hm,m,c₂,N,hn,he⟩ := hd
  have hM (i : Fin n) : Estimate b c e r I J A H (c₁ i • M i) := by
    obtain ⟨hi,j,hj,hgen⟩ := hm i
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have h' := Estimate.generated (I:=I) (J:=J) h hw hy hz hf ht pf pt hh ch ha hna hv hgen
    have he := Estimate.scale hna.1 (realCartier ch) h' (div_pos hi hj').le
    rwa [← Nat.cast_smul_eq_nsmul ℝ j (M i),smul_smul,div_mul_cancel₀ _ hj'.ne'] at he
  have hN (i : Fin m) : Estimate b c e r I J A H (c₂ i • N i) :=
    Estimate.twist h hw hy hz hf hna.1 (realCartier ch) hv (hn i) _
  rw [sub_eq_iff_eq_add.mp he]
  simpa using Estimate.linear hna.1 (realCartier ch)
    (Estimate.sum hna.1 (realCartier ch) hN Finset.univ)
    (Estimate.sum hna.1 (realCartier ch) hM Finset.univ) 1 zero_le_one

end BCHM.NV.GeneralFibre
end

/-! Comparison of the restricted moving trace with a mixed degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] {X Y Z W F T U V : Variety k}

lemma sameLift (a : Modification Y X) {p q : Z.S ⟶ Y.S}
    (he : p ≫ a.f = q ≫ a.f) (h : IsoAt a.f ((p ≫ a.f) (genericPoint Z.S))) : p = q := by
  obtain ⟨O,ho,hi⟩ := h
  let f := p ≫ a.f
  let V := f ⁻¹ᵁ O
  have : IsDominant V.ι := by
    rw [isDominant_iff,DenseRange,Scheme.Opens.range_ι]
    exact V.isOpen.dense ⟨genericPoint Z.S,ho⟩
  have := a.projective.1.isSeparated
  refine ext_of_isDominant_of_isSeparated a.f he V.ι ?_
  have hp := isPullback_morphismRestrict a.f O
  have h' (m : Z.S ⟶ Y.S) (hm : m ≫ a.f = f) :
      f ∣_ O ≫ O.ι = (V.ι ≫ m) ≫ a.f := by rw [Category.assoc,hm,morphismRestrict_ι]
  rw [← hp.lift_snd _ _ (h' p rfl),← hp.lift_snd _ _ (h' q he.symm)]
  congr 1
  apply (cancel_mono (a.f ∣_ O)).mp
  rw [hp.lift_fst,hp.lift_fst]

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma buildSquare (φ : BirationalContraction π) (a : Modification W X)
    (b : Modification Y W) (c : Modification Y φ.W) (h : b.f ≫ a.f = c.f ≫ φ.a.f)
    (e : F.S ⟶ W.S) (he : ProjectiveOver e)
    (hiso : ∀ x : F.S, Order.coheight x ≤ 1 → IsoAt b.f (e x))
    (u : Modification T F) (v : T.S ⟶ φ.W.S)
    (hv : v ≫ φ.a.f = u.f ≫ e ≫ a.f)
    (hη : IsoAt φ.a.f ((e ≫ a.f) (genericPoint F.S))) :
    Square b (chainMod c φ.b) u e (v ≫ φ.b.f) := by
  have h₀ : Order.coheight (genericPoint F.S) ≤ 1 := by
    rw [Order.coheight_eq_zero.mpr
      (show IsMax (genericPoint F.S) from fun _ _ => genericPoint_specializes _)]
    exact zero_le_one
  have hp : ProjectiveOver (u.f ≫ e) :=
    ⟨IsProjectiveMorphism.comp u.projective.1 he.1,by rw [Category.assoc,he.2,u.projective.2]⟩
  obtain ⟨R,m,p,_,hm⟩ := graphOpen _ hp b (by rw [Scheme.Hom.comp_apply,generic];exact hiso _ h₀)
  have hu : p ≫ c.f = m.f ≫ v := by
    refine sameLift φ.a ?_ ?_
    · rw [Category.assoc,← h,← Category.assoc,hm,Category.assoc,Category.assoc,Category.assoc,hv]
    · rw [Category.assoc,← h,← Category.assoc,hm,Category.assoc,Category.assoc,
        Scheme.Hom.comp_apply,generic,Scheme.Hom.comp_apply,generic]
      exact hη
  refine ⟨hiso,R,m,p,hm,?_⟩
  change p ≫ c.f ≫ φ.b.f = _
  rw [← Category.assoc,hu,Category.assoc]

variable [IsAlgClosed k]

lemma nefPull (hf : IsNormal F.S) (ht : IsNormal T.S) {H : Divisor F} {A : Divisor T}
    (u : Modification T F) (hh : AbsAmple H) (ha : PullsTo u H A) : AbsNef A := by
  have hn := absNef hf hh
  obtain ⟨V,g,hi,hg,h⟩ := hh
  have : Subsingleton V.S := V.toSpec.homeomorph.injective.subsingleton
  obtain ⟨A',ha',hc,_⟩ := pullbackExists hf ht u H hn.1
  rw [equalPulls hf ht hn.1 ha' ha] at hc
  refine ⟨hc,fun C => ?_⟩
  rcases degreeAlong u hf ht (u.f ≫ g) g (𝟙 _) (Category.comp_id _)
    hn.1 ha C (fun _ _ => Subsingleton.elim _ _) with he|⟨D,_,hD⟩
  · exact he.ge
  exact (hn.2 D).trans_eq hD.symm

lemma qCongr (ht : IsNormal T.S) (pt : IsHProjective T.toSpec)
    {n : ℕ} (I : IntersectionForm T (n+1)) {A B D : Divisor T}
    (ha : AbsNef A) (hb : RCartier B) (hd : RCartier D)
    (he : ∀ C : Curve T, degree C B = degree C D) : q I B A = q I D A := by
  have h (B D : Divisor T) (hb : RCartier B) (hd : RCartier D)
      (he : ∀ C : Curve T, degree C B = degree C D) : q I D A ≤ q I B A := by
    have hn : AbsNef (B+(-1:ℝ) • D) := by
      refine ⟨realAdd hb (realSmul hd _),fun C => ?_⟩
      rw [linearDegree ht C _ _ _ hb hd,he]
      simp
    have h₀ : 0 ≤ q I (B+(-1:ℝ) • D) A := by
      apply mixedNef ht pt
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,hn,ha,implies_true,and_self]
    rw [qLinear I hb hd ha.1] at h₀
    linarith
  exact le_antisymm (h D B hd hb (fun C => (he C).symm)) (h B D hb hd he)

end BCHM.NV.GeneralFibre
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z W F T U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma sourceDegree {e : F.S ⟶ W.S} (hf : IsNormal F.S) (hw : IsNormal W.S)
    (he : e ≫ W.toSpec = F.toSpec) {B : Divisor W} {R E : Divisor F}
    (hr : Restricts e B R) (he' : Restricts e B E) (C : Curve F) :
    degree C R = degree C E :=
  (mapDegRestriction hf hf hw C C.overK he hr).trans
    (mapDegRestriction hf hf hw C C.overK he he').symm

lemma mixedBound {P : LimitProblem π ζ} {S : MovingSequence P} {i : ℕ}
    {a : Modification W X} {B : Divisor W} (hw : Regular W)
    {b : Modification Y W} {c : Modification Y (S.T i).φ.W}
    {L : Divisor Y} (hy : IsNormal Y.S)
    (h : b.f ≫ a.f = c.f ≫ (S.T i).φ.a.f)
    (hl : ProperRestriction (c.f ≫ (S.T i).φ.b.f) ((S.T i).D + S.t i • (S.T i).H) L)
    (hb : PushesTo b L B)
    {e : F.S ⟶ W.S} (he : ProjectiveOver e) (hf : IsNormal F.S)
    (pf : IsHProjective F.toSpec) (hiso : ∀ x : F.S, Order.coheight x ≤ 1 → IsoAt b.f (e x))
    (hv : ∀ x y : F.S, π (a.f (e x)) = π (a.f (e y)))
    {n : ℕ} (J : IntersectionForm F (n+1)) {H : Divisor F} (hh : AbsAmple H) (ch : Cartier H)
    {d : ℝ} (hd : MixedDegree (S.total i) (e ≫ a.f) H d) :
    ∃ E, Restricts e B E ∧ 0 ≤ E ∧ q J E H ≤ d := by
  obtain ⟨T,u,v,N,A,m,I,ht,hv',hη,hN,hA,rfl⟩ := hd
  have htn : topologicalKrullDim T.S = (n+1 : ℕ) :=
    (modelDimension u).trans J.dimension
  have hm : m+1 = n+1 := by exact_mod_cast I.dimension.symm.trans htn
  obtain rfl := Nat.succ.inj hm
  have pt : IsHProjective T.toSpec := by
    rw [← u.projective.2]
    exact IsProjectiveMorphism.comp u.projective.1 pf
  change T.S ⟶ (S.T i).φ.W.S at v
  let φ := (S.T i).φ
  let k' := chainMod c φ.b
  let r := v ≫ φ.b.f
  change v ≫ φ.a.f = u.f ≫ e ≫ a.f at hv'
  have hsq : Square b k' u e r := buildSquare φ a b c h e he hiso u v hv' hη
  have hover : r ≫ φ.ρ = u.f ≫ e ≫ a.f ≫ π := by
    unfold r
    rw [Category.assoc,← φ.overBase,← Category.assoc v,hv',Category.assoc,Category.assoc]
  have hrv (x y : T.S) : φ.ρ (r x) = φ.ρ (r y) := by
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hover]
    exact hv _ _
  have hr : r ≫ φ.Y.toSpec = T.toSpec := by
    rw [← φ.projective.2,← Category.assoc,hover,Category.assoc,Category.assoc,
      Category.assoc,P.projective.2,a.projective.2,he.2,u.projective.2]
  have hna := nefPull hf ht u hh hA
  have h0 := Estimate.semiample (I:=I) (J:=J) hsq hw hy φ.normal hf ht pf pt hh ch hA hna
    hrv (S.T i).free
  obtain ⟨L',B',E,G,hl',hb',he',hg,hE,hq⟩ := h0
  have hD := src hg
  have hL := equalPulls φ.normal hy hD (properPull k' hl) hl'
  subst L'
  have hB := (pushforwardUnique b (normalOfRegular hw) hy L).unique hb hb'
  subst B'
  refine ⟨E,he',hE,hq.trans_eq ?_⟩
  have hk : (S.T i).g ≫ (S.T i).C.toSpec = φ.Y.toSpec := (S.T i).stein.1.2
  have hC := (S.T i).stein.2.1
  change Restricts (v ≫ φ.b.f ≫ (S.T i).g) (S.T i).L N at hN
  rw [← Category.assoc] at hN
  change Restricts (r ≫ (S.T i).g) _ _ at hN
  refine qCongr ht pt I hna (tgt hg) (tgt hN) (fun C => ?_)
  have hr' : (C.f ≫ r) ≫ φ.Y.toSpec = C.T.toSpec := by rw [Category.assoc,hr,C.overK]
  have hk' : (r ≫ (S.T i).g) ≫ (S.T i).C.toSpec = T.toSpec := by rw [Category.assoc,hk,hr]
  have h₁ := mapDegRestriction ht ht φ.normal C C.overK hr hg
  have h₂ := mapDegRestriction ht φ.normal hC C hr' hk (S.T i).pull
  have h₃ := mapDegRestriction ht ht hC C C.overK hk' hN
  rw [Category.assoc] at h₂
  exact (h₁.trans h₂).trans h₃.symm

end BCHM.NV.GeneralFibre
end

/-! Limits of mixed degrees computed in a fixed span of Cartier divisors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X F W V U Z : Variety k}

lemma qSum {n : ℕ} (I : IntersectionForm F (n+1)) {H : Divisor F} (hh : RCartier H)
    {ι : Type*} (R : ι → Divisor F) (hr : ∀ i, RCartier (R i))
    (f : ι → ℝ) (s : Finset ι) :
    q I (∑ i ∈ s,f i • R i) H = ∑ i ∈ s, f i * q I (R i) H := by
  induction s using Finset.induction_on with
  | empty => simp [qZero I hh]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm,add_comm (f i * _),
      qLinear I (realSum _ _ fun i => realSmul (hr i) _) (hr i) hh,ih]

lemma liftLimit (hf : IsNormal F.S) (pf : IsHProjective F.toSpec)
    {n : ℕ} (I : IntersectionForm F (n+1)) {H : Divisor F} (hh : AbsAmple H)
    (ch : Cartier H) {ι : Type*} (R : ι → Divisor F) (hr : ∀ i, RCartier (R i))
    (s : Finset ι) (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (hc : ∀ j, Tendsto (fun i => f i j) atTop (𝓝 (g j)))
    (D : ℕ → Divisor F) (hd : ∀ i, RCartier (D i))
    (hp : ∀ i, 0 ≤ D i)
    (hdeg : ∀ i (C : Curve F), degree C (∑ j ∈ s, f i j • R j) = degree C (D i))
    (d : ℕ → ℝ) (ht : Tendsto d atTop (𝓝 0)) (hu : ∀ i, q I (D i) H ≤ d i) :
    let B := ∑ j ∈ s,g j • R j
    (∀ ε : ℝ, 0 < ε → AbsBig (B + ε • H)) ∧ q I B H = 0 := by
  let B := ∑ j ∈ s,g j • R j
  let L (i : ℕ) := ∑ j ∈ s,f i j • R j
  have hB : RCartier B := realSum _ _ fun j => realSmul (hr j) _
  have hL (i : ℕ) : RCartier (L i) := realSum _ _ fun j => realSmul (hr j) _
  have hbig (ε : ℝ) (hε : 0 < ε) : AbsBig (B+ε • H) := by
    obtain ⟨U,π,hi,hπ,h⟩ := hh
    have ht' (j : ι) : Tendsto (fun i => g j - f i j) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := g j)).sub (hc j)
    obtain ⟨i,hi'⟩ := (ampleFinitePerturb hπ hf R hr (fun i j => g j - f i j) ht' s _
      (scalePositive h hε)).exists
    simp only [sub_smul,Finset.sum_sub_distrib] at hi'
    have hn : Nef π (L i - D i) := by
      apply (nefCurveCriterion _ hπ hf _ (realSub (hL i) (hd i))).mpr
      intro C _
      have he := linearDegree hf C _ _ (-1) (hL i) (hd i)
      rw [neg_one_smul,← sub_eq_add_neg] at he
      rw [he,show degree C (L i) = _ from hdeg i C]
      simp
    have hA := hn.2 _ hi' 1 one_pos
    rw [one_smul] at hA
    change Ample π (L i - D i + (ε • H + (B - L i))) at hA
    rw [show L i - D i + (ε • H + (B - L i)) = B+ε • H-D i by abel] at hA
    exact ⟨_,⟨U,π,hi,hπ,hA⟩,sub_le_self _ (hp i)⟩
  refine ⟨hbig,le_antisymm ?_ ?_⟩
  · have hlim : Tendsto (fun i => q I (L i) H) atTop (𝓝 (q I B H)) := by
      unfold L B
      simp only [qSum I (realCartier ch) R hr]
      exact tendsto_finsetSum _ fun j _ => (hc j).mul_const _
    apply le_of_tendsto_of_tendsto hlim ht
    exact Eventually.of_forall fun i => (qCongr hf pf I (absNef hf hh) (hL i) (hd i)
      (hdeg i)).le.trans (hu i)
  cases n with
  | zero =>
    have hdim : topologicalKrullDim F.S = 1 := by simpa using I.dimension
    have hn := curveNef hf hB hh hbig hdim
    change 0 ≤ q I B H
    apply mixedNef hf pf
    simp [Fin.forall_fin_succ,hn,absNef hf hh]
  | succ n => exact lowerIntegral hf pf I hB hh hbig hh ch

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma resolvesOver (Q : MapGraph π) (a : Modification W X)
    (g : W.S ⟶ Q.Y.S) (h : Resolves Q a g) :
    g ≫ Q.ρ = a.f ≫ π := by
  obtain ⟨R,b,c,hb,hc⟩ := h
  have : Surjective b.f := ⟨Resolution.surjective b⟩
  have hsep : U.S.IsSeparated := by
    have := U.quasiProjective.isSeparated
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from U.toSpec]
    infer_instance
  apply ext_of_isDominant b.f
  rw [← Category.assoc,hc,Category.assoc,Q.compatible,← Category.assoc,← hb,Category.assoc]

lemma mixedAll {P : LimitProblem π ζ} (S : MovingSequence P)
    (Q : MapGraph π) (a : Modification W X) (g : W.S ⟶ Q.Y.S) (hw : Regular W)
    (hg : ProjectiveOver g) (he : g ≫ Q.ρ = a.f ≫ π)
    (L : LimitingPart S a) :
    VeryGeneral Q.Y fun y => ∀ i : ℕ, ∀ (F : NormalizedFibre g y)
      {n : ℕ} (J : IntersectionForm F.F (n+1)) (H : Divisor F.F), AbsAmple H → Cartier H →
        ∀ d, MixedDegree (S.total i) ((F.a.f ≫ F.i) ≫ a.f) H d →
          ∃ E, Restricts (F.a.f ≫ F.i) (L.D + S.t i • L.H - L.N i) E ∧
            0 ≤ E ∧ q J E H ≤ d := by
  refine VeryGeneral.forallNat _ (fun i => ?_)
  obtain ⟨Y,b,c,N,hy,h,hn,hb⟩ := L.traced i
  refine (fibreIso g hg b (normalOfRegular hw)).imp (fun y hu F n J H hh ch d hd => ?_)
  have := F.closed
  have hp : ProjectiveOver (F.a.f ≫ F.i) :=
    ⟨IsProjectiveMorphism.comp F.a.projective.1 (Resolution.finiteProjective F.i),
      by rw [Category.assoc,F.overK,F.a.projective.2]⟩
  refine mixedBound (S:=S) (i:=i) (a:=a) hw hy h hn hb hp F.normal F.proper (hu F)
    (fun x z => ?_) J hh ch hd
  change (a.f ≫ π) _ = (a.f ≫ π) _
  rw [← he]
  simp only [Scheme.Hom.comp_apply,normPoint]

end BCHM.NV.GeneralFibre
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X F W V U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma omitVertical (hπ : Function.Surjective π)
    (Q : MapGraph π) (a : Modification W X) (g : W.S ⟶ Q.Y.S)
    (he : g ≫ Q.ρ = a.f ≫ π) (hw : Regular W) (s : Finset (Prime W)) :
    VeryGeneral Q.Y fun y => ∀ F : NormalizedFibre g y,
      ∃ R : Prime W → Divisor F.F, ∀ P, RestrictsCartier (F.a.f ≫ F.i) P.divisor (R P) ∧
        (P ∈ s → π (a.f P.val) ≠ genericPoint U.S → R P = 0) := by
  let A := s.filter fun P => π (a.f P.val) ≠ genericPoint U.S
  let O : Set Q.Y.S := ⋃ P ∈ A, closure ({g P.val} : Set Q.Y.S)
  have hc : IsClosed O := A.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have hn : O ≠ Set.univ := by
    intro h
    obtain ⟨x,hx⟩ := hπ (genericPoint U.S)
    obtain ⟨w,rfl⟩ := Resolution.surjective a x
    obtain ⟨P,hP,hu⟩ := Set.mem_iUnion₂.mp (show g w ∈ O by rw [h];trivial)
    have hs := (specializes_iff_mem_closure.mpr hu).map Q.ρ.continuous
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply,hx] at hs
    exact (Finset.mem_filter.mp hP).2 (hs.antisymm (genericPoint_specializes _)).eq
  refine ⟨fun _ => O,fun _ => ⟨hc,hn⟩,fun y _ hy F => ?_⟩
  let e := F.a.f ≫ F.i
  have hR (P : Prime W) : ∃ B : Divisor F.F, RestrictsCartier e P.divisor B ∧
      (P ∈ s → π (a.f P.val) ≠ genericPoint U.S → B = 0) := by
    have hn := normalOfRegular hw
    have hP := Dilution.primeCartierOnRegular hn hw P
    by_cases h : P ∈ A
    · let V : W.S.Opens := ⟨(closure ({P.val} : Set W.S))ᶜ,isClosed_closure.isOpen_compl⟩
      have hu (x : F.F.S) : e x ∈ V := by
        intro h'
        have hs := (specializes_iff_mem_closure.mpr h').map g.continuous
        have he : g (e x) = y := normPoint g y F x
        rw [he] at hs
        exact hy 0 (Set.mem_iUnion₂.mpr ⟨P,h,specializes_iff_mem_closure.mp hs⟩)
      have ht (x : F.F.S) : LocalEquation P.divisor (e x) 1 := by
        refine ⟨V,hu x,one_ne_zero,fun R hR => ?_⟩
        have hne : R ≠ P := by
          rintro rfl
          exact hR (subset_closure (Set.mem_singleton _))
        simp [Prime.divisor,ord,hne]
      exact ⟨0,⟨hP,Comparison.cartierZero,1,1,ht _,one_ne_zero,fun R =>
        ⟨1,1,ht _,⟨1,by simp,map_one _⟩,one_ne_zero,by simp [ord]⟩⟩,fun _ _ => rfl⟩
    obtain ⟨B,hB⟩ := restrictCartier_exists hn e hP
    exact ⟨B,hB,fun hm hf => (h (Finset.mem_filter.mpr ⟨hm,hf⟩)).elim⟩
  exact Classical.axiomOfChoice hR

lemma finiteRestriction {e : F.S ⟶ W.S} (R : Prime W → Divisor F)
    (hR : ∀ P, RestrictsCartier e P.divisor (R P))
    (s : Finset (Prime W)) (D : Divisor W) (hd : D.support ⊆ s)
    (f : Prime W → ℝ) (h : ∀ P ∈ s,f P = D P ∨ R P = 0) :
    Restricts e D (∑ P ∈ s,f P • R P) := by
  have he : D = ∑ P ∈ s,D P • P.divisor := by
    ext Q
    rw [Finset.sum_apply',Finset.sum_eq_single Q]
    · simp [Prime.divisor]
    · intro P _ hne
      simp [Prime.divisor,hne]
    · intro hn
      simp [Prime.divisor,Finsupp.notMem_support_iff.mp (mt (@hd Q) hn)]
  have h' (u : Finset (Prime W)) :
      Restricts e (∑ P ∈ u,D P • P.divisor) (∑ P ∈ u,D P • R P) := by
    induction u using Finset.induction_on with
    | empty => simpa using resZero e
    | @insert P u hm ih =>
      rw [Finset.sum_insert hm,Finset.sum_insert hm,add_comm,add_comm (D P • R P)]
      exact restrictLinear ih (resCartier (hR P)) _
  have ht := h' s
  rw [← he] at ht
  have hsum : (∑ P ∈ s,f P • R P) = ∑ P ∈ s,D P • R P := by
    apply Finset.sum_congr rfl
    intro P hp
    rcases h P hp with h|h <;> simp [h]
  rwa [hsum]

end BCHM.NV.GeneralFibre
end
