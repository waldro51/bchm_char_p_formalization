module

public import BCHM.Session5.DesNormTransfer
import BCHM.Session5.DimCurve
import BCHM.Session5.DesWeil
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import BCHM.Session2.FoundationsLift
import BCHM.Session5.MovClosed
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import Mathlib.Tactic.Linarith

/-! Curve tests after a finite cover of the parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.TestLine
open Session1 Pencil
variable {k : Type u} [Field k] {X Y : Variety k} {C A : TestLine k}

lemma horizontal {f : C.T.S ⟶ X.S} (hk : f ≫ X.toSpec = C.T.toSpec)
    {g : A.T.S ⟶ C.T.S} (hs : Function.Surjective g)
    (hn : ∃ x y, f x ≠ f y) : ∃ x y, (g ≫ f) x ≠ (g ≫ f) y := by
  obtain ⟨x,y,he⟩ := hn
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  exact ⟨u,v,he⟩

lemma coverScale {g : A.T.S ⟶ C.T.S} (hk : g ≫ C.T.toSpec = A.T.toSpec)
    (hs : Function.Surjective g) :
    ∃ m : ℝ, 0 < m ∧ ∀ {X : Variety k} (hx : IsNormal X.S)
      (f : C.T.S ⟶ X.S) {D : Divisor X}, RCartier D →
      A.score hx (g ≫ f) D = m * C.score hx f D := by
  have : Surjective g := ⟨hs⟩
  obtain ⟨e,he⟩ := Fibre.genericHom (map_genericPoint_of_isDominant g)
  letI := e.toAlgebra
  have hf := Fibre.finiteOfSameDimension C.I A.I g hk e he
  refine ⟨Module.finrank C.T.F A.T.F,by exact_mod_cast Module.finrank_pos,?_⟩
  intro X hx f D hd
  obtain ⟨B,hB⟩ := takeRes hx f hd
  obtain ⟨E,hE⟩ := takeRes hx (g ≫ f) hd
  have hv := projection C.hn A.hn C.hp A.hp C.I A.I g hk e he hf
    (Fin.cons B (fun _ : Fin 0 => B)) (Fin.cons E (fun _ : Fin 0 => E))
    (by simp [Fin.forall_fin_succ,through hx hB hE])
  rw [value_one_dim C.hn C.hp C.I (realRes hB).2,value_one_dim A.hn A.hp A.I (realRes hE).2] at hv
  rw [A.score_eq hx hE,C.score_eq hx hB,hv]

lemma lift {p : Y.S ⟶ X.S} (hp : ProjectiveOver p) (hs : Function.Surjective p)
    {f : C.T.S ⟶ X.S} (hk : f ≫ X.toSpec = C.T.toSpec) (hn : ∃ x y, f x ≠ f y) :
    ∃ (A : TestLine k) (g : A.T.S ⟶ C.T.S) (j : A.T.S ⟶ Y.S),
      g ≫ C.T.toSpec = A.T.toSpec ∧ Function.Surjective g ∧ g ≫ f = j ≫ p := by
  let B : Curve X := ⟨C.T,C.hn,by simpa using C.I.dimension,C.hp,f,hk,hn⟩
  obtain ⟨L,g,_,hs',he⟩ := Foundations.coverLift p hp hs B
  obtain ⟨I⟩ := formOfDim (n := 1) L.normal L.proper (by simpa using L.dim)
  refine ⟨⟨L.T,L.normal,L.proper,I⟩,g,L.f,?_,hs',he⟩
  change g ≫ B.T.toSpec = L.T.toSpec
  rw [← B.overK,← Category.assoc,he,Category.assoc,hp.2,L.overK]

end BCHM.NV.Increment.TestLine
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ}
  {p : Y.S ⟶ X.S} {g : W.S ⟶ X.S}

def Wide (O : X.S.Opens) : Prop := ∀ x : X.S, Order.coheight x ≤ 1 → x ∈ O

lemma finiteLocus (hp : ProjectiveOver p) (hs : Function.Surjective p)
    (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S) :
    ∃ O : X.S.Opens, Wide O ∧ ∀ x ∈ O, (p ⁻¹' {x}).Finite := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  have : Surjective p := ⟨hs⟩
  let S := {x : X.S | (p ⁻¹' {x}).Finite}
  have hS : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨V,hV,hf⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton p x hx
    refine ⟨V,fun y hy => ?_,V.isOpen,hV⟩
    refine (((p ∣_ V).finite_preimage_singleton ⟨y,hy⟩).image
      (fun z : p ⁻¹ᵁ V => z.val)).subset ?_
    intro z hz
    change p z = y at hz
    let z' : p ⁻¹ᵁ V := ⟨z,show p z ∈ V by rw [hz];exact hy⟩
    exact ⟨z',Subtype.ext ((morphismRestrict_base_coe p V z').trans hz),rfl⟩
  refine ⟨⟨S,hS⟩,fun x hx => ?_,fun _ h => h⟩
  by_cases he : x = genericPoint X.S
  · refine (Set.finite_singleton (genericPoint Y.S)).subset fun y hy => ?_
    change p y = x at hy
    have h₁ : Order.coheight y ≤ 0 := by
      have h := Pencil.coheightLower hp.2 hd y
      rw [hy,he] at h
      exact h.trans_eq (Order.coheight_eq_zero.mpr (fun z _ =>
        Scheme.le_iff_specializes.mpr (genericPoint_specializes z)))
    exact by_contra fun hn => one_ne_zero (le_bot_iff.mp ((Pencil.nonzeroCoheight hn).trans h₁))
  exact Pencil.finiteOver (map_genericPoint_of_isDominant p) hp.2 hd
    ⟨x,le_antisymm hx (Pencil.nonzeroCoheight he)⟩

def Agrees (g : W.S ⟶ X.S) (hw : IsNormal W.S) (P : Divisor W) (x : X.S) : Prop :=
  ∀ (C : TestLine k) (a b : C.T.S ⟶ W.S),
    a ≫ W.toSpec = C.T.toSpec → b ≫ W.toSpec = C.T.toSpec →
    (a ≫ g) (genericPoint C.T.S) = x → a ≫ g = b ≫ g →
    C.score hw a P = C.score hw b P

def Evaluates (g : W.S ⟶ X.S) (hw : IsNormal W.S) (hx : IsNormal X.S)
    (P : Divisor W) (d : ℕ) (B : Divisor X) : Prop :=
  ∃ O : X.S.Opens, Wide O ∧ ∀ (C : TestLine k) (a : C.T.S ⟶ W.S),
    a ≫ W.toSpec = C.T.toSpec → (∃ z t, (a ≫ g) z ≠ (a ≫ g) t) →
    (∀ z, (a ≫ g) z ∈ O) → Agrees g hw P ((a ≫ g) (genericPoint C.T.S)) →
      C.score hx (a ≫ g) B = d * C.score hw a P

end BCHM.NV.Increment
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ}
  {p : Y.S ⟶ X.S} {g : W.S ⟶ X.S} {j : Y.S ⟶ W.S}
  {D : Divisor Y} {P : Divisor W}

lemma evaluation [Infinite k] (hx : Regular X) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (hk : p ≫ X.toSpec = Y.toSpec) (hs : Function.Surjective p)
    (hg : g ≫ X.toSpec = W.toSpec) (hj : j ≫ g = p) (hr : Restricts j P D) :
    ∃ m : ℕ, 0 < m ∧ Evaluates g hw (normalOfRegular hx) P m (push p D) := by
  have hh := projectsTo hp hq hk
  have : Surjective p := ⟨hs⟩
  have := isProper_of_isProjectiveMorphism _ hh.1
  letI := (dominantFunctionFieldMap p).toAlgebra
  have hf : Module.Finite X.F Y.F :=
    Fibre.finiteOfSameDimension I J p hk _ dominantCompatible
  obtain ⟨n,d,U,q,σ,e,b,hU,hq',hs',hσ,hσ',he,he',hb,hnd,hw'⟩ := splitNorm hh I J
  obtain ⟨O,ho,hO⟩ := finiteLocus hh hs (J.dimension.trans I.dimension.symm)
  refine ⟨n*d,by rw [hnd];exact Module.finrank_pos,O,ho,fun C a ha hn hA h => ?_⟩
  have hk' : (a ≫ g) ≫ X.toSpec = C.T.toSpec := by rw [Category.assoc,hg,ha]
  obtain ⟨L,t,u,ht,hst,hut⟩ := TestLine.lift hq' hs' hk' hn
  obtain ⟨s,hs₀,hscore⟩ := TestLine.coverScale ht hst
  have hfin (F : Prime U) (z : L.T.S) (hf : F.val ⤳ u z) : (p ⁻¹' {q F.val}).Finite := by
    apply hO
    have h' : q (u z) ∈ O := by
      rw [← Scheme.Hom.comp_apply,← hut,Scheme.Hom.comp_apply];exact hA _
    exact (hf.map q.continuous).mem_open O.isOpen h'
  have hnorm := normScore I J hk hy hx hp hU hs' hσ' he he' hb hw' L u hfin (realRes hr).2
  have htgen : t (genericPoint L.T.S) = genericPoint C.T.S := by
    have : Surjective t := ⟨hst⟩
    exact map_genericPoint_of_isDominant t
  have hi (i) : L.score hy (u ≫ σ i) D = s * C.score hw a P := by
    have hcomp : (t ≫ a) ≫ g = ((u ≫ σ i) ≫ j) ≫ g := by
      rw [Category.assoc,hut,Category.assoc,hj,Category.assoc,he]
    have hu : ((u ≫ σ i) ≫ j) ≫ W.toSpec = L.T.toSpec := by
      rw [← hg,← Category.assoc,← hcomp,Category.assoc,hg,Category.assoc,ha,ht]
    rw [← L.score_pull hw hy hr,← hscore hw a (realRes hr).1]
    exact (h L _ _ (by rw [Category.assoc,ha,ht]) hu
      (by rw [Category.assoc,Scheme.Hom.comp_apply,htgen]) hcomp).symm
  apply mul_left_cancel₀ hs₀.ne'
  rw [← hscore (normalOfRegular hx) _ (regularReal hx _),hut,hnorm]
  simp_rw [hi]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

end BCHM.NV.Increment.Pencil
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {n r : ℕ}
  {p : Y.S ⟶ X.S} {g : W.S ⟶ X.S} {j : Y.S ⟶ W.S}
  {D G : Divisor Y} {H P : Divisor W} {hw : IsNormal W.S}

lemma evalSum (hx : Regular X) {ι : Type*} (s : Finset ι)
    (c d : ι → ℕ) (B : ι → Divisor X)
    (h : ∀ i ∈ s, Evaluates g hw (normalOfRegular hx) P (d i) (B i)) :
    Evaluates g hw (normalOfRegular hx) P (∑ i ∈ s,c i*d i) (∑ i ∈ s,c i • B i) := by
  choose O hO h using h
  let U : X.S.Opens := ⟨⋂ i : s, (O i.val i.property : Set X.S),
    isOpen_iInter_of_finite (fun i : s => (O i.val i.property).isOpen)⟩
  refine ⟨U,fun x hx' => Set.mem_iInter.mpr (fun i => hO i.val i.property x hx'),
    fun C a ha hn hu hA => ?_⟩
  rw [C.score_sum _ _ _ _ (fun i => regularReal hx _),Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have ht (z) : (a ≫ g) z ∈ O i hi := Set.mem_iInter.mp (show
    (a ≫ g) z ∈ ⋂ j : s, (O j.val j.property : Set X.S) from hu z) ⟨i,hi⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,C.score_smul _ _ (regularReal hx _),h i hi C a ha hn ht hA,
    Nat.cast_mul,mul_assoc]

theorem multisection [Infinite k] (hx : Regular X) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (I : IntersectionForm Y (n+r+1)) (J : IntersectionForm X (n+1))
    (hg : Restricts j H G) (hh : VeryAmple H) (hfin : AlgebraicGeometry.IsFinite j)
    (hk : g ≫ X.toSpec = W.toSpec) (hj : j ≫ W.toSpec = Y.toSpec)
    (hs : Function.Surjective (j ≫ g)) (hd : Restricts j P D) :
    ∃ (d : ℕ) (B : Divisor X), 0 < d ∧ Tests (j ≫ g) I J G D B ∧
      Evaluates g hw (normalOfRegular hx) P d B := by
  have hk' : (j ≫ g) ≫ X.toSpec = Y.toSpec := by rw [Category.assoc,hk,hj]
  induction r generalizing Y with
  | zero =>
    obtain ⟨d,hd',he⟩ := evaluation hx hy hw hp hq J I hk' hs hk rfl hd
    refine ⟨_,_,hd',fun A T ht => ?_,he⟩
    rw [noTail]
    exact push_mixed hx hy hq hp J I hk' (realRes hd).2 A T ht
  | succ r ih =>
    let M := fun Q : Prime Y => (sliceExists (n := n+r+1) hp I.dimension Q).some
    obtain ⟨F,hf,hf₀,hfs,hfg,_,hP⟩ := chooseCut hy hw hp I J hg hh hj hk' hs ∅
    let E := fun Q => trace hw ((M Q).f ≫ j) P
    have he (Q) : Restricts (M Q).f D (E Q) := through hw hd (trace_spec hw _ (realRes hd).1)
    have aux (Q : Prime Y) : ∃ (d : ℕ) (B : Divisor X), Q ∈ F.support →
        0 < d ∧ Tests ((M Q).f ≫ (j ≫ g)) (M Q).form J
          (trace hw ((M Q).f ≫ j) H) (E Q) B ∧ Evaluates g hw (normalOfRegular hx) P d B := by
      by_cases hQ : Q ∈ F.support
      · have := (M Q).finite
        have hkj : ((M Q).f ≫ j) ≫ W.toSpec = (M Q).Y.toSpec := by
          rw [Category.assoc,hj,(M Q).hk]
        have hkp : ((M Q).f ≫ j) ≫ g ≫ X.toSpec = (M Q).Y.toSpec := by rw [hk,hkj]
        have hsp : Function.Surjective (((M Q).f ≫ j) ≫ g) :=
          onto (projectsTo (M Q).proj hq ((Category.assoc _ _ _).trans hkp)) (by
            rw [Category.assoc,Scheme.Hom.comp_apply,(M Q).generic];exact hP Q hQ)
        obtain ⟨d,B,h⟩ := ih (M Q).normal (M Q).proj (M Q).form
          (trace_spec hw ((M Q).f ≫ j) (realCartier hh.1)) inferInstance hkj hsp
          (trace_spec hw ((M Q).f ≫ j) (realRes hd).1) ((Category.assoc _ _ _).trans hkp)
        rw [Category.assoc] at h
        exact ⟨d,B,fun _ => h⟩
      exact ⟨0,0,fun hn => (hQ hn).elim⟩
    choose d B h using aux
    obtain ⟨c,hc,hc'⟩ := multiplicity hf hf₀
    refine ⟨_,_,Finset.sum_pos (fun Q hQ => Nat.mul_pos (hc' Q hQ) (h Q hQ).1) hfs,?_,
      evalSum hx _ c d B (fun Q hQ => (h Q hQ).2.2)⟩
    intro A T ht
    rw [cutStep (normalOfRegular hx) hy hw hp I M hg (realCartier hf) hfg (realRes hd).2 E he
      A T ht,sum_test hx hq J]
    apply Finset.sum_congr rfl
    intro Q hQ
    rw [hc,(h Q hQ).2.1 A (trace (normalOfRegular hx) ((M Q).f ≫ (j ≫ g)) ∘ A)
      (fun i => trace_spec (normalOfRegular hx) _ (realRes (ht i)).1)]

end BCHM.NV.Increment.Pencil
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open Session1 Pencil
variable {k : Type u} [Field k] {X W : Variety k} {r : ℕ}
  {g : W.S ⟶ X.S} {P H L : Divisor W} {B : Divisor X}

lemma TestLine.field (C : TestLine k) (hx : IsNormal X.S)
    {a : C.T.S ⟶ X.S} (hk : a ≫ X.toSpec = C.T.toSpec) (hb : FieldTrivial B) :
    C.score hx a B = 0 :=
  field_zero_curve C.hn C.hp (by simpa using C.I.dimension)
    (fieldPull hx hk hb (trace_spec hx _ hb.1))

theorem evaluationZero [Infinite k] (hx : Regular X) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (hq : IsHProjective X.toSpec)
    (hk : g ≫ X.toSpec = W.toSpec) (hs : Function.Surjective g)
    (hd : topologicalKrullDim X.S ≠ 0) (hh : VeryAmple H) (hP : RCartier P)
    (hb : FibreAverage g r P H B) (hl : Restricts g B L) :
    ∃ O : X.S.Opens, Wide O ∧ ∀ (C : TestLine k) (a : C.T.S ⟶ W.S),
      a ≫ W.toSpec = C.T.toSpec → (∃ z t, (a ≫ g) z ≠ (a ≫ g) t) →
      (∀ z, (a ≫ g) z ∈ O) → Agrees g hw P ((a ≫ g) (genericPoint C.T.S)) →
      C.score hw a (P-L) = 0 := by
  rcases hb with h|⟨n,d,I,J,_,h⟩
  · exact (hd h.1).elim
  have hx' := normalOfRegular hx
  have hL := (realRes hl).2
  have he (D : Divisor W) (hd : RCartier D) : Restricts (𝟙 W.S) D D := by
    obtain ⟨m,c,A,hA,e⟩ := hd
    exact ⟨m,c,A,A,fun i => Dimension.CurveTheory.identityRestriction _ (hA i),e,e⟩
  obtain ⟨m,F,hm,hF,O,ho,hO⟩ := multisection hx hw hw hp hq I J
    (he H (realCartier hh.1)) hh inferInstance hk (Category.id_comp _)
    (by rw [Category.id_comp];exact hs) (he _ (realSub hP hL))
  rw [Category.id_comp] at hF
  have hz : FieldTrivial F := by
    apply Fibre.mixedDetect hx' hq J (regularReal hx _)
    intro A
    let T := trace hx' g ∘ A
    have ht i : Restricts g (A i) (T i) := trace_spec hx' g (regularReal hx _)
    obtain ⟨h₁,h₂⟩ := h A T (fun i => ⟨regularReal hx _,ht i⟩)
    rw [← hF A T ht,sub_eq_add_neg,← neg_one_smul ℝ,
      inFirst I _ (appendAll RCartier (fun i => (realRes (ht i)).2) (fun _ => realCartier hh.1))
        hP hL,h₂,h₁ B L (regularReal hx _) hl,neg_one_mul,add_neg_cancel]
  refine ⟨O,ho,fun C a ha hn hv he => ?_⟩
  have h' : Agrees g hw (P-L) ((a ≫ g) (genericPoint C.T.S)) := by
    intro T u v hu hv hgen huv
    rw [sub_eq_add_neg,← neg_one_smul ℝ,T.score_linear hw u hP hL,T.score_linear hw v hP hL,
      he T u v hu hv hgen huv,← T.score_pull hx' hw hl u,← T.score_pull hx' hw hl v,huv]
  have ht := hO C a ha hn hv h'
  rw [C.field hx' (by rw [Category.assoc,hk,ha]) hz] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end BCHM.NV.Increment
end

