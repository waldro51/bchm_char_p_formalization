module

public import BCHM.Session5.DesAgreement
import BCHM.Applications
import BCHM.Session5.MovStrict
public import BCHM.Session5.DesWeil
import BCHM.Session5.DesMixed
import BCHM.Session5.DesFibreTransport
import BCHM.Session5.DesTraceCurve
import BCHM.Session5.DesWeightedIndex
import BCHM.Session5.DropProjective
import BCHM.Session1.BBSlope
import BCHM.Session1.BrunnIndex
import BCHM.Session5.AmpleSums
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

/-! General complete-intersection curves on the original source and
their pullbacks to the flattened family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1
variable {k : Type u} [Field k] {X W : Variety k} {n r : ℕ}
  {g : W.S ⟶ X.S} {H P L : Divisor W} {B : Divisor X}

lemma lineHeight (hd : topologicalKrullDim X.S = ↑(n+1:ℕ)) (C : TestLine k)
    {f : C.T.S ⟶ X.S} (hk : f ≫ X.toSpec = C.T.toSpec)
    (hne : ∃ u v, f u ≠ f v) : Order.coheight (f (genericPoint C.T.S)) = n := by
  let x := f (genericPoint C.T.S)
  obtain ⟨a,b,hX,ha,hb⟩ := splitDim x
  have hl := imageLower hk (genericPoint C.T.S)
  rw [(genericPoint_spec C.T.S).def,(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq,
    C.I.dimension,ha] at hl
  have h₁ : a ≤ 1 := by exact_mod_cast hl
  have h₂ : a+b = n+1 := by exact_mod_cast hX.symm.trans hd
  obtain ⟨y,h⟩ : ∃ y, f y ≠ x := by
    by_contra! hn
    obtain ⟨u,v,huv⟩ := hne
    exact huv ((hn u).trans (hn v).symm)
  have hy : x ⤳ f y := (genericPoint_specializes y).map f.continuous
  have hlt : f y < x := lt_iff_le_not_ge.mpr ⟨hy,fun h' => h (hy.antisymm h').eq.symm⟩
  obtain ⟨c,d,hX',_,hd'⟩ := splitDim (f y)
  have h₃ : c+d = n+1 := by exact_mod_cast hX'.symm.trans hd
  have hi := Order.coheight_add_one_le hlt
  rw [hb,hd'] at hi
  have h₄ : b+1 ≤ d := by exact_mod_cast hi
  exact hb.trans (congrArg Nat.cast (show b=n by omega))

def ScoreZero (g : W.S ⟶ X.S) (hw : IsNormal W.S) (D : Divisor W) :=
  ∃ O U : X.S.Opens, Wide O ∧ genericPoint X.S ∈ U ∧
    ∀ (C : TestLine k) (a : C.T.S ⟶ W.S), a ≫ W.toSpec = C.T.toSpec →
      (∀ y, g (a y) ∈ O) → g (a (genericPoint C.T.S)) ∈ U → C.score hw a D = 0

set_option maxHeartbeats 1800000 in
theorem scores [Infinite k] (hx : Regular X) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (hX : IsHProjective X.toSpec)
    (hg : Contraction g) (hh : VeryAmple H) (hP : ClosedMovable P)
    (hn : 0 < n) (hd : topologicalKrullDim X.S = ↑(n+1:ℕ))
    (hw' : topologicalKrullDim W.S = topologicalKrullDim X.S + ↑(r+1:ℕ))
    (ht : TrivialOnOpen g P) (hb : FibreAverage g (r+1) P H B) (hl : Restricts g B L) :
    ScoreZero g hw (P-L) := by
  obtain ⟨O,ho,hO⟩ := wideDimension hg.1 hg.2.2.1 hw'
  obtain ⟨V,hv,hV⟩ := evaluationZero hx hw hp hX hg.1.2 hg.2.2.1 (by rw [hd];positivity)
    hh hP.1 hb hl
  obtain ⟨U,hu,ht⟩ := ht
  obtain ⟨U',hu',_,hi⟩ := Applications.spreadIrreducible g hg hw
  have hu₀ : genericPoint X.S ∈ U := by
    by_contra hn
    exact hu (le_bot_iff.mp fun x hx => (hn ((genericPoint_specializes x).mem_open U.isOpen hx)).elim)
  refine ⟨O ⊓ V,U ⊓ U',fun x h => ⟨ho x h,hv x h⟩,⟨hu₀,hu'⟩,fun C a ha hA h => ?_⟩
  have hk : (a ≫ g) ≫ X.toSpec = C.T.toSpec := by rw [Category.assoc,hg.1.2,ha]
  by_cases hne : ∃ u v, (a ≫ g) u ≠ (a ≫ g) v
  · refine hV C a ha hne (fun y => (hA y).2) ?_
    let x := (a ≫ g) (genericPoint C.T.S)
    have : IrreducibleSpace (g ⁻¹' {x}) :=
      Subtype.irreducibleSpace (irreducibleOverOpen g U' hi x h.2)
    have : IrreducibleSpace (g.fiber x) := (g.fiberHomeo x).irreducibleSpace_iff.mpr inferInstance
    have hc : ∀ v, x ⤳ v → v ∈ O := by
      intro v h'
      obtain ⟨y,rfl⟩ := (imageRange (projectsTo C.hp hX hk)).ge
        (specializes_iff_mem_closure.mp h')
      exact (hA y).1
    have hw'' : topologicalKrullDim W.S = ↑(n+(r+2) : ℕ) := by
      rw [hw',hd,← Nat.cast_add]
      congr 1
      omega
    exact agree (normalOfRegular hx) hw hp hX hg.1.2 hh hP hn hd hw'' ht ho hu₀ hO
      (lineHeight hd C hk hne) hc h.1
  push Not at hne
  have htr := trivialThrough hw ha hP.1
    (g := g) (v := g (a (genericPoint C.T.S)))
    (fun C hC he => ht C hC (by rw [he];exact h.1))
    (fun y => hne y _) (trace_spec hw a hP.1)
  have h₀ : C.score hw a P = 0 :=
    field_zero_curve C.hn C.hp (by simpa using C.I.dimension) htr
  rw [sub_eq_add_neg,← neg_one_smul ℝ,C.score_linear hw a hP.1 (realRes hl).2,h₀,
    ← C.score_pull (normalOfRegular hx) hw hl a,C.score_eq _ (restrictsConstant hne (realRes hl).1),
    map_zero,mul_zero,add_zero]

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil
variable {k : Type u} [Field k] {X W V : Variety k} {g : W.S ⟶ V.S}
  {hw : IsNormal W.S} {D : Divisor W}

lemma moveScores (a : Modification W X) (hg : Function.Surjective g)
    (he : ∀ F : Prime W, 2 ≤ Order.coheight (g F.val) → Exceptional a F)
    (h : ScoreZero g hw D) : ScoreZero a.f hw D := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have : Surjective g := ⟨hg⟩
  let lift (U : V.S.Opens) : X.S.Opens :=
    ⟨(a.f '' (g ⁻¹' (U : Set V.S)ᶜ))ᶜ,
      (a.f.isClosedMap _ (U.isOpen.isClosed_compl.preimage g.continuous)).isOpen_compl⟩
  have hgen (U : V.S.Opens) (hu : genericPoint V.S ∈ U) : genericPoint X.S ∈ lift U := by
    rintro ⟨w,hw,he⟩
    have ht := coheightLower a.projective.2 (modelDimension a) w
    rw [he,generalHeight] at ht
    have h : w = genericPoint W.S :=
      by_contra fun h => one_ne_zero (le_bot_iff.mp ((nonzeroCoheight h).trans ht))
    exact hw (show g w ∈ U by rw [h,map_genericPoint_of_isDominant g];exact hu)
  have hwide (O : V.S.Opens) (ho : Wide O) : Wide (lift O) := by
    intro x hx
    by_cases hx' : x = genericPoint X.S
    · rw [hx']
      exact hgen O (ho _ (by rw [generalHeight];exact bot_le))
    have hc := le_antisymm hx (nonzeroCoheight hx')
    rintro ⟨w,hw,he'⟩
    have h₁ : Order.coheight w ≤ 1 := (coheightLower a.projective.2
      (modelDimension a) w).trans_eq (by rw [he',hc])
    have h₂ := nonzeroCoheight (show w ≠ genericPoint W.S from fun h => hx' (by
      rw [← he',h,GeneralFibre.generic]))
    let F : Prime W := ⟨w,le_antisymm h₁ h₂⟩
    have h₃ : 1 < Order.coheight (g w) := lt_of_not_ge fun h => hw (ho _ h)
    exact he F ((ENat.add_one_le_iff (by simp : (1:ℕ∞) ≠ ⊤)).mpr h₃)
      (show Order.coheight (a.f w) = 1 by rw [he',hc])
  have hmem (U : V.S.Opens) (w : W.S) (h : a.f w ∈ lift U) : g w ∈ U :=
    by_contra fun hn => h ⟨w,hn,rfl⟩
  obtain ⟨O,U,ho,hu,h⟩ := h
  exact ⟨lift O,lift U,hwide O ho,hgen U hu,fun C a ha hO hU =>
    h C a ha (fun y => hmem _ _ (hO y)) (hmem _ _ hU)⟩

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1 BB
variable {k : Type u} [Field k] {X W : Variety k} {n : ℕ}
  {g : W.S ⟶ X.S} {D R : Divisor W} {H : Divisor X}

lemma lastValue (I : IntersectionForm W (n+1)) (hd : RCartier D) (R : Divisor W) :
    I.value (Fin.append (fun _ : Fin n => R) (fun _ : Fin 1 => D)) =
      I.value (Fin.cons D (fun _ => R)) := by
  have he : (fun _ : Fin 1 => D) = Fin.snoc (fun _ : Fin 0 => D) D := by
    funext i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast i => exact Fin.elim0 i
  rw [he,Fin.append_snoc,noTail,reverseLast I _ _ hd]

set_option maxHeartbeats 1600000 in
lemma affineTest [Infinite k] (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (hg : ProjectiveOver g) (hs : Function.Surjective g)
    (he : topologicalKrullDim W.S = topologicalKrullDim X.S)
    (I : IntersectionForm W (n+1)) (hd : RCartier D)
    (hh : AffineSystem H) (hR : Restricts g H R) (h : ScoreZero g hw D) :
    I.value (Fin.cons D (fun _ => R)) = 0 := by
  obtain ⟨O,U,ho,hu,h⟩ := h
  obtain ⟨V,hv,hV⟩ := wideDimension (r := 0) hg hs (by simpa using he)
  have hX := he.symm.trans I.dimension
  obtain ⟨A,hA,_,hp',hres⟩ := profile hx hh hX (O ⊓ V) U
    (fun x h => ⟨ho x h,hv x h⟩) hu (g := g) (fun w h => hV w h.2) ∅ isClosed_empty
    (Set.empty_subset _) (Set.notMem_empty _) (fun _ h => h.elim) (fun _ h => h.elim)
  have e : Restricts (𝟙 W.S ≫ g) H R := by rw [Category.id_comp];exact hR
  have ht (c : ℝ) : c * I.value (Fin.cons D (fun _ => R)) ≤ 0 := by
    rw [← lastValue I hd]
    have htail : ∀ i : Fin 1, RCartier ((fun _ => D) i) := fun _ => hd
    refine (sweep hx hw hg.2 (realCartier hh.1) (B := fun _ : Fin 1 => D) htail
      isClosed_univ hA hp' (genericPoint W.S) True c (fun h => (h trivial).elim)
      ?_ hw hp (j := 𝟙 W.S) (Category.id_comp _) (fun _ => trivial)
      (by simp) I (fun _ => R) (fun _ => D) (fun _ => e) (fun _ => identity hd)).1
    intro Y hy hY j hj hk ht J E hE
    have hd' : topologicalKrullDim W.S = topologicalKrullDim Y.S + n := by
      rw [I.dimension,J.dimension,Nat.cast_add,add_comm]
    obtain ⟨_,hU,hO⟩ := hres _ (coheightFinite hk hd') (ht _).2
    let C : TestLine k := ⟨Y,hy,hY,J⟩
    have hz := h C j hk (fun y =>
      (hO _ ((genericPoint_specializes y).map (j ≫ g).continuous)).1) hU
    rw [C.score_eq hw (hE 0)] at hz
    rw [← Fin.cons_self_tail E,value_one_dim hy hY J (realRes (hE 0)).2,hz,mul_zero]
    exact ⟨le_rfl,fun _ _ => trivial⟩
  exact le_antisymm (by simpa using ht 1) (by simpa using ht (-1))

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1 BB
variable {k : Type u} [Field k] {X W : Variety k} {n : ℕ} {D : Divisor W}

set_option maxHeartbeats 1900000 in
lemma pushZeroOfReal [Infinite k] (a : Modification W X) (hn : IsNormal X.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (J : IntersectionForm W (n+1)) (hd : RCartier D)
    (h : ScoreZero a.f hw D) (hv : RCartier (push a.f D)) :
    ∃ R : Divisor X, PushesTo a D R ∧ FieldTrivial R := by
  have hs := Resolution.surjective a
  have hX := projectiveImage a.projective hs hp
  obtain ⟨I⟩ := formOfDim hn hX ((modelDimension a).symm.trans J.dimension)
  refine ⟨_,pushModification a hn D,Fibre.mixedDetectCartier hn hX I hv fun A hA => ?_⟩
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  have hh := hi.freeze hv
  refine extend_zero hn hX _ hh.linear hh.symm ?_ A hA
  intro H hH
  obtain ⟨r,hr,h'⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hH.1⟩) hH.2
  obtain ⟨b,hb,hB⟩ := affinePower (specIso k) h'
  rw [← mul_smul] at hB
  let m := b*r
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hb hr).ne'
  change q I (push a.f D) H = 0
  apply mul_left_cancel₀ (pow_ne_zero n hm)
  rw [← qScale I hv (realCartier hH.1),mul_zero,Nat.cast_smul_eq_nsmul]
  obtain ⟨L,hL⟩ := takeRes hn a.f (realCartier hB.1)
  rw [q,← push_mixed_of_real hn hw hX hp I J a.projective.2 hd hv (fun _ => m • H) (fun _ => L)
    (fun _ => hL)]
  exact affineTest hn hw hp a.projective hs (modelDimension a) J hd hB hL h

lemma pushZero [Infinite k] (a : Modification W X) (hx : Regular X) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (J : IntersectionForm W (n+1)) (hd : RCartier D)
    (h : ScoreZero a.f hw D) :
    ∃ R : Divisor X, PushesTo a D R ∧ FieldTrivial R :=
  pushZeroOfReal a (normalOfRegular hx) hw hp J hd h (regularReal hx _)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1
variable {k : Type u} [Field k] {X V W : Variety k} {r : ℕ}
  {g : W.S ⟶ V.S} {P L H : Divisor W} {B : Divisor V}

theorem normalOfReal [Infinite k] (a : Modification W X) (hx : IsNormal X.S)
    (hw : Regular W) (hv : Regular V)
    (hp : IsHProjective W.toSpec) (hq : IsHProjective V.toSpec)
    (hg : Contraction g)
    (he : ∀ F : Prime W, 2 ≤ Order.coheight (g F.val) → Exceptional a F)
    (hr : 0 < r) (hd : topologicalKrullDim W.S = topologicalKrullDim V.S + r)
    (hP : ClosedMovable P) (ht : TrivialOnOpen g P) (hh : VeryAmple H)
    (hb : FibreAverage g r P H B) (hl : Restricts g B L)
    (hpush : RCartier (push a.f (P-L))) :
    ∃ R : Divisor X, PushesTo a (P-L) R ∧ FieldTrivial R := by
  by_cases h : topologicalKrullDim V.S ≤ 1
  · exact smallBaseOfReal a hx hw hp hv hq hg.2.2.1 hg.1.2 hr hd h hh hP ht hb hl hpush
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hV := dimensionNat V
  generalize ((topologicalKrullDim V.S).unbotD 0).toNat = d at hV
  have hpos : 1 < d := by
    rw [hV] at h
    exact_mod_cast lt_of_not_ge h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hW : topologicalKrullDim W.S = ↑(n+(r+1)+1:ℕ) := by
    rw [hd,hV,← Nat.cast_add]
    congr 1
    omega
  have hn := normalOfRegular hw
  obtain ⟨J⟩ := formOfDim hn hp hW
  have hs := scores hv hn hp hq hg hh hP (by omega : 0 < n) hV hd ht hb hl
  exact pushZeroOfReal a hx hn hp J (realSub hP.1 (realRes hl).2)
    (moveScores a hg.2.2.1 he hs) hpush

theorem regular [Infinite k] (a : Modification W X) (hx : Regular X)
    (hw : Regular W) (hv : Regular V)
    (hp : IsHProjective W.toSpec) (hq : IsHProjective V.toSpec)
    (hg : Contraction g)
    (he : ∀ F : Prime W, 2 ≤ Order.coheight (g F.val) → Exceptional a F)
    (hr : 0 < r) (hd : topologicalKrullDim W.S = topologicalKrullDim V.S + r)
    (hP : ClosedMovable P) (ht : TrivialOnOpen g P) (hh : VeryAmple H)
    (hb : FibreAverage g r P H B) (hl : Restricts g B L) :
    ∃ R : Divisor X, PushesTo a (P-L) R ∧ FieldTrivial R :=
  normalOfReal a (normalOfRegular hx) hw hv hp hq hg he hr hd hP ht hh hb hl
    (regularReal hx _)

end BCHM.NV.Increment.Sweep
end

