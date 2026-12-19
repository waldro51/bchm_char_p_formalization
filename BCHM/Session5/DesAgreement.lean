module

public import BCHM.Session5.DesSweep
import BCHM.Session5.DesTraceCurve
import BCHM.Session5.DesNormTransfer
public import BCHM.Session5.NormalBase
import BCHM.Session5.MovClosed
import BCHM.Session5.DimCurve
import BCHM.Session1.BBSlope
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.ResolutionGraph
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! Comparing on a normalized component mapping onto a curve.
Both test maps are lifted to that component after one common finite cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil
variable {k : Type u} [Field k] {X W Y : Variety k}
  {g : W.S ⟶ X.S} {j : Y.S ⟶ W.S} {x : X.S} {P : Divisor W}

lemma imageRange (hp : ProjectiveOver g) :
    Set.range g = closure ({g (genericPoint W.S)} : Set X.S) := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr
    (Set.mem_range_self _)) g.isClosedMap.isClosed_range)
  rintro _ ⟨w,rfl⟩
  exact specializes_iff_mem_closure.mp ((genericPoint_specializes w).map g.continuous)

lemma nonconstant (hp : ProjectiveOver g) (hd : topologicalKrullDim (closure ({x} : Set X.S)) = 1)
    (he : g (genericPoint W.S) = x) : ∃ u v, g u ≠ g v := by
  by_contra! hn
  have hr : Set.range g = {x} := by
    rw [← he]
    exact Set.Subset.antisymm (by rintro _ ⟨w,rfl⟩; exact hn w _) (Set.singleton_subset_iff.mpr
      (Set.mem_range_self _))
  rw [imageRange hp,he] at hr
  rw [hr] at hd
  exact zero_ne_one (topologicalKrullDim_eq_zero_of_subsingleton.symm.trans hd)

lemma liftLine (hY : IsHProjective Y.toSpec) (hj : ProjectiveOver j)
    (C : TestLine k) (a : C.T.S ⟶ W.S) (ha : a ≫ W.toSpec = C.T.toSpec)
    (hn : ∃ u v, a u ≠ a v) (hs : a (genericPoint C.T.S) ∈ Set.range j) :
    ∃ (L : TestLine k) (t : L.T.S ⟶ C.T.S) (u : L.T.S ⟶ Y.S),
      t ≫ C.T.toSpec = L.T.toSpec ∧ Function.Surjective t ∧ t ≫ a = u ≫ j := by
  obtain ⟨V,l,q,hl,hcl,hq,hq'⟩ := closedImage hj
  have := isProper_of_isProjectiveMorphism _ hj.1
  have hsub : Set.range a ⊆ Set.range l := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := ((genericPoint_specializes z).map a.continuous).mem_closed
      j.isClosedMap.isClosed_range hs
    rw [← hq,Scheme.Hom.comp_apply] at hy
    exact ⟨_,hy⟩
  obtain ⟨b,hb⟩ := closedFactor l hsub
  have := hl.1.isSeparated
  have hp : ProjectiveOver q :=
    ⟨IsProjectiveMorphism.of_comp _ l (by rw [hq];exact hj.1),
      by rw [← hl.2,← Category.assoc,hq,hj.2]⟩
  have hk : b ≫ V.toSpec = C.T.toSpec := by rw [← hl.2,← Category.assoc,hb,ha]
  obtain ⟨u,v,h⟩ := hn
  rw [← hb,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at h
  obtain ⟨L,t,c,ht,hst,he⟩ := TestLine.lift hp hq' hk ⟨u,v,fun e => h (congrArg l e)⟩
  exact ⟨L,t,c,ht,hst,by rw [← hb,← Category.assoc,he,Category.assoc,hq]⟩

lemma fromComponent (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hX : IsHProjective X.toSpec) (hY : IsHProjective Y.toSpec)
    (hj : j ≫ W.toSpec = Y.toSpec) (hg : g ≫ X.toSpec = W.toSpec)
    (hd : topologicalKrullDim (closure ({x} : Set X.S)) = 1)
    (hs : ∀ w, g w = x → w ∈ Set.range j) (hP : RCartier P)
    (h : ∀ (C : TestLine k) (a b : C.T.S ⟶ Y.S), a ≫ Y.toSpec = C.T.toSpec →
      (a ≫ j ≫ g) (genericPoint C.T.S) = x → a ≫ j ≫ g = b ≫ j ≫ g →
      C.score hw (a ≫ j) P = C.score hw (b ≫ j) P) : Agrees g hw P x := by
  intro C a b ha hb he hab
  have hk : (a ≫ g) ≫ X.toSpec = C.T.toSpec := by rw [Category.assoc,hg,ha]
  obtain ⟨u,v,huv⟩ := nonconstant (projectsTo C.hp hX hk) hd he
  have ha' : a u ≠ a v := fun h => huv (congrArg g h)
  rw [hab] at huv
  have hb' : b u ≠ b v := fun h => huv (congrArg g h)
  obtain ⟨A,t,r,ht,hst,hr⟩ := liftLine hY (projectsTo hY hp hj) C a ha ⟨_,_,ha'⟩ (hs _ he)
  have : Surjective t := ⟨hst⟩
  have ht' := map_genericPoint_of_isDominant t
  have htb : (t ≫ b) ≫ W.toSpec = A.T.toSpec := by rw [Category.assoc,hb,ht]
  obtain ⟨L,s,d,hl,hsl,hb''⟩ := liftLine hY (projectsTo hY hp hj) A (t ≫ b) htb
    (TestLine.horizontal hb hst ⟨_,_,hb'⟩) (hs _ (by
      rw [Scheme.Hom.comp_apply,ht',← Scheme.Hom.comp_apply,← hab,he]))
  have : Surjective s := ⟨hsl⟩
  have hs' := map_genericPoint_of_isDominant s
  have hc := h L (s ≫ r) d (by
    rw [Category.assoc,← hj,← Category.assoc r,← hr,Category.assoc,ha,ht,hl]) (by
    rw [Category.assoc,← Category.assoc r,← hr,Category.assoc,
      Scheme.Hom.comp_apply,hs',Scheme.Hom.comp_apply,ht',he]) (by
    rw [Category.assoc,← Category.assoc r,← hr,Category.assoc,hab,
      ← Category.assoc d,← hb'',Category.assoc,Category.assoc])
  obtain ⟨m,hm,hM⟩ := TestLine.coverScale ht hst
  obtain ⟨n,hn,hN⟩ := TestLine.coverScale hl hsl
  rw [Category.assoc,← hr,← hb'',hN hw _ hP,hN hw _ hP,hM hw _ hP,hM hw _ hP] at hc
  exact mul_left_cancel₀ hm.ne' (mul_left_cancel₀ hn.ne' hc)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil
variable {k : Type u} [Field k] {X W Y Z : Variety k}
  {g : W.S ⟶ X.S} {j : Y.S ⟶ W.S} {x : X.S} {P : Divisor W}
  {D L : Divisor Y} {B : NormalBase Z} {q : Y.S ⟶ B.V.S} {l : Z.S ⟶ X.S}

lemma along (C : TestLine k) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (hj : j ≫ W.toSpec = Y.toSpec)
    {F : Divisor B.V} (hd : Restricts j P D) (hf : Restricts q F L)
    (he : FieldTrivial (D-L))
    (u : C.T.S ⟶ Y.S) (hu : (u ≫ j) ≫ W.toSpec = C.T.toSpec) :
    C.score hw (u ≫ j) P = C.score B.normal (u ≫ q) F := by
  rw [C.score_pull hw hy hd,C.score_pull B.normal hy hf]
  have hz := C.field hy (a := u) (by rwa [Category.assoc,hj] at hu) he
  rw [sub_eq_add_neg,← neg_one_smul ℝ,C.score_linear hy _ (realRes hd).2
    (realRes hf).2,neg_one_mul,← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

lemma normalizedPair (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (hj : j ≫ W.toSpec = Y.toSpec) (hg : g ≫ X.toSpec = W.toSpec)
    (hl : ProjectiveOver l) [IsClosedImmersion l] (hp : IsHProjective Z.toSpec)
    (hql : q ≫ B.a.f ≫ l = j ≫ g) (heq : l (genericPoint Z.S) = x)
    {F : Divisor B.V} (hd : Restricts j P D) (hf : Restricts q F L)
    (he : FieldTrivial (D-L))
    (C : TestLine k) (u v : C.T.S ⟶ Y.S) (hu : u ≫ Y.toSpec = C.T.toSpec)
    (hx : (u ≫ j ≫ g) (genericPoint C.T.S) = x) (hc : u ≫ j ≫ g = v ≫ j ≫ g) :
    C.score hw (u ≫ j) P = C.score hw (v ≫ j) P := by
  have hu' : (u ≫ j) ≫ W.toSpec = C.T.toSpec := by rw [Category.assoc,hj,hu]
  have hv' : (v ≫ j) ≫ W.toSpec = C.T.toSpec := by
    rw [← hg,Category.assoc,← Category.assoc j,← Category.assoc v,← hc,Category.assoc,Category.assoc,hg,hj,hu]
  rw [along C hw hy hj hd hf he u hu',along C hw hy hj hd hf he v hv']
  let p := (u ≫ q) ≫ B.a.f
  have hpl : p ≫ l = u ≫ j ≫ g := by unfold p;rw [Category.assoc,Category.assoc,hql]
  have hpk : p ≫ Z.toSpec = C.T.toSpec := by
    rw [← hl.2,← Category.assoc,hpl,Category.assoc,Category.assoc,hg,hj,hu]
  have hgen : p (genericPoint C.T.S) = genericPoint Z.S := by
    apply l.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hpl,hx,heq]
  have hs := onto (projectsTo C.hp hp hpk) hgen
  have eq : u ≫ q = v ≫ q := by
    apply (B.lift C.T p C.hn hs).unique rfl
    apply (cancel_mono l).mp
    rw [hpl,Category.assoc,Category.assoc,hql,hc]
  rw [eq]

lemma openOnImage (hw : IsNormal W.S) (hj : j ≫ W.toSpec = Y.toSpec)
    (hql : q ≫ B.a.f ≫ l = j ≫ g) {O : X.S.Opens}
    (ho : (j ≫ g) (genericPoint Y.S) ∈ O)
    (hd : Restricts j P D)
    (ht : ∀ C : Curve W, C.Vertical g → g (C.f (genericPoint C.T.S)) ∈ O → ZeroOn P C) :
    TrivialOnOpen q D := by
  refine ⟨(B.a.f ≫ l) ⁻¹ᵁ O,fun e => ?_,fun C hC hη => ?_⟩
  · rw [← hql] at ho
    have hq : q (genericPoint Y.S) ∈ (B.a.f ≫ l) ⁻¹ᵁ O := ho
    rw [e] at hq
    exact hq
  by_cases hn : ∃ x y, (C.f ≫ j) x ≠ (C.f ≫ j) y
  · let C' : Curve W := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ j,
      by rw [Category.assoc,hj,C.overK],hn⟩
    have he (x) : g (C'.f x) = (B.a.f ≫ l) (q (C.f x)) := by
      change (j ≫ g) (C.f x) = (q ≫ B.a.f ≫ l) (C.f x)
      rw [hql]
    obtain ⟨F,hF,h₀⟩ := ht C' (fun x y => by rw [he,he,hC x y]) (by rw [he];exact hη)
    exact ⟨F,through hw hd (g := C.f) hF,h₀⟩
  push Not at hn
  exact ⟨0,through hw hd (restrictsConstant hn (realRes hd).1),by simp⟩

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil
variable {k : Type u} [Field k] {X W Y : Variety k} {n : ℕ}
  {g : W.S ⟶ X.S} {j : Y.S ⟶ W.S} {x : X.S} {H : Divisor X}

lemma generalHeight : Order.coheight (genericPoint X.S) = 0 :=
  Order.coheight_eq_zero.mpr fun z _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes z)

lemma onCurve (hx : topologicalKrullDim X.S = ↑(n+1:ℕ)) (x : X.S) :
    Order.coheight x = n ↔ topologicalKrullDim (closure ({x} : Set X.S)) = 1 := by
  obtain ⟨a,b,h,ha,hb⟩ := splitDim x
  have e : a+b = n+1 := by exact_mod_cast h.symm.trans hx
  rw [ha,hb]
  constructor
  · intro h
    have h' : b=n := by exact_mod_cast h
    exact_mod_cast (show a=1 by omega)
  intro h
  have h' : a=1 := by exact_mod_cast h
  exact_mod_cast (show b=n by omega)

lemma comparable {y : X.S} (hs : x ⤳ y) (hx : Order.coheight x = n)
    (hy : Order.coheight y = n) : x = y := by
  by_contra hn
  have h : y < x := lt_iff_le_not_ge.mpr ⟨hs,fun h => hn (hs.antisymm h).eq⟩
  have e := Order.coheight_add_one_le h
  rw [hx,hy] at e
  exact Nat.not_succ_le_self n (by exact_mod_cast e)

theorem profile [Infinite k] (hx : IsNormal X.S) (hh : BB.AffineSystem H)
    (hd : topologicalKrullDim X.S = ↑(n+1:ℕ)) (O U : X.S.Opens)
    (ho : Wide O) (hu : genericPoint X.S ∈ U)
    (hg : ∀ w, g w ∈ O → Order.coheight (g w) ≤ Order.coheight w)
    (Z : Set X.S) (hz : IsClosed Z) (hz' : Z ⊆ O)
    (hz₀ : genericPoint X.S ∉ Z) (hZ : ∀ x ∈ Z, (n : ℕ∞) ≤ Order.coheight x)
    (hZu : ∀ x ∈ Z, Order.coheight x = n → x ∈ U) :
    ∃ A : Fin n → Divisor X, (∀ l, Chosen H (A l)) ∧
      (∀ l, Z ⊆ support (A l)) ∧ ProperCuts g Set.univ 0 A ∧
      ∀ w : W.S, Order.coheight w = n → (∀ l, g w ∈ support (A l)) →
        Order.coheight (g w) = n ∧ g w ∈ U ∧ ∀ v, g w ⤳ v → v ∈ O := by
  have hU : Bound (𝟙 X.S) (Z ∩ (U : Set X.S)ᶜ) (n+1) := by
    intro x h
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp : (n : ℕ∞) ≠ ⊤)).mpr
      (lt_of_le_of_ne (hZ x h.1) fun e => h.2 (hZu x h.1 e.symm))
  have hb : Bound (𝟙 X.S) (Set.univ ∩ (O : Set X.S)ᶜ) (0+2) := by
    intro x h
    have hn : 1 < Order.coheight x := lt_of_not_ge fun h' => h.2 (ho _ h')
    exact (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr hn
  obtain ⟨A,hA,hp,h⟩ := chooseCuts hx hh U.isOpen.isClosed_compl O.isOpen.isClosed_compl
    hz hz₀ (g := g) (n := n) (fun w h => (hZ _ h).trans (hg _ (hz' h))) hZ hU
    (fun v h => (h.2 (hz' h.1)).elim) isClosed_univ (fun _ _ => bot_le)
    (fun _ _ => bot_le) (fun v h => by
      simpa using nonzeroCoheight (show v ≠ genericPoint X.S from fun e => h.2 (e.symm ▸ hu)))
      hb (Nat.zero_add n)
  have hO (v) (hv : ∀ l, v ∈ support (A l)) : v ∈ O := by
    by_contra hn
    have hh := (h v trivial hv).2.2 hn
    obtain ⟨a,b,hX,_,he⟩ := splitDim v
    rw [he] at hh
    have h₁ : n+2 ≤ b := by exact_mod_cast hh
    have h₂ : a+b=n+1 := by exact_mod_cast hX.symm.trans hd
    omega
  refine ⟨A,fun l => (hA l).1,fun l => (hA l).2,hp,fun w hw hw' => ?_⟩
  obtain ⟨h₁,h₂,_⟩ := h _ trivial hw'
  have he := le_antisymm ((hg w (hO _ hw')).trans_eq hw) h₁
  refine ⟨he,?_,fun v hv => hO _ (fun l => hv.mem_closed
    (isClosed_biUnion_finset fun _ _ => isClosed_closure) (hw' l))⟩
  by_contra hn
  have hh := h₂ hn
  rw [he] at hh
  exact Nat.not_succ_le_self n (by exact_mod_cast hh)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil
variable {k : Type u} [Field k] {X W Y : Variety k} {n r : ℕ}
  {j : Y.S ⟶ W.S} {H P L : Divisor W}

def pairTail (r : ℕ) (H P : Divisor W) : Fin (r+2) → Divisor W :=
  Fin.snoc (Fin.snoc (fun _ : Fin r => H) P) P

lemma pairTail_real (hh : RCartier H) (hp : RCartier P) (i : Fin (r+2)) :
    RCartier (pairTail r H P i) := by
  cases i using Fin.lastCases with
  | last => simpa [pairTail] using hp
  | cast i =>
    cases i using Fin.lastCases with
    | last => simpa [pairTail] using hp
    | cast i => simpa [pairTail] using hh

lemma pairTail_res {D F : Divisor Y} (hh : Restricts j H D) (hp : Restricts j P F)
    (i : Fin (r+2)) : Restricts j (pairTail r H P i) (pairTail r D F i) := by
  cases i using Fin.lastCases with
  | last => simpa [pairTail] using hp
  | cast i =>
    cases i using Fin.lastCases with
    | last => simpa [pairTail] using hp
    | cast i => simpa [pairTail] using hh

lemma pairTail_value (I : IntersectionForm W (r+2)) (H P : Divisor W) :
    I.value (pairTail r H P) = I.pair H P P := by
  have h : I.value (pairTail r H P ∘ Fin.rev) = _ := I.symmetric _ Fin.revPerm
  rw [← h,pairTail,Fin.snoc_comp_rev,Fin.snoc_comp_rev]
  rfl

lemma pairTail_positive (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+(r+2))) (hh : VeryAmple H) (hP : ClosedMovable P)
    (hL : FreeDiv L) :
    0 ≤ I.value (Fin.append (fun _ : Fin n => L) (pairTail r H P)) := by
  let T := Fin.append (fun _ : Fin n => L) (fun _ : Fin r => H)
  have hT : ∀ i, FreeDiv (T i) :=
    appendAll FreeDiv (fun _ => hL) (fun _ => FreeDiv.ofVeryAmple hh)
  let B := Fin.append (fun _ : Fin n => L) (pairTail r H P)
  have h : I.value (B ∘ Fin.rev) = I.value B := I.symmetric _ Fin.revPerm
  change 0 ≤ I.value B
  rw [← h,show B = Fin.snoc (Fin.snoc T P) P by
    unfold B pairTail T;rw [Fin.append_snoc,Fin.append_snoc],Fin.snoc_comp_rev,Fin.snoc_comp_rev]
  exact closedPair hw hp I hP hP _ (fun l => hT l.rev)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1 BB
variable {k : Type u} [Field k] {X W Y : Variety k} {n r : ℕ}
  {g : W.S ⟶ X.S} {j : Y.S ⟶ W.S} {H P : Divisor W}
  {O : X.S.Opens} {z : W.S}

set_option maxHeartbeats 2200000 in
lemma atCurve (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hX : IsHProjective X.toSpec) (hy : IsNormal Y.S) (hY : IsHProjective Y.toSpec)
    [hj' : AlgebraicGeometry.IsFinite j] (hj : j ≫ W.toSpec = Y.toSpec)
    (hg : g ≫ X.toSpec = W.toSpec) (hh : VeryAmple H) (hP : RCartier P)
    (hd : topologicalKrullDim X.S = ↑(n+1:ℕ))
    (ht : ∀ C : Curve W, C.Vertical g → g (C.f (genericPoint C.T.S)) ∈ O → ZeroOn P C)
    (hz : Order.coheight (g z) = n) (hz' : ∀ w, g w = g z → z ⤳ w)
    (hv : Order.coheight ((j ≫ g) (genericPoint Y.S)) = n)
    (ho : (j ≫ g) (genericPoint Y.S) ∈ O)
    (J : IntersectionForm Y (r+2)) (R : Fin (r+2) → Divisor Y)
    (hR : ∀ l, Restricts j (pairTail r H P l) (R l)) :
    J.value R ≤ 0 ∧ (J.value R = 0 → z ∈ Set.range j → Agrees g hw P (g z)) := by
  have hkg : (j ≫ g) ≫ X.toSpec = Y.toSpec := by rw [Category.assoc,hg,hj]
  have hproj := projectsTo hY hX hkg
  obtain ⟨Z,l,p,hl,hcl,hpl,hsp⟩ := closedImage hproj
  have : Surjective p := ⟨hsp⟩
  have hgen : l (genericPoint Z.S) = (j ≫ g) (genericPoint Y.S) := by
    rw [← hpl,Scheme.Hom.comp_apply,map_genericPoint_of_isDominant p]
  have hZ : IsHProjective Z.toSpec := by
    rw [← hl.2]
    exact IsProjectiveMorphism.comp hl.1 hX
  have hZd : topologicalKrullDim Z.S = 1 := by
    rw [l.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,
      imageRange hl,hgen]
    exact (onCurve hd _).mp hv
  obtain ⟨B⟩ := normalBaseExists Z
  obtain ⟨q,hq,_⟩ := B.lift Y p hy hsp
  have hq' : q ≫ B.a.f ≫ l = j ≫ g := by rw [← Category.assoc,hq,hpl]
  have hpk : p ≫ Z.toSpec = Y.toSpec := by rw [← hl.2,← Category.assoc,hpl,hkg]
  have hqs := B.onto (projectsTo hY hZ hpk) hsp hq
  obtain ⟨F,hF⟩ := restrictCartier_exists hw j hh.1
  obtain ⟨D,hD⟩ := takeRes hw j hP
  have ha := affineAmple hw hy (affineAbsolute (affineSystem hh)) hF
  erw [hj] at ha
  have hr := trace_congr hw hy hY J hR (pairTail_res (cartierRes hF) hD)
  rw [hr,pairTail_value]
  obtain ⟨hneg,he⟩ := overCurve hy hY B.normal ((modelDimension B.a).trans hZd)
    hqs J ha (realRes hD).2 (openOnImage hw hj hq' ho hD ht)
  refine ⟨hneg,fun heq h => ?_⟩
  obtain ⟨A,L,hA,hL⟩ := he heq
  have hs : ∀ w, g w = g z → w ∈ Set.range j := fun w e =>
    (hz' w e).mem_closed j.isClosedMap.isClosed_range h
  obtain ⟨y,hy'⟩ := h
  have hl' : l (genericPoint Z.S) = g z := by
    rw [hgen]
    refine comparable ?_ hv hz
    exact hy' ▸ ((genericPoint_specializes y).map (j ≫ g).continuous)
  exact fromComponent hw hp hX hY hj hg ((onCurve hd _).mp hz) hs hP
    (normalizedPair hw hy hj hg hl hZ hq' hl' hD hA hL)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1 BB
variable {k : Type u} [Field k] {X W : Variety k} {n r : ℕ}
  {g : W.S ⟶ X.S} {H P : Divisor W}
  {O U : X.S.Opens} {x : X.S}

lemma identity (h : RCartier P) : Restricts (𝟙 W.S) P P := by
  obtain ⟨m,c,A,hA,e⟩ := h
  exact ⟨m,c,A,A,fun i => Dimension.CurveTheory.identityRestriction _ (hA i),e,e⟩

set_option maxHeartbeats 2400000 in
theorem agree [Infinite k] (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (hX : IsHProjective X.toSpec)
    (hg : g ≫ X.toSpec = W.toSpec) (hh : VeryAmple H) (hP : ClosedMovable P)
    (hn : 0 < n) (hd : topologicalKrullDim X.S = ↑(n+1:ℕ))
    (hdW : topologicalKrullDim W.S = ↑(n+(r+2) : ℕ))
    (ht : ∀ C : Curve W, C.Vertical g → g (C.f (genericPoint C.T.S)) ∈ U → ZeroOn P C)
    (ho : Wide O) (hu : genericPoint X.S ∈ U)
    (hg' : ∀ w, g w ∈ O → Order.coheight (g w) ≤ Order.coheight w)
    (he : Order.coheight x = n) (hO : ∀ v, x ⤳ v → v ∈ O) (hU : x ∈ U)
    [hi : IrreducibleSpace (g.fiber x)] : Agrees g hw P x := by
  let z := g.fiberι x (genericPoint (g.fiber x))
  have hz : g z = x := (g.range_fiberι x).le (Set.mem_range_self _)
  have hz' (w) (h : g w = g z) : z ⤳ w := by
    obtain ⟨y,rfl⟩ := (g.range_fiberι x).ge (h.trans hz)
    exact (genericPoint_specializes y).map (g.fiberι x).continuous
  obtain ⟨M,hM,_⟩ := effectiveAmple hx (overSpec X hX)
  obtain ⟨a,ha,hA⟩ := affinePower (specIso k) hM
  let Z := closure ({x} : Set X.S)
  have hz₀ : genericPoint X.S ∉ Z := by
    intro h
    have h' := ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes x)).eq
    rw [h',generalHeight] at he
    exact hn.ne' (by exact_mod_cast he.symm)
  obtain ⟨A,hA',hZ,hp',hres⟩ := profile hx hA hd O U ho hu hg' Z isClosed_closure
    (fun v h => hO v (specializes_iff_mem_closure.mpr h)) hz₀
    (fun v h => he ▸ Order.coheight_anti (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr h)))
    (fun v h hv => comparable (specializes_iff_mem_closure.mpr h) he hv ▸ hU)
  have hF : FreeDiv (a • M) := by
    refine ⟨hA.1,fun y => ?_⟩
    obtain ⟨s,V,hv,_,hs,_,hg⟩ := hA.2 y
    exact ⟨s,hs,(hg _).mp hv⟩
  obtain ⟨L,hL,hf⟩ := hF.pull hx g
  obtain ⟨I⟩ := formOfDim hw hp hdW
  have htail := pairTail_real (r := r) (realCartier hh.1) hP.1
  have e : Restricts (𝟙 W.S ≫ g) (a • M) L := by rw [Category.id_comp];exact cartierRes hL
  have h := sweep hx hw hg hF.real htail isClosed_univ hA' hp' z (Agrees g hw P x) 1
    (fun _ l => hZ l (by rw [hz];exact subset_closure (Set.mem_singleton _)))
    (fun Y hy hY j hj hk hv J R hR => by
      have hd' : topologicalKrullDim W.S = topologicalKrullDim Y.S + n := by
        rw [hdW,J.dimension,Nat.cast_add,add_comm]
      obtain ⟨h₁,h₂,_⟩ := hres _ (coheightFinite hk hd') (hv _).2
      rw [one_mul,← hz]
      exact atCurve hw hp hX hy hY hk hg hh hP.1 hd ht (hz.symm ▸ he) hz' h₁ h₂ J R hR)
    hw hp (j := 𝟙 W.S) (Category.id_comp _) (fun _ => trivial)
    (by simp) I (fun _ => L) _ (fun _ => e) (fun l => identity (htail l))
  rw [one_mul] at h
  exact h.2 (le_antisymm h.1 (pairTail_positive hw hp I hh hP hf)) ⟨z,rfl⟩

end BCHM.NV.Increment.Sweep
end

