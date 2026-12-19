module

public import BCHM.Session1.BBDisplay
public import BCHM.Session1.BBNoFixed
public import BCHM.Session1.BBPair
public import BCHM.Session1.BBProdAll
public import BCHM.Session2.ResolutionGraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.JacobsonSpace

/-! Extending the ordered list of centres by one final point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1
variable {r m : ℕ}

def append {α : Type*} (b : Fin r → α) (z : α) : Fin (r+1) → α :=
  Fin.snoc b z

@[simp] theorem append_last {α : Type*} (b : Fin r → α) (z : α) :
    append b z (Fin.last r) = z := by simp [append]
@[simp] theorem append_cast {α : Type*} (b : Fin r → α) (z : α) (i : Fin r) :
    append b z i.castSucc = b i := by simp [append]

def more (s : Finset (Fin r)) (p : Prop) : Finset (Fin (r+1)) :=
  if p then insert (Fin.last r) (s.map Fin.castSuccEmb) else s.map Fin.castSuccEmb

@[simp] theorem more_cast (s : Finset (Fin r)) (p : Prop) (i : Fin r) :
    i.castSucc ∈ more s p ↔ i ∈ s := by
  unfold more
  split <;> simp

@[simp] theorem more_last (s : Finset (Fin r)) (p : Prop) :
    Fin.last r ∈ more s p ↔ p := by
  unfold more
  split <;> simp_all

theorem more_sum (s : Finset (Fin r)) (p : Prop) (b : Fin r → ℕ) (d : ℕ) :
    ∑ i ∈ more s p, ((append b d i : ℕ) : ℝ) =
      (∑ i ∈ s, (b i : ℝ)) + if p then (d:ℝ) else 0 := by
  have hn : Fin.last r ∉ s.map Fin.castSuccEmb := by simp
  unfold more
  split <;> simp_all [Finset.sum_insert hn,Finset.sum_map,add_comm]

theorem more_disjoint (s t : Finset (Fin r)) (p q : Prop) (h : Disjoint s t)
    (hpq : p → ¬ q) : Disjoint (more s p) (more t q) := by
  apply Finset.disjoint_left.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hpq
  | cast i =>
    simpa using (show i ∈ s → i ∉ t from fun h' => Finset.disjoint_left.mp h h')

def extendNear (s : Fin r → Finset (Fin r)) (p : Fin r → Prop) :
    Fin (r+1) → Finset (Fin (r+1)) :=
  append (fun i => more (s i) (p i)) ∅

theorem next_later (s : Fin r → Finset (Fin r)) (p : Fin r → Prop)
    (hs : ∀ i, ∀ j ∈ s i, i < j) :
    ∀ i, ∀ j ∈ extendNear s p i, i < j := by
  intro i
  induction i using Fin.lastCases with
  | last => simp [extendNear]
  | cast i =>
    intro j
    induction j using Fin.lastCases with
    | last => exact fun _ => Fin.castSucc_lt_last _
    | cast j => simpa [extendNear] using hs i j

end BCHM.BB.Centres
end

/-! Keeping the given open set unchanged and extending contraction
of each marked section over its finitely many missing points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X V S Y W : Variety k} {H : Divisor X} {N m : ℕ} {d : ℝ}
  {s : Fin N → X.F} {F : Pencil H m d} {j : F.V.S ⟶ Y.S} {M : Divisor Y}

theorem markContract (h : Display H s F.g j M) (a : Modification Y F.S)
    (hj : j ≫ a.f = F.j) (ho : ∀ y, a.f y ∈ Set.range F.j → y ∈ Set.range j)
    (i : Fin m) (C : Curve Y) (hm : IsClosedImmersion (C.f ≫ a.f))
    (hc : ∀ y, F.a (a.f (C.f y)) = (F.marks i).val)
    (p : Y.S ⟶ X.S) (hp : p ≫ X.toSpec = Y.toSpec) (he : j ≫ p = F.g) :
    ∀ y z, p (C.f y) = p (C.f z) := by
  have := h.immersion
  have := F.openImm
  have := C.T.locallyFiniteType
  have : JacobsonSpace C.T.S := LocallyOfFiniteType.jacobsonSpace C.T.toSpec
  let W := C.f ⁻¹' (Set.range j)
  have hw : IsOpen W := j.isOpenEmbedding.isOpen_range.preimage C.f.continuous
  have hη : genericPoint C.T.S ∈ W := by
    apply ho
    apply not_not.mp
    apply finiteComplement F.j.isOpenEmbedding.isOpen_range.isClosed_compl F.finite
    intro h'
    obtain ⟨u,v,huv⟩ := C.nonconstant
    have hv (y) : (C.f ≫ a.f) y = (C.f ≫ a.f) (genericPoint C.T.S) :=
      ((genericPoint_specializes y).map (C.f ≫ a.f).continuous).mem_closed h' rfl
    exact huv (congrArg C.f ((C.f ≫ a.f).isClosedEmbedding.injective
      ((hv u).trans (hv v).symm)))
  obtain ⟨x,hx⟩ := F.fixed i
  have hc' (y) (hy : y ∈ W) : p (C.f y) = x := by
    obtain ⟨v,hv⟩ := hy
    rw [← hv,← Scheme.Hom.comp_apply,he]
    apply hx
    rw [← hj,Scheme.Hom.comp_apply,hv,hc]
  obtain ⟨y,hy,hcl⟩ := nonempty_inter_closedPoints
    (show W.Nonempty from ⟨_,hη⟩) hw.isLocallyClosed
  have ht : IsProper ((C.f ≫ p) ≫ X.toSpec) := by
    rw [Category.assoc,hp,C.overK]
    exact isProper_of_isProjectiveMorphism _ C.proper
  have := separated X
  have hg := IsProper.of_comp (C.f ≫ p) X.toSpec
  have hz := (C.f ≫ p).isClosedMap {y} hcl
  rw [Set.image_singleton,Scheme.Hom.comp_apply,hc' y hy] at hz
  have H (z) : p (C.f z) = x := ((genericPoint_specializes z).map (C.f ≫ p).continuous).mem_closed hz
    (Set.mem_singleton_iff.mpr (hc' _ hη))
  exact fun z w => (H z).trans (H w).symm

theorem open_unique (f : W.S ⟶ Y.S) (U : Y.S.Opens) (hi : IsIso (f ∣_ U))
    {x y : W.S} (hx : f x ∈ U) (he : f x = f y) : x = y := by
  let a : (f ⁻¹ᵁ U).toScheme := ⟨x,hx⟩
  let b : (f ⁻¹ᵁ U).toScheme := ⟨y,show f y ∈ U from he ▸ hx⟩
  have h : (f ∣_ U) a = (f ∣_ U) b :=
    Subtype.ext ((morphismRestrict_base_coe f U a).trans
      (he.trans (morphismRestrict_base_coe f U b).symm))
  exact congrArg (f ⁻¹ᵁ U).ι ((f ∣_ U).isOpenEmbedding.injective h)

theorem preserveDomain (h : Display H s F.g j M) (a : Modification Y F.S)
    (ho : ∀ y, a.f y ∈ Set.range F.j → y ∈ Set.range j)
    (b : Modification W Y) (j' : F.V.S ⟶ W.S) (hj' : j' ≫ b.f = j)
    {x : Y.S} (hc : IsClosed ({x} : Set Y.S)) (hb : ∀ i, ¬ GeneratesAt M 1 (h.w i) x)
    (hi : IsIso (b.f ∣_ (⟨{x}ᶜ,hc.isOpen_compl⟩ : Y.S.Opens))) :
    ∀ z, (b.f ≫ a.f) z ∈ Set.range F.j → z ∈ Set.range j' := by
  intro z hz
  obtain ⟨y,hy⟩ := ho _ hz
  refine ⟨y,open_unique b.f _ hi ?_ ?_⟩
  · rw [← Scheme.Hom.comp_apply,hj']
    obtain ⟨i,hi⟩ := h.agrees y
    exact fun he => hb i ((show j y = x from he) ▸ hi)
  rw [← Scheme.Hom.comp_apply,hj',hy]
  rfl
end BCHM.BB.Centres
end

/-! Bookkeeping for actual Cartier pullback, not just its class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y T : Variety k}
  {D A : Divisor X} {M L : Divisor Y} {a : Modification Y X}
  {ι : Type} {r : ℕ}

abbrev Transform (a : Modification Y X) (D : Divisor X) (M : Divisor Y) :=
  Pull a.f (fieldEquiv a).toAlgHom D M

theorem transform (a : Modification Y X) (hx : IsNormal X.S) (hd : Cartier D) :
    ∃ M, Transform a D M := pull a.generic hx hd

theorem trans_zero (a : Modification Y X) (hx : IsNormal X.S) :
    Transform a 0 0 := by
  obtain ⟨M,hM⟩ := transform a hx (restrict_zero (𝟙 X.S)).1
  have he : M = 0 := by
    ext Q
    have hl : LocalEquation (0 : Divisor X) (a.f Q.val) 1 :=
      ⟨⊤,trivial,one_ne_zero,by simp [ord]⟩
    obtain ⟨U,hu,_,hU⟩ := hM.frame hl
    rw [hU Q hu]
    simp [ord]
  exact he ▸ hM

theorem trans_neg (h : Transform a D M) : Transform a (-D) (-M) := by
  obtain ⟨N,hN⟩ := transform a h.normal (cartier_neg h.source)
  have he : N = -M := by
    ext Q
    obtain ⟨t,ht⟩ := frames_of_cartier h.source (a.f Q.val)
    obtain ⟨U,hu,_,hU⟩ := hN.frame (frame_inv ht)
    obtain ⟨V,hv,_,hV⟩ := frame_inv (h.frame ht)
    rw [hU Q hu,hV Q hv,map_inv₀]
  exact he ▸ hN

theorem trans_sub (h : Transform a D M) (h' : Transform a A L) :
    Transform a (D-A) (M-L) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add (trans_neg h')

theorem trans_sum (a : Modification Y X) (hx : IsNormal X.S)
    (s : Finset ι) {E : ι → Divisor X} {F : ι → Divisor Y}
    (h : ∀ i, Transform a (E i) (F i)) :
    Transform a (∑ i ∈ s, E i) (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using trans_zero a hx
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem trans_correction {E : Fin r → Divisor X} {F : Fin r → Divisor Y}
    (b : Fin r → ℕ) (hb : ∀ i, 0 < b i) (hD : Transform a D M)
    (hE : ∀ i, Transform a (E i) (F i))
    (hL : Transform a (D - ∑ i, b i • E i) L)
    (d : ℕ) (Q : Divisor Y) :
    L-d • Q = M - ∑ i, (append b d i) • append F Q i := by
  have hA := trans_sub hD (trans_sum a hD.normal Finset.univ
    (E := fun i => b i • E i) (F := fun i => b i • F i) (fun i => (hE i).mul (hb i)))
  have he : L = M - ∑ i, b i • F i := by
    ext P
    obtain ⟨t,ht⟩ := frames_of_cartier hL.source (a.f P.val)
    obtain ⟨U,hu,_,hU⟩ := hL.frame ht
    obtain ⟨V,hv,_,hV⟩ := hA.frame ht
    rw [hU P hu,hV P hv]
  rw [he,Fin.sum_univ_castSucc]
  simp only [append_cast,append_last]
  abel
end BCHM.BB.Centres
end

/-! Data at an intermediate stage of the elimination of the base points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y W : Variety k} {H : Divisor X} {N m : ℕ} {d : ℝ}
  {s : Fin N → X.F} {F : Pencil H m d}

structure Stage (F : Pencil H m d) (s : Fin N → X.F) (Y : Variety k) where
  reg : IsRegular Y.S
  normal : IsNormal Y.S
  proj : IsHProjective Y.toSpec
  I : IntersectionForm Y 2
  a : Modification Y F.S
  j : F.V.S ⟶ Y.S
  base : j ≫ a.f = F.j
  domain : ∀ y, a.f y ∈ Set.range F.j → y ∈ Set.range j
  L : Divisor Y
  showMap : Display H s F.g j L
  D : Divisor Y
  split : ∃ A B i j, Pull (a.f ≫ F.a) i F.A A ∧
    Pull (a.f ≫ F.b) j F.B B ∧ D = A+B
  r : ℕ
  b : Fin r → ℕ
  positive : ∀ i, 0 < b i
  E : Fin r → Divisor Y
  cartier : ∀ i, Cartier (E i)
  correction : L = D - ∑ i, b i • E i
  orthogonal : ∀ i, I.pair D D (E i) = 0
  diagonal : ∀ i j, I.pair D (E i) (E j) = if i = j then -1 else 0
  near : Fin r → Finset (Fin r)
  later : ∀ i, ∀ j ∈ near i, i < j
  exc : Fin r → Curve Y
  closed : ∀ i, IsClosedImmersion (exc i).f
  rational : ∀ i, (exc i).Rational
  degreeOn : ∀ i, degree (exc i) L = (b i:ℝ) - ∑ j ∈ near i, (b j:ℝ)
  through : Fin m → Finset (Fin r)
  disjoint : ∀ i j, i ≠ j → Disjoint (through i) (through j)
  marks : Fin m → Curve Y
  embed : ∀ i, IsClosedImmersion ((marks i).f ≫ a.f)
  image : ∀ i y, F.a (a.f ((marks i).f y)) = (F.marks i).val
  initial : ∀ i, degree (marks i) D = sumDegree F.B
  hits : ∀ i j, degree (marks i) (E j) = if j ∈ through i then 1 else 0

structure Step (I : IntersectionForm Y 2) (x : Y.S) (hc : IsClosed ({x} : Set Y.S)) where
  W : Variety k
  reg : IsRegular W.S
  normal : IsNormal W.S
  proj : IsHProjective W.toSpec
  J : IntersectionForm W 2
  a : Modification W Y
  Q : Prime W
  hcQ : Cartier Q.divisor
  center : a.f Q.val = x
  frames : PointFrames a x Q.divisor
  off : IsIso (a.f ∣_ (⟨{x}ᶜ,hc.isOpen_compl⟩ : Y.S.Opens))
  other : ∀ P : Prime W, P ≠ Q → ∃ R : Prime Y, a.f P.val = R.val
  C : Curve W
  closed : IsClosedImmersion C.f
  rational : C.Rational
  constant : ∀ y, a.f (C.f y) = x
  degreeQ : degree C Q.divisor = -1
  pair : ∀ {D M A B S T}, Transform a D M → Transform a A B → Transform a S T →
    J.pair M B T = I.pair D A S
  orthogonal : ∀ {D M A B}, Transform a D M → Transform a A B → J.pair M B Q.divisor = 0
  square : ∀ M, J.pair M Q.divisor Q.divisor = -1

namespace Stage
variable (A : Stage F s Y)
include A

theorem hd : topologicalKrullDim Y.S = 2 := by simpa using A.I.dimension
theorem cartierD : Cartier A.D := by
  obtain ⟨U,V,i,j,hU,hV,e⟩ := A.split
  rw [e]
  exact cartier_add hU.target hV.target

theorem cartierL : Cartier A.L := A.showMap.mob.cartier

theorem nonneg [IsAlgClosed k] : 0 ≤ A.I.pair A.D A.L A.L := by
  exact A.showMap.mob.nonneg A.normal A.proj A.I A.D

theorem pairs (i : Fin A.r) : A.I.pair A.D A.L (A.E i) = A.b i := by
  have hd := realCartier A.cartierD
  have he (j) : RCartier (A.b j • A.E j) := realCartier
    (Comparison.cartierNat (A.cartier j) _)
  have hs := realSum Finset.univ _ he
  have hi := realCartier (A.cartier i)
  rw [A.correction,surfSub A.I hd hd hs hi,A.orthogonal,surfSum A.I hd _ _ he hi]
  have hterm (j) := surfNat A.I hd (realCartier (A.cartier j)) hi (A.b j)
  simp [hterm,A.diagonal]

theorem computes (i : Fin A.r) : degree (A.exc i) A.L =
    A.I.pair A.D A.L (A.E i - ∑ j ∈ A.near i, A.E j) := by
  have hd := realCartier A.cartierD
  have hl := realCartier A.cartierL
  have he (j) := realCartier (A.cartier j)
  rw [A.degreeOn,A.I.pair_comm,surfSub A.I hd (he i) (realSum (A.near i) A.E he) hl,
    surfSum A.I hd _ _ he hl]
  have h (j) : A.I.pair A.D (A.E j) A.L = A.b j :=
    (A.I.pair_comm _ _ _).trans (A.pairs j)
  simp only [h]
end Stage
end BCHM.BB.Centres
end

/-! Drop in the square, change of degree on transformed curves,
and preservation of the split class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k} {H : Divisor X}
  {N m : ℕ} {d : ℝ} {s : Fin N → X.F} {F : Pencil H m d}
  {I : IntersectionForm Y 2} {x : Y.S} {hc : IsClosed ({x} : Set Y.S)}

theorem pull_comp {a : Modification W Y} {f : Y.S ⟶ X.S}
    {i : X.F →ₐ[k] Y.F} {D : Divisor X} {L : Divisor Y} {M : Divisor W}
    (h : Pull f i D L) (h' : Transform a L M) :
    Pull (a.f ≫ f) ((fieldEquiv a).toAlgHom.comp i) D M :=
  ⟨compatComp h'.comp h.comp,h.normal,h.source,h'.target,
    fun y _ ht => h'.frame (h.frame (y := a.f y) ht)⟩

theorem Stage.transSplit (A : Stage F s Y) (a : Modification W Y)
    (a' : Modification W F.S) (he : a'.f = a.f ≫ A.a.f) :
    ∃ D, Transform a A.D D ∧
    ∃ U V i j, Pull (a'.f ≫ F.a) i F.A U ∧ Pull (a'.f ≫ F.b) j F.B V ∧ D = U+V := by
  obtain ⟨U,V,i,j,hU,hV,e⟩ := A.split
  obtain ⟨M,hM⟩ := transform a A.normal hU.target
  obtain ⟨L,hL⟩ := transform a A.normal hV.target
  rw [he,Category.assoc,Category.assoc,e]
  exact ⟨M+L,hM.add hL,M,L,_,_,pull_comp hU hM,pull_comp hV hL,rfl⟩

namespace Step
variable (P : Step I x hc)
include P

theorem decreases {D L : Divisor Y} {M T : Divisor P.W}
    (hM : Transform P.a D M) (hT : Transform P.a L T) (b : ℕ) :
    P.J.pair M (T-b • P.Q.divisor) (T-b • P.Q.divisor) =
      I.pair D L L - (b:ℝ)^2 := by
  have hm := realCartier hM.target
  have ht := realCartier hT.target
  have hq := realCartier P.hcQ
  have hb := realCartier (Comparison.cartierNat P.hcQ b)
  rw [surfSub P.J hm ht hb (realSub ht hb),P.J.pair_comm M T _,
    P.J.pair_comm M (b • P.Q.divisor) _,surfSub P.J hm ht hb ht,surfSub P.J hm ht hb hb,
    surfNat P.J hm hq ht,P.J.pair_comm M T (b • P.Q.divisor),surfNat P.J hm hq ht,
    surfNat P.J hm hq hb,P.J.pair_comm M P.Q.divisor (b • P.Q.divisor),
    surfNat P.J hm hq hq,P.square,P.J.pair_comm M P.Q.divisor T,P.orthogonal hM hT,
    P.pair hM hT hT]
  ring

theorem degree_sub {T : Divisor P.W} (hT : Cartier T) (C : Curve P.W) (b : ℕ) :
    degree C (T-b • P.Q.divisor) = degree C T - (b:ℝ) * degree C P.Q.divisor := by
  rw [sub_eq_add_neg,← Nat.cast_smul_eq_nsmul ℝ,← neg_smul,
    linearDegree P.normal _ _ _ _ (realCartier hT) (realCartier P.hcQ)]
  ring

omit [IsAlgClosed k] P in
theorem fixedRestriction {Y : Variety k} (g : Y.S ⟶ X.S)
    (h : ∀ x y, g x = g y) (hc : Cartier H) : RestrictsCartier g H 0 := by
  obtain ⟨V, a, hv, ha0, heq⟩ := hc (g (genericPoint Y.S))
  have hl (x : Y.S) : LocalEquation H (g x) a := by
    rw [h x (genericPoint Y.S)]
    exact ⟨V, hv, ha0, heq⟩
  exact ⟨hc, Comparison.cartierZero, a, 1, hl _, one_ne_zero, fun Q =>
    ⟨a, 1, hl _, ⟨1, by rw [map_one, div_self ha0], map_one (g.stalkMap _).hom⟩,
      one_ne_zero, by simp [ord]⟩⟩

omit P in
theorem fixedDegree {Y : Variety k} (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {g : Y.S ⟶ X.S} {L : Divisor Y} (hg : RestrictsCartier g H L)
    (C : Curve Y) (h : ∀ x y, g (C.f x) = g (C.f y)) : degree C L = 0 := by
  have hz := restrictCartierThrough hx hg (fixedRestriction (C.f ≫ g) h hg.1)
  simpa using (degreeRestriction C L (realCartier hg.2.1) hy).2 0
    ⟨1, fun _ => 1, fun _ => L, fun _ => 0, fun _ => hz, by simp, by simp⟩

theorem degree_new {L : Divisor Y} {T : Divisor P.W} (hT : Transform P.a L T) (b : ℕ) :
    degree P.C (T-b • P.Q.divisor) = b := by
  rw [P.degree_sub hT.target,P.degreeQ,fixedDegree hT.normal P.normal hT.restrict P.C
    (fun y z => (P.constant y).trans (P.constant z).symm)]
  ring

theorem degree_old {L : Divisor Y} {T : Divisor P.W} (hT : Transform P.a L T)
    (b : ℕ) (C : Curve Y) (hC : IsClosedImmersion C.f) (Z : Strict P.a C) :
    degree Z.curve (T-b • P.Q.divisor) = degree C L -
      (if x ∈ Set.range C.f then (b:ℝ) else 0) := by
  rw [P.degree_sub hT.target,Z.old hT.normal P.normal hT.restrict,
    Z.hit hC P.normal P.hcQ P.frames hc]
  split <;> simp

theorem lift (C : Curve Y) (hC : IsClosedImmersion C.f) : Nonempty (Strict P.a C) :=
  strictLift C hC P.proj _ (generic_avoids C hc) P.off

end Step
end BCHM.BB.Centres
end
