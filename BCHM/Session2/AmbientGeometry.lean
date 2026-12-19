module

public import BCHM.Session2.AmbientPrime
public import BCHM.Session2.AmbientSmall
public import BCHM.Session2.AmbientBaseChange
import BCHM.Session2.PrimeHeight
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.ChartBase
import BCHM.Session2.ChartOpen
import BCHM.Session3.GStepsSupport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A single ambient model for a fixed moving system. Every exceptional
contribution on the strict transform lies over the prescribed bad locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ} {A : Setup k n}

theorem ontoIso (g : Y.S ⟶ W.S) (y : Y.S) (h : IsoAt g (g y)) :
    Function.Surjective (g.stalkMap y) := by
  obtain ⟨U,hu,hi⟩ := h
  let t : g ⁻¹ᵁ U := ⟨y,hu⟩
  have : IsIso (g.stalkMap y) :=
    (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
      (morphismRestrictStalkMap g U t)).mp (((isIso_iff_isIso_stalkMap _).mp hi).2 t)
  exact (ConcreteCategory.bijective_of_isIso _).2

structure Input (A : Setup k n) (X : Variety k) where
  r : Modification X A.S
  normal : IsNormal X.S
  B : Divisor X
  cartier : Cartier B
  eff : 0 ≤ B
  K : Frame X n
  push : PushesTo r K.K A.R.K
  good : ∀ x : X.S, x ∉ support B →
    IsoAt r.f (r.f x) ∧ SNCAt A.L.divisor (A.ν.ι (r.f x)) ∧
      IsoAt A.smallMap.f (A.smallMap.f (A.ν.ι (r.f x))) ∧ A.ν.ι (r.f x) ∉ support A.P

structure Model (V : Input A X) (l : ℕ) where
  Y : Variety k
  Z : Variety k
  normal : IsNormal Y.S
  g : Modification Y A.X
  L : Prime Y
  ν : Normalization L Z
  closed : IsClosedImmersion ν.ι
  h : Modification Z X
  a : Modification Z A.S
  eq : g.f L.val = A.L.val ∧ ν.ι ≫ g.f = a.f ≫ A.ν.ι ∧ a.f = h.f ≫ V.r.f
  K : Frame Y (n+1)
  R : Frame Z n
  residue : Residue ν K R ∧ PushesTo h R.K V.K.K
  push : PushesTo g K.K A.K.K
  snc : ∀ z : Z.S, SNCAt L.divisor (ν.ι z)
  B : Divisor Z
  bad : PullsTo h V.B B ∧ Cartier B ∧ 0 ≤ B
  off : ∀ Q : Prime Z, B Q = 0 → Order.coheight (h.f Q.val) = 1
  E : Divisor Y
  exceptional : Cartier E ∧ 0 ≤ E ∧ Ample g.f (-E) ∧ ∀ P, E P ≠ 0 ↔ Exceptional g P
  T : Divisor Z
  resE : Restriction ν.ι E T
  offE : ∀ Q : Prime Z, B Q = 0 → T Q = 0
  H : Divisor Y
  moving : Cartier H ∧ Nef (g.f ≫ A.smallMap.f) H ∧ PushesTo g H (l • A.P)
  N : Divisor Z
  resH : Restriction ν.ι H N
  sections : ∀ f ∈ Image A.ν (l • A.P), a.pull f ∈ Sections N

theorem Input.onto (V : Input A X) (x : X.S) (hx : x ∉ support V.B) :
    Function.Surjective ((V.r.f ≫ A.ν.ι ≫ A.smallMap.f).stalkMap x) := by
  obtain ⟨hr,hs,hi,_⟩ := V.good x hx
  rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_comp]
  exact (ontoIso _ _ hr).comp ((Cuts.ontoSnc A.ν _ (by simp [Prime.divisor]) hs).comp
    (ontoIso _ _ hi))

theorem outsideException (g : Modification Y W) {E : Divisor Y}
    (hs : ∀ Q, E Q ≠ 0 ↔ Exceptional g Q) (y : Y.S) (hi : IsoAt g.f (g.f y)) :
    y ∉ support E := by
  obtain ⟨U,hu,hi⟩ := hi
  intro h
  obtain ⟨Q,hQ,hQ'⟩ := Set.mem_iUnion₂.mp h
  have hm := ((specializes_iff_mem_closure.mpr hQ').map g.f.continuous).mem_open U.isOpen hu
  exact (hs Q).mp (Finsupp.mem_support_iff.mp hQ)
    ((Refinement.localHeight hi Q.val hm).trans Q.property)

set_option maxHeartbeats 1600000 in
theorem model [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (V : Input A X) (l : ℕ) :
    Nonempty (Model V l) := by
  have := A.affine
  have := A.ν.finite
  let f := A.ν.ι ≫ A.smallMap.f
  let π := V.r.f ≫ f
  have hpπ : ProjectiveOver π :=
    ⟨IsProjectiveMorphism.comp V.r.projective.1 (IsProjectiveMorphism.comp
      (finiteProjective (X := A.X) _) A.smallMap.projective.1),
      by simp only [π,f,Category.assoc,A.smallMap.projective.2,A.ν.overK,V.r.projective.2]⟩
  obtain ⟨r,⟨F⟩⟩ := cover V.normal π hpπ
  have hil : IntegralDiv (l • A.P) := by
    intro Q
    obtain ⟨m,hm⟩ := A.integral Q
    exact ⟨l*m,by simp [hm,nsmul_eq_mul]⟩
  obtain ⟨I,hoff,hfree⟩ := freeOnSmall A.smallMap A.normalW A.normalX _ hil
  let J := (F.ideal π).comap A.smallMap.f
  have hJ (x : X.S) (hx : x ∉ support V.B) : A.ν.ι (V.r.f x) ∉ J.support := by
    unfold J
    rw [Scheme.IdealSheafData.support_comap]
    exact F.outside π x (V.onto x hx)
  have hI (x : X.S) (hx : x ∉ support V.B) : A.ν.ι (V.r.f x) ∉ I.support := by
    obtain ⟨_,_,hi,hp⟩ := V.good x hx
    refine hoff _ hi ?_
    intro h
    obtain ⟨Q,hQ,hQ'⟩ := Set.mem_iUnion₂.mp h
    exact hp (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr fun e =>
      Finsupp.mem_support_iff.mp hQ (by simp [e]),hQ'⟩)
  have hη : A.ν.ι (V.r.f (genericPoint X.S)) = A.L.val := by
    rw [Refinement.generic,A.ν.generic]
  have hgen := Session3.genericOutside V.B
  obtain ⟨U⟩ := resolve hp A.normalX A.L I J (hη ▸ hI _ hgen) (hη ▸ hJ _ hgen)
  obtain ⟨P,Z,ν,a,hP,hi,ha,hs⟩ := U.prime A.normalX A.ν
  obtain ⟨h,hh⟩ := dominate F V.r a f (V.onto _ hgen) ν.ι (U.g.f ≫ A.smallMap.f)
    (by rw [← Category.assoc,ha,Category.assoc]) ν.normal (by
      rw [Scheme.IdealSheafData.comap_comp]; exact U.right)
  obtain ⟨K,R,hK,hR,hr⟩ := liftFrames A.ν A.normalX A.K A.R A.adj.1 U.g U.normal hP ν a ha
  have hhR : PushesTo h R.K V.K.K := by
    obtain ⟨L,⟨hl,hL⟩,_⟩ := canonicalLift h V.normal ν.normal V.K.K
      ⟨_,V.K.dim,V.K.ω,V.K.nz,V.K.coeff⟩
    have heq := (canonicalLift a A.ν.normal ν.normal A.R.K
      ⟨_,A.R.dim,A.R.ω,A.R.nz,A.R.coeff⟩).unique
      (show IsCanonical R.K ∧ PushesTo a R.K A.R.K from ⟨⟨_,R.dim,R.ω,R.nz,R.coeff⟩,hR⟩)
      ⟨hl,PushesTo.compose hh A.ν.normal V.normal V.push hL⟩
    rwa [heq]
  obtain ⟨B,hB,hc⟩ := V.cartier.pull V.normal h
  have hb : 0 ≤ B := fun Q => (hB Q).nonneg V.normal V.eff
  have hsB := Graphs.pull_support_eq V.normal ν.normal
    ⟨1,one_pos,by simpa using V.cartier⟩ V.eff hB
  have hEP : U.E P = 0 := Classical.byContradiction fun hn =>
    (U.exc P).mp hn (by rw [hP,A.L.property])
  obtain ⟨T,hT,_,_⟩ := restrictionExists U.normal ν ⟨1,one_pos,by simpa using U.cartier⟩ hEP
  have hgood (Q : Prime Z) (hq : B Q = 0) :
      Order.coheight (h.f Q.val) = 1 ∧ T Q = 0 := by
    have hq' : h.f Q.val ∉ support V.B := by
      have h' := Refinement.primeOutside hq
      rw [hsB] at h'
      exact h'
    obtain ⟨hi',hs',_⟩ := V.good _ hq'
    have he : U.g.f (ν.ι Q.val) = A.ν.ι (V.r.f (h.f Q.val)) := by
      rw [← Scheme.Hom.comp_apply,ha,← hh];rfl
    have hm : A.ν.ι (V.r.f (h.f Q.val)) ∈ A.L.locus := by
      rw [Prime.locus,← A.ν.generic]
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes _).map A.ν.ι.continuous)
    have hu : IsoAt U.g.f (U.g.f (ν.ι Q.val)) :=
      he.symm ▸ U.iso _ hm hs' (hI _ hq') (hJ _ hq')
    refine ⟨?_,restrictOff ν U.normal Q hT (outsideException _ U.exc _ hu)⟩
    obtain ⟨W,hw,hiW⟩ := hu
    have hd := (Refinement.localHeight hiW _ hw).trans
      (Adjunction.codimensionOfPrime ν K R Q).1
    rw [he] at hd
    obtain ⟨W',hw',hiW'⟩ := hi'
    exact (Refinement.localHeight hiW' _ hw').symm.trans (FloorInput.primeUnder A.ν.ι
      A.ν.finite (by rw [A.ν.generic];exact A.L.property) _ hd)
  obtain ⟨H,hcH,hn,hpH,hsec⟩ := hfree U.g U.normal U.left A.small
  have hHP : H P = 0 := by rw [hpH _ _ hP];simp [A.Pavoids]
  obtain ⟨N,hN,_,_⟩ := restrictionExists U.normal ν ⟨1,one_pos,by simpa using hcH⟩ hHP
  refine ⟨⟨U.Y,Z,U.normal,U.g,P,ν,hi,h,a,⟨hP,ha,hh.symm⟩,K,R,⟨hr,hhR⟩,hK,
    fun z => hs _,B,⟨hB,hc,hb⟩,fun Q hq => (hgood Q hq).1,U.E,
    ⟨U.cartier,U.eff,U.ample,U.exc⟩,T,hT,fun Q hq => (hgood Q hq).2,H,⟨hcH,hn,hpH⟩,N,hN,?_⟩⟩
  rintro s ⟨t,ht,hr⟩ z
  by_cases hz : a.pull s = 0
  · exact .inl hz
  exact .inr fun Q _ => restrictionOrder U.normal ν.ι Q _ hz (hsec t ht _)
    (Adjunction.restrictionSquare a U.g ha hr) hN

end BCHM.Comparison.Ambient
end
