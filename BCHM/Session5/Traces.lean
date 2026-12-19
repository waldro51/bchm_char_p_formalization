module

public import BCHM.Quotient
public import BCHM.LimitSteps
public import BCHM.Session5.MovCompare
public import BCHM.Session5.MovDegrees
import BCHM.Session5.FiniteNull
import BCHM.Session5.MovNef
import BCHM.Session5.TrivialImage
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.DilutionRegular
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! The movable traces on every regular refinement of the null quotient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

private theorem mixedNull [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {D : Divisor X} (hd : AbsTrivial D) {n : ℕ} (I : IntersectionForm X (n+1))
    (A : Fin n → Divisor X) (ha : ∀ i, AbsNef (A i)) :
    I.value (Fin.cons D A) = 0 := by
  have hD : AbsNef D := ⟨hd.1,fun C => (hd.2 C).ge⟩
  have hN : AbsNef (-D) := by
    rw [← neg_one_smul ℝ D]
    refine ⟨Session1.realSmul hd.1 _,fun C => ?_⟩
    rw [Session1.degree_smul hx C hd.1,hd.2,mul_zero]
  have hm := mixedNef hx hp I (Fin.cons D A) (by simp [Fin.forall_fin_succ,hD,ha])
  have hn := mixedNef hx hp I (Fin.cons (-D) A) (by simp [Fin.forall_fin_succ,hN,ha])
  have hA (i) := (ha i).1
  have hB : ∀ i, RCartier ((Fin.cons D A : Fin (n+1) → Divisor X) i) := by
    simp [Fin.forall_fin_succ,hA,hd.1]
  have he := I.linear _ 0 D D (-1) hB hd.1 hd.1
  have he' := I.linear _ 0 D (-D) 1 hB hd.1 hN.1
  simp only [Fin.update_cons_zero,neg_one_smul,one_smul,neg_one_mul,one_mul] at he he'
  linarith

theorem fibreRestriction (hx : IsNormal X.S) (e : W.S ⟶ X.S)
    {D : Divisor X} (hd : RCartier D) :
    ∃ L, Restricts e D L ∧ RCartier L := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  choose B hB using fun i => Session1.restrictCartier_exists hx e (hA i)
  exact ⟨_,⟨n,c,A,B,hB,rfl,rfl⟩,n,c,B,fun i => (hB i).2.1,rfl⟩

-- @proof nv:spread | 12143 | research
/-- Numerical triviality on every very general closed fibre spreads to
numerical triviality over a dense open of the base. -/
theorem spreadNumerical [IsAlgClosed k] [Uncountable k] (hf : ProjectiveOver π)
    (hs : Function.Surjective π) (hx : IsNormal X.S)
    (D : Divisor X) (hd : RCartier D)
    (h : VeryGeneral U fun u => ∀ C : Curve X, C.Vertical π →
      π (C.f (genericPoint C.T.S)) = u → ZeroOn D C) : TrivialOnOpen π D := by
  obtain ⟨Y,f,g,hf',hg,hfin,rfl⟩ := Applications.projectiveStein π hf hx
  have hs' : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨f x,hx⟩
  apply finiteNull hg hs' (topologicalKrullDim_le_of_isIntegralHom g)
  obtain ⟨H,hH,_⟩ := Session1.effectiveAmple hx hf'.1
  have ha := Session1.ampleOfCartier hH
  apply spreadIndexTests hf'.1 hf'.2.2.1 hx D H hd ha
  obtain ⟨O,ho,_,hi⟩ := Applications.spreadIrreducible f hf' hx
  have ho' : VeryGeneral Y fun y => IsClosed ({y} : Set Y.S) ∧ y ∈ O :=
    ⟨fun _ => (O : Set Y.S)ᶜ,fun _ => ⟨O.isOpen.isClosed_compl,
      fun e => e.ge (Set.mem_univ _) ho⟩,fun _ hc hy => ⟨hc,not_not.mp (hy 0)⟩⟩
  apply VeryGeneral.imp (VeryGeneral.inter ho' (VeryGeneral.pull h g hg.2 hs'.denseRange))
  rintro y ⟨⟨hy,hy'⟩,h0⟩
  obtain ⟨F⟩ := NR.normalizedFibreOfIrreducible f hf'.1 y hy (irreducibleOverOpen f O hi y hy')
  let e := F.a.f ≫ F.i
  have hk : e ≫ X.toSpec = F.F.toSpec := by
    unfold e
    rw [Category.assoc,F.overK,F.a.projective.2]
  obtain ⟨A,hA,hA'⟩ := fibreRestriction hx e (Session1.ampleReal ha)
  obtain ⟨B,hB,hB'⟩ := fibreRestriction hx e hd
  have hfib (C : Curve F.F) (E : Curve X) (he : Set.range E.f = Set.range (C.f ≫ e))
      (x : E.T.S) : f (E.f x) = y := by
    obtain ⟨t,ht⟩ := he.le (Set.mem_range_self x)
    exact (NR.normalizedFibreRange F).le ⟨C.f t,ht⟩
  have hn : AbsNef A := by
    refine ⟨hA',fun C => ?_⟩
    rcases restrictDegree hx F.normal e hk hA C with hC | ⟨E,he,hC⟩
    · exact hC.ge
    rw [hC]
    exact (amplePositiveDegree hx E ha
      (fun x z => (hfib C E he x).trans (hfib C E he z).symm)).le
  have ht : AbsTrivial B := by
    refine ⟨hB',fun C => ?_⟩
    rcases restrictDegree hx F.normal e hk hB C with hC | ⟨E,he,hC⟩
    · exact hC
    rw [hC]
    exact zeroOnDegree hx E (h0 E
      (fun x z => congrArg g ((hfib C E he x).trans (hfib C E he z).symm))
      (congrArg g (hfib C E he _)))
  have hn' : AbsNef B := ⟨ht.1,fun C => (ht.2 C).ge⟩
  refine ⟨F,A,B,hA,hB,fun _ I => mixedNull F.normal F.proper ht I _ (fun _ => hn),?_⟩
  intro n I
  exact mixedNull F.normal F.proper ht I (Fin.cons B (fun _ => A))
    (by simp [Fin.forall_fin_succ,hn,hn'])

theorem trivialLimit [IsAlgClosed k] [Uncountable k] (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P)
    (Q : MapGraph π) (hq : NullQuotient S.total Q) (a : Modification W X)
    (g : W.S ⟶ Q.Y.S) (hr : Regular W) (hg : Resolves Q a g) (L : LimitingPart S a) :
    g ≫ Q.ρ = a.f ≫ π ∧ TrivialOnOpen g (L.D - L.limit) := by
  have hv := zeroOnGeneralFibre hπ P S Q hq a g hr hg L
  obtain ⟨R,b,c,he,hg⟩ := hg
  have : Surjective b.f := ⟨Resolution.surjective b⟩
  have hK : g ≫ Q.Y.toSpec = W.toSpec := by
    apply ext_of_isDominant b.f
    rw [← Category.assoc,hg,Category.assoc,hq.1.1.2,c.projective.2,b.projective.2]
  have := U.quasiProjective.isSeparated
  have hcomp : g ≫ Q.ρ = a.f ≫ π := by
    have hbase : (g ≫ Q.ρ) ≫ U.toSpec = (a.f ≫ π) ≫ U.toSpec := by
      rw [Category.assoc,Category.assoc,Q.projective.2,hK,P.projective.2,a.projective.2]
    apply ext_of_isDominant_of_isSeparated U.toSpec hbase b.f
    rw [← Category.assoc,hg,Category.assoc,Q.compatible,← Category.assoc,
      ← he,Category.assoc]
  have := Q.projective.1.isSeparated
  have hproj : ProjectiveOver g :=
    ⟨IsProjectiveMorphism.of_comp g Q.ρ
      (by rw [hcomp]; exact IsProjectiveMorphism.comp a.projective.1 P.projective.1),hK⟩
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨w,rfl⟩ := hq.1.2.2.1 y
    obtain ⟨t,rfl⟩ := Resolution.surjective c w
    exact ⟨b.f t,congrArg (fun l : R.S ⟶ Q.Y.S => l t) hg⟩
  have hn := normalOfRegular hr
  exact ⟨hcomp,spreadNumerical hproj hsur hn _ (Dilution.realCartierOnRegular hn hr _) hv⟩

-- @proof nv:traces | 11791 | research
/-- On every fixed regular model the traces of the fixed errors form an
increasing effective sequence on a finite set of primes. Horizontal components
have finite limits. For a model resolving the null quotient the residual
movable class is numerically trivial over an open of the quotient. -/
theorem limitingTraces [IsAlgClosed k] [Uncountable k] (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P)
    (Q : MapGraph π) (hq : NullQuotient S.total Q) (a : Modification W X)
    (g : W.S ⟶ Q.Y.S) (hr : Regular W) (hg : Resolves Q a g) :
    ∃ L : LimitingPart S a, TrivialOnOpen g (L.D - L.limit) := by
  obtain ⟨T⟩ := fixedTraces P S a hr
  obtain ⟨L⟩ := (boundedHorizontal hπ P S a hr T).2
  exact ⟨L,(trivialLimit hπ P S Q hq a g hr hg L).2⟩

end BCHM.NV
end
