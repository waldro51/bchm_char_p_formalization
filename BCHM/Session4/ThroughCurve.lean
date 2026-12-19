module

public import BCHM.Session4.SelectCut
public import BCHM.Session4.SliceModel
public import BCHM.Session4.SurfaceInduction
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open BB
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {H : Divisor X}

/-- A prime divisor in a multiple of a system of affine charts with a
prescribed base locus of dimension at most one. -/
theorem primeThroughClosed (hx : IsNormal X.S) (hd : 3 ≤ topologicalKrullDim X.S)
    (ha : AffineSystem H) (Z : Set X.S) (hz : IsClosed Z) (hz' : topologicalKrullDim Z ≤ 1) :
    ∃ (P : Prime X) (n : ℕ), 0 < n ∧ LinEq P.divisor (n • H) ∧ Z ⊆ P.locus := by
  have := finiteTypeStructure X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨V,hv,hreg⟩ := Applications.regularLocus X
  have hη : genericPoint X.S ∉ Z := by
    intro h
    have he : Set.univ ⊆ Z := by
      intro y _
      exact (genericPoint_specializes y).mem_closed hz h
    have hu := Set.eq_univ_of_univ_subset he
    rw [hu,(Homeomorph.Set.univ X.S).isHomeomorph.topologicalKrullDim_eq] at hz'
    exact (by norm_num : ¬ (3 : WithBot ℕ∞) ≤ 1) (hd.trans hz')
  let O : X.S.Opens := ⟨Zᶜ,hz.isOpen_compl⟩
  obtain ⟨x,⟨hxV,hxO⟩,hc⟩ := nonempty_inter_closedPoints
    (Z := (V : Set X.S) ∩ (O : Set X.S)) ⟨genericPoint X.S,hv,hη⟩
      (V.isOpen.inter O.isOpen).isLocallyClosed
  obtain ⟨d,s,U,hd',hxU,hu,hs⟩ := chartBasis hx ha O x hxO
  let x' : U := ⟨x,hxU⟩
  have : Nonempty U := ⟨x'⟩
  let R := Γ(X.S,U)
  let m := (hs.2.2.1.primeIdealOf x').asIdeal
  let ε := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let α := X.toSpec.appLE ⊤ U (by simp)
  letI : Algebra k R := (α.hom.comp ε.hom).toAlgebra
  have hsc (c : k) : X.S.germToFunctionField U (algebraMap k R c) = algebraMap k X.F c :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have he : ε.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso ε).2
  have : Algebra.FiniteType k R :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hs.2.2.1 _).comp he
  have hm : m.IsMaximal := hs.2.2.1.primeIdealOf_isMaximal_of_isClosed x' hc
  have hdim : 3 ≤ ringKrullDim R := by
    let A := X.S.presheaf.stalk x
    letI : Algebra R A := X.S.presheaf.algebra_section_stalk x'
    have : IsLocalization.AtPrime A m := hs.2.2.1.isLocalization_stalk x'
    rw [(Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k R).1 m,
      ← IsLocalization.AtPrime.ringKrullDim_eq_height m A,ringKrullDim_stalk_eq_coheight]
    rwa [dimensionAt X x,hc.closure_eq,topologicalKrullDim_eq_zero_of_subsingleton,zero_add] at hd
  have havoid (P : Prime X) : P.val ∉ Z ∧ P.val ≠ x := by
    constructor
    · intro hp
      have hle := (topologicalKrullDim_le_of_subset
        (closure_minimal (Set.singleton_subset_iff.mpr hp) hz)).trans hz'
      rw [dimensionAt X P.val,P.property,WithBot.coe_one] at hd
      exact (by norm_num : ¬ (3 : WithBot ℕ∞) ≤ 1 + 1) (hd.trans (add_le_add_left hle 1))
    intro hp
    rw [dimensionAt X P.val,P.property,hp,hc.closure_eq,topologicalKrullDim_eq_zero_of_subsingleton,
      WithBot.coe_one,zero_add] at hd
    exact (by norm_num : ¬ (3 : WithBot ℕ∞) ≤ 1) hd
  obtain ⟨S,e,a,b,r,hS,hSm,heS,haS,hbS,hr,her,hr₂,hh⟩ :=
    affineBertiniSystemAtMaximal (k := k) hdim m hm
  obtain ⟨n,T,hn,hT,hST,hTm,hsec,hgen⟩ :=
    extendSystem hx (ha.power hd') hs x' hc Z hz (fun _ hy => hu hy) S hS hSm
  obtain ⟨P,hP,hZ⟩ := selectCut hx (((ha.power hd').power hn).1) (hs.power hn) x' hc
    ((hreg x).mp hxV) Z havoid hsc T hT (hTm.trans hSm) hh (hST heS) (hST haS) (hST hbS)
    r hr her hr₂ hsec hgen
  exact ⟨P,n*d,Nat.mul_pos hn hd',by rwa [mul_smul],hZ⟩

theorem primeThroughCurve (X : Variety k) (hx : IsNormal X.S) (_hp : IsHProjective X.toSpec)
    (hd : 3 ≤ topologicalKrullDim X.S) (H : Divisor X) (hh : Cartier H) (ha : AbsAmple H)
    (C : Curve X) :
    ∃ (P : Prime X) (n : ℕ), 0 < n ∧ LinEq P.divisor (n • H) ∧ Set.range C.f ⊆ P.locus := by
  obtain ⟨U,π,hu,_,hA⟩ := ha
  obtain ⟨m,hm,hm'⟩ := Session5.ampleMultiple (Session5.ratOfQC
    (D := H) ⟨1,one_pos,by rwa [one_smul]⟩) hA
  obtain ⟨d,hd',ha'⟩ := affinePower hu hm'
  obtain ⟨P,n,hn,hP,hZ⟩ := primeThroughClosed hx hd ha' _ isClosed_closure (Slice.curveDim C).le
  refine ⟨P,n*(d*m),Nat.mul_pos hn (Nat.mul_pos hd' hm),by rwa [mul_smul,mul_smul],?_⟩
  rintro _ ⟨x,rfl⟩
  exact hZ (specializes_iff_mem_closure.mp ((genericPoint_specializes x).map C.f.continuous))

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Applications
variable {k : Type u} [Field k] {X : Variety k}
-- @proof stacks:0G4F | 11391 | research
/-- A general successive complete intersection of sufficiently high multiples
of a very ample class through a prescribed integral curve has a smooth
projective surface model containing a lift of the curve. Its intersection
pairing is the ambient polarized pairing times a positive integer. -/
theorem surfaceThroughCurve [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hpr : IsHProjective X.toSpec)
    {n : ℕ} (I : IntersectionForm X (n+2)) (H : Divisor X) (hh : Cartier H)
    (ha : AbsAmple H) (C : Curve X) :
    ∃ (Y : Variety k) (g : Y.S ⟶ X.S) (J : IntersectionForm Y 2)
      (m : ℕ) (R : Curve Y),
      IsNormal Y.S ∧ (∀ y, IsRegularLocalRing (Y.S.presheaf.stalk y)) ∧
      IsHProjective Y.toSpec ∧ ProjectiveOver g ∧ Set.range (R.f ≫ g) = Set.range C.f ∧
      0 < m ∧ ∀ A B D E, Restricts g A D → Restricts g B E →
        J.value (Fin.cons D (fun _ => E)) = m * I.pair H A B := by
  exact bySuccessiveCuts hp Session4.primeThroughCurve hx hpr I H hh ha C
end BCHM.Applications
end
