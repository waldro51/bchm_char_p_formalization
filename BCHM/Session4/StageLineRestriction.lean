module

public import BCHM.Session4.PullLine
public import BCHM.Session4.Generation
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k}
    {L : Line X.S} {D : Divisor X} {G : Divisor Y} {g : Y.S ⟶ X.S} {π : X.S ⟶ U.S}

set_option backward.isDefEq.respectTransparency false in
/-- The frames of an arbitrary Cartier restriction agree with the pulled
transition units, including when the morphism is not dominant. -/
theorem Presents.restrict (hx : IsNormal X.S) (h : Presents L D)
    (hr : RestrictsCartier g D G) : Presents (L.pull g) G := by
  obtain ⟨f,hf,htr⟩ := h
  obtain ⟨_,_,t,s,ht,hs,hG⟩ := hr
  have hlocal (i : L.I) :
      ∃ b : Y.F, b ≠ 0 ∧ ((g ⁻¹ᵁ L.V i : Set Y.S).Nonempty → RestrictsFunction g (f i/t) b) := by
    by_cases hne : (g ⁻¹ᵁ L.V i : Set Y.S).Nonempty
    · obtain ⟨x,hx'⟩ := hne
      have hη : g (genericPoint Y.S) ∈ L.V i :=
        (genericPoint_specializes x).mem_open (g ⁻¹ᵁ L.V i).isOpen hx'
      obtain ⟨b,hb,hb₀⟩ := restrict_ratio hx ⟨L.V i,hη,hf i⟩ ht
      exact ⟨b,hb₀,fun _ => hb⟩
    exact ⟨1,one_ne_zero,fun h => (hne h).elim⟩
  choose b hb hb' using hlocal
  refine ⟨fun i => s*b i,fun i => ⟨mul_ne_zero hs (hb i),fun P hP => ?_⟩,fun i j hne => ?_⟩
  · obtain ⟨a,c,ha,hc,hc₀,he⟩ := hG P
    have ho := order_agreement hx P ha ⟨L.V i,hP,hf i⟩ (hf i).1 hc
      (hb' i ⟨P.val,hP⟩) (hb i)
    unfold ord at *
    rw [he,Scheme.ord_mul hs hc₀,Scheme.ord_mul hs (hb i),ho]
  · obtain ⟨x,hx'⟩ := Classical.choice hne
    have : Nonempty (L.V i ⊓ L.V j : X.S.Opens) := ⟨⟨g x,hx'⟩⟩
    have hxy : x ∈ g ⁻¹ᵁ (L.V i ⊓ L.V j) := hx'
    have : Nonempty (g ⁻¹ᵁ (L.V i ⊓ L.V j)) := ⟨⟨x,hxy⟩⟩
    let r := Y.S.germToFunctionField (g ⁻¹ᵁ (L.V i ⊓ L.V j)) (g.app _ (L.u i j).val)
    have hr' : RestrictsFunction g (f i / f j) r := by
      have h := restrict_germ g x (X.S.presheaf.germ _ (g x) hx' (L.u i j).val)
      rw [X.S.algebraMap_germ_eq_germToFunctionField hx',htr,
        Scheme.Hom.germ_stalkMap_apply,Y.S.algebraMap_germ_eq_germToFunctionField hxy] at h
      exact h
    have hprod := restrict_mul hr' (hb' j ⟨x,hx'.2⟩)
    rw [div_mul_div_cancel₀ (hf j).1] at hprod
    have he := restrict_unique (hb' i ⟨x,hx'.1⟩) hprod
    change r = (s * b i) / (s * b j)
    rw [he]
    field_simp [hs,hb j]

set_option backward.isDefEq.respectTransparency false in
theorem semiPullOfSemiample (hx : IsNormal X.S) (hL : Presents L D)
    (h : SemiampleQ π D) : SemiPull π L (𝟙 X.S) := by
  obtain ⟨f,hf,htr⟩ := hL
  obtain ⟨n,hn,hD,hgen⟩ := h
  refine ⟨n,hn,fun A => ?_⟩
  rw [Category.id_comp]
  intro x hxA
  obtain ⟨t,ht,ht₀,V,hxV,hV⟩ := hgen A x hxA
  let O := π ⁻¹ᵁ A.1
  let B (i : L.I) := O ⊓ (𝟙 X.S) ⁻¹ᵁ L.V i
  have hord (i : L.I) (P : Prime X) (hP : P.val ∈ B i) :
      (ord P (t * f i ^ n) : ℝ) = (ord P t : ℝ) + (n • D) P := by
    have he := (hf i).2 P hP.2
    unfold ord at *
    rw [Scheme.ord_mul ht₀ (pow_ne_zero n (hf i).1),Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,← he,Finsupp.smul_apply,nsmul_eq_mul]
  have hex (i : L.I) : ∃ a : Γ(X.S,B i),
      ∀ y (hy : y ∈ B i), algebraMap (X.S.presheaf.stalk y) X.S.functionField
        (X.S.presheaf.germ _ y hy a) = t * f i ^ n := by
    by_cases he : Nonempty (B i)
    · obtain ⟨a,ha,_⟩ := regularInCodimensionOne hx (B i) (t * f i ^ n) (fun P hP => by
        have htest := (unroundedSectionTest (n • D) O 1 t ht₀).mp ht P hP.1
        have hnon : (0 : ℝ) ≤ (ord P (t * f i ^ n) : ℝ) := by
          rw [hord i P hP]
          simpa only [Nat.cast_one,one_mul] using htest
        exact_mod_cast hnon)
      exact ⟨a,fun y hy => (X.S.algebraMap_germ_eq_germToFunctionField hy _).trans ha⟩
    exact ⟨0,fun y hy => (he ⟨⟨y,hy⟩⟩).elim⟩
  choose a ha using hex
  have hxL : x ∈ iSup L.V := by rw [L.cover]; trivial
  obtain ⟨i,hxi⟩ := Opens.mem_iSup.mp hxL
  refine ⟨a,?_,i,⟨hxA,hxi⟩,?_⟩
  · intro j l y hy hj hl
    have : Nonempty (L.V j ⊓ L.V l : X.S.Opens) := ⟨⟨y,hj,hl⟩⟩
    rw [Scheme.Hom.stalkMap_id]
    apply FaithfulSMul.algebraMap_injective _ X.S.functionField
    change algebraMap (X.S.presheaf.stalk y) X.S.functionField
      (X.S.presheaf.germ (B j) y ⟨hy,hj⟩ (a j)) =
      algebraMap (X.S.presheaf.stalk y) X.S.functionField
        ((X.S.presheaf.germ (L.V j ⊓ L.V l) y ⟨hj,hl⟩ (L.u j l).val)^n *
          X.S.presheaf.germ (B l) y ⟨hy,hl⟩ (a l))
    rw [map_mul,map_pow,ha,ha,X.S.algebraMap_germ_eq_germToFunctionField,htr]
    rw [div_pow]
    field_simp [(hf l).1]
  · have hmem : x ∈ V ⊓ B i := ⟨hxV,hxA,hxi⟩
    obtain ⟨u,hu,he⟩ := germ_unit_of_order_zero hx hmem (t * f i ^ n)
      (mul_ne_zero ht₀ (pow_ne_zero n (hf i).1)) (fun P hP => by
        have hzero := hV P hP.1
        have hz : (ord P (t * f i ^ n) : ℝ) = 0 := by
          rw [hord i P hP.2]
          simpa only [Nat.cast_one,one_mul] using hzero
        exact_mod_cast hz)
    have he' := (FaithfulSMul.algebraMap_injective _ X.S.functionField)
      ((ha i x ⟨hxA,hxi⟩).trans he.symm)
    rwa [he']

end BCHM.BPF
end
