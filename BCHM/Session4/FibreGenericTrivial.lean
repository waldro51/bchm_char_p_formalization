module

public import BCHM.Session4.FibreAffine
public import BCHM.Session4.ExPullback
public import BCHM.Session4.StageDescend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Convert horizontal divisor equations into a nowhere vanishing
section of a power on the generic fibre, without assuming geometrically
reduced fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y : Variety k} {S T R : Scheme.{u}}
  {D : Divisor X} {L : Line X.S} {π : X.S ⟶ Y.S}

set_option backward.isDefEq.respectTransparency false in
theorem TrivialPower.fromPull {P : Line S} {g : T ⟶ S} {j : R ⟶ T}
    (h : TrivialPower (P.pull g) j) : TrivialPower P (j ≫ g) := by
  obtain ⟨n,s,hn,hu,hs⟩ := h
  refine ⟨n,s,hn,hu,fun i l y hi hl => ?_⟩
  have h := hs i l y hi hl
  erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply,
    Scheme.Hom.germ_stalkMap_apply g _ (j y)]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem trivialOfWeights (P : Line S) [IsIntegral S]
    (j : R ⟶ S) (V : S.Opens) (hj : ∀ x : R, j x ∈ V)
    (n : ℕ) (hn : 0 < n) (w : P.I → S.functionField)
    (hu : ∀ i, ∀ x ∈ (V ⊓ P.V i : S.Opens),
      ∃ a : S.presheaf.stalk x, IsUnit a ∧ algebraMap _ S.functionField a = w i)
    (hc : ∀ i l, ∀ [Nonempty ((P.V i ⊓ P.V l) : S.Opens)],
      w i = (S.germToFunctionField _ (P.u i l).val)^n * w l) :
    TrivialPower P j := by
  let U (i : P.I) := V ⊓ P.V i
  choose a ha using fun i => RationalFrames.sectionOfRegular (U i) (w i)
    (fun x hx => (hu i x hx).imp fun _ h => h.2)
  have hle (i : P.I) : j ⁻¹ᵁ P.V i ≤ j ⁻¹ᵁ U i := fun x hx => ⟨hj x,hx⟩
  let t (i : P.I) := R.presheaf.map (homOfLE (hle i)).op (j.app (U i) (a i))
  have he (i : P.I) (x : R) (hx : j x ∈ P.V i) :
      R.presheaf.germ (j ⁻¹ᵁ P.V i) x hx (t i) =
      j.stalkMap x (S.presheaf.germ (U i) (j x) ⟨hj x,hx⟩ (a i)) := by
    simp only [t,TopCat.Presheaf.germ_res_apply]
    exact (Scheme.Hom.germ_stalkMap_apply j _ x _ _).symm
  refine ⟨n,t,hn,fun i x hx => ?_,fun i l x hi hl => ?_⟩
  · obtain ⟨b,hb,hb'⟩ := hu i (j x) ⟨hj x,hx⟩
    have hd : S.presheaf.germ (U i) (j x) ⟨hj x,hx⟩ (a i) = b :=
      IsFractionRing.injective _ S.functionField ((ha i (j x) _).trans hb'.symm)
    rw [he,hd]
    exact hb.map (j.stalkMap x).hom
  · have : Nonempty ((P.V i ⊓ P.V l) : S.Opens) := ⟨⟨j x,hi,hl⟩⟩
    rw [he,he,← map_pow,← map_mul]
    apply congrArg (j.stalkMap x)
    apply IsFractionRing.injective _ S.functionField
    rw [map_mul,map_pow,ha,ha,S.algebraMap_germ_eq_germToFunctionField,hc i l]

theorem trivialPowerOfGenericTrivial (hx : IsNormal X.S)
    (hL : Presents L D) (ht : GenericTrivial π D) :
    TrivialPower L (π.fiberι (genericPoint Y.S)) := by
  obtain ⟨m,t,hm,ht,he⟩ := ht
  obtain ⟨f,hf,htr⟩ := hL
  obtain ⟨J,hJ,_⟩ := principalExists t ht
  let B := m • D - J
  let V : X.S.Opens := ⟨(support B)ᶜ,
    (isClosed_biUnion_finset (s := B.support) fun _ _ => isClosed_closure).isOpen_compl⟩
  have hv (x : π.fiber (genericPoint Y.S)) : π.fiberι _ x ∈ V := by
    intro h
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp h
    have hη : π (π.fiberι _ x) = genericPoint Y.S := by
      have h : π.fiberι _ x ∈ Set.range (π.fiberι (genericPoint Y.S)) := Set.mem_range_self x
      rw [π.range_fiberι] at h
      exact h
    have h := (specializes_iff_mem_closure.mpr hx).map π.continuous
    rw [hη] at h
    apply Finsupp.mem_support_iff.mp hP
    rw [show B = m • D - J from rfl,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,
      hJ.2,he P (h.antisymm (genericPoint_specializes _)).eq,sub_self]
  have := X.compact
  refine trivialOfWeights L _ V hv m hm (fun i => f i ^ m / t) ?_ ?_
  · intro i x h
    refine RationalFrames.unitGerm hx (div_ne_zero (pow_ne_zero _ (hf i).1) ht) x ?_
    intro y hy hc
    let P : Prime X := ⟨y,hc⟩
    have hp : B P = 0 := Finsupp.notMem_support_iff.mp fun hp =>
      h.1 (Set.mem_iUnion₂.mpr ⟨P,hp,specializes_iff_mem_closure.mp hy⟩)
    have he' : P.val ∈ L.V i := hy.mem_open (L.V i).isOpen h.2
    rw [show B = m • D - J from rfl,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,
      hJ.2,(hf i).2 P he',ord,ord] at hp
    rw [Scheme.ord_div _ (pow_ne_zero _ (hf i).1) ht,Scheme.ord_pow]
    exact_mod_cast hp
  · intro i l _
    rw [htr,div_pow]
    have h := (hf l).1
    field_simp

end BCHM.BPF
end
