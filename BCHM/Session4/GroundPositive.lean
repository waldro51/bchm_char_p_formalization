module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.GroundPair
public import BCHM.Session4.GroundSections
public import BCHM.Session5.Ample
public import BCHM.Numerical
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Ground
open NV.ScalarExtension Session1 BPF
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X U : Variety k} {Y V : Variety Ω} (C : Change X Y)
  {π : X.S ⟶ U.S} {q : Y.S ⟶ V.S} {j : V.S ⟶ U.S} {A D : Divisor X}

theorem ample (he : C.f ≫ π = q ≫ j) (ha : Ample π A) : Ample q (C.pull A) := by
  have := C.surj
  have := C.flat
  have : IsAffineHom C.f := MorphismProperty.of_isPullback C.square.flip inferInstance
  obtain ⟨r,c,M,hM,rfl⟩ := ha
  exact ⟨r,c,fun i => C.pull (M i),fun i => ⟨(hM i).1,
    amplePull C.sourceNormal C.normal C.generic C.divisors (C.frames _) C.unramified he
      (hM i).2⟩,by simp⟩

/-- A curve of negative degree upstairs would have negative degree against
a sufficiently large multiple of the nef divisor plus the ample margin. -/
theorem nef (hπ : ProjectiveOver π) (hq : ProjectiveOver q)
    (he : C.f ≫ π = q ≫ j) (ha : Ample π A) (hn : Nef π D) : Nef q (C.pull D) := by
  apply (nefCurveCriterion _ hq C.normal _ (C.real hn.1)).mpr
  intro R hr
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt (degree R (C.pull A) / -degree R (C.pull D))
  have hh : RCartier ((m:ℝ) • D) := realSmul hn.1 _
  have hmul : Nef π ((m:ℝ) • D) := by
    refine (nefCurveCriterion _ hπ C.sourceNormal _ hh).mpr fun T ht => ?_
    rw [degree_smul C.sourceNormal T hn.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ hπ C.sourceNormal _ hn.1).mp hn T ht)
  have haa := ample C he (ampleAddNef _ hπ C.sourceNormal _ _ ha hmul)
  rw [map_add,map_smul] at haa
  have hn' := Session5.nefOfAmple haa
  have hd := (nefCurveCriterion _ hq C.normal _ hn'.1).mp hn' R hr
  rw [linearDegree C.normal R _ _ _ (C.real (ampleReal ha)) (C.real hn.1)] at hd
  rw [div_lt_iff₀ (neg_pos.mpr h)] at hm
  linarith

variable {p : ℕ} [InductionBound.{u} p] [CharP k p] {K B L : Divisor X}

/-- Change the field only after reaching a surjective contraction with
ample margin. This avoids needing descent of rational factoriality. -/
theorem reducedBounded (hp : p.Prime) (hd : InScope p X) (h : ReducedSetting π K B L)
    (solve : ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Uncountable Ω] [CharP Ω p]
      {Y V : Variety Ω} {q : Y.S ⟶ V.S} {M G D : Divisor Y},
      InScope p Y → topologicalKrullDim Y.S ≤ topologicalKrullDim X.S →
      ProjectiveOver q → Function.Surjective q →
      topologicalKrullDim V.S = topologicalKrullDim U.S → Margin q M G D → SemiampleQ q D) :
    SemiampleQ π L := by
  obtain ⟨Ω,_,_,_,_⟩ := BB.Line.largeField k
  have : CharP Ω p := charP_of_injective_ringHom (algebraMap k Ω).injective p
  obtain ⟨_,hc,_,hk,_,hl,hn,ha⟩ := h
  obtain ⟨C,hC⟩ := extension Ω hk.1.1
  obtain ⟨q,hq,hs,hpb⟩ := projectiveExtend Ω π hc.1 hc.2.2.1
  rw [← hC] at hpb
  have : IsAffineHom (proj Ω U) := MorphismProperty.of_isPullback (square Ω U).flip inferInstance
  have ha' := ample C hpb.w ha
  rw [map_sub,map_add] at ha'
  apply semiample C (proj Ω U) hpb.w hl
  refine solve (M:=C.pull K) (G:=C.pull B) ⟨hd.1,C.dimension.trans_lt hd.2⟩ C.dimension.le hq hs
    (dimExtend Ω U) ⟨klt hp C hC hk,C.rational hl,nef C hc.1 hq hpb.w ha hn,1,one_pos,?_⟩
  rw [one_smul]
  exact ⟨Session5.nefOfAmple ha',_,ha',le_rfl⟩

theorem reduced (hp : p.Prime) (hd : InScope p X) (h : ReducedSetting π K B L)
    (solve : ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Uncountable Ω] [CharP Ω p]
      {Y V : Variety Ω} {q : Y.S ⟶ V.S} {M G D : Divisor Y},
      InScope p Y → ProjectiveOver q → Function.Surjective q →
      topologicalKrullDim V.S = topologicalKrullDim U.S → Margin q M G D → SemiampleQ q D) :
    SemiampleQ π L := by
  exact reducedBounded hp hd h (fun hdim _ => solve hdim)

end BCHM.Session4.Ground
end
