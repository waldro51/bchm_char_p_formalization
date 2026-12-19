module

public import BCHM.Divisors
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
public import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-!
# A rational model for the sheaf of a divisor

On a nonempty open, a section is given by its value in the function field.
Writing that value as a function of the proof of nonemptiness also handles
the empty open, over which the group of sections must be zero.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k}
    (hx : IsNormal X.S) (D : Divisor X)

def scalar (U : X.S.Opens) : Γ(X.S,U) →+* (PLift (Nonempty U) → X.F) where
  toFun a h := by have := h.down; exact X.S.germToFunctionField U a
  map_one' := by funext h; have := h.down; exact map_one (X.S.germToFunctionField U).hom
  map_mul' := by intros; funext h; have := h.down; exact map_mul (X.S.germToFunctionField U).hom _ _
  map_zero' := by funext h; have := h.down; exact map_zero (X.S.germToFunctionField U).hom
  map_add' := by intros; funext h; have := h.down; exact map_add (X.S.germToFunctionField U).hom _ _

abbrev onOpen (U : X.S.Opens) : Module Γ(X.S,U) (PLift (Nonempty U) → X.F) :=
  Module.compHom _ (scalar (X := X) U)

theorem mul_regular {U : X.S.Opens} [Nonempty U] (c : Γ(X.S,U))
    {s : X.F} (hs : IsSection D U 1 s) :
    IsSection D U 1 (X.S.germToFunctionField U c * s) := by
  by_cases hc : c = 0
  · exact Or.inl (by rw [hc,map_zero,zero_mul])
  by_cases h0 : s = 0
  · exact Or.inl (by rw [h0,mul_zero])
  have hc' : X.S.germToFunctionField U c ≠ 0 :=
    (map_ne_zero_iff (X.S.germToFunctionField U).hom
      (X.S.germToFunctionField_injective U)).mpr hc
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hc' h0)).mpr
  intro P hp
  have hs' := (unroundedSectionTest D U 1 _ h0).mp hs P hp
  have hreg : 0 ≤ (ord P (X.S.germToFunctionField U c) : ℝ) :=
    Int.cast_nonneg (Scheme.ord_algebraMap_section_nonneg (⟨P.val,hp⟩ : U) hc)
  rw [ord,Scheme.ord_mul hc' h0,Int.cast_add,add_assoc]
  exact add_nonneg hreg hs'

def space (U : X.S.Opens) :
    letI := onOpen (X := X) U
    Submodule Γ(X.S,U) (PLift (Nonempty U) → X.F) := by
  letI := onOpen (X := X) U
  refine { carrier := {s | ∀ h, IsSection D U 1 (s h)}
           zero_mem' := fun _ => Or.inl rfl
           add_mem' := ?_
           smul_mem' := ?_ }
  · intro a b ha hb h
    by_cases hz : a h + b h = 0
    · exact Or.inl hz
    rcases ha h with ha' | ha'
    · change IsSection D U 1 (a h+b h)
      rw [ha',zero_add]
      exact hb h
    rcases hb h with hb' | hb'
    · change IsSection D U 1 (a h+b h)
      rw [hb',add_zero]
      exact ha h
    refine Or.inr (fun P hp => ?_)
    have := primeStalkDVR hx P
    have hs := Scheme.ord_add (x := P.val) hz
    have h₁ := ha' P hp
    have h₂ := hb' P hp
    change 0 ≤ ord P (a h+b h) + _
    unfold ord at *
    omega
  · intro c s hs h
    have := h.down
    exact mul_regular D c (hs h)

theorem subset_nonempty {U V : X.S.Opens} (h : V ≤ U) (hV : Nonempty V) :
    Nonempty U := by
  obtain ⟨⟨x,hx⟩⟩ := hV
  exact ⟨⟨x,h hx⟩⟩

def restrict {U V : X.S.Opens} (h : V ≤ U) (s : space hx D U) :
    space hx D V := by
  refine ⟨fun hv => s.val ⟨subset_nonempty h hv.down⟩,fun hv => ?_⟩
  rcases s.property ⟨subset_nonempty h hv.down⟩ with hz|hs
  · exact Or.inl hz
  exact Or.inr (fun P hp => hs P (h hp))

def presheaf : PresheafOfModules.{u} X.S.ringCatSheaf.obj where
  obj U := ModuleCat.of Γ(X.S,U.unop) (space hx D U.unop)
  map {U V} f := by
    letI := Module.compHom (space hx D V.unop) (X.S.presheaf.map f).hom
    refine ModuleCat.ofHom ?_
    exact
      { toFun := restrict hx D (leOfHom f.unop)
        map_add' := fun _ _ => rfl
        map_smul' := by
          intro c s
          refine Subtype.ext (funext (fun hV => ?_))
          have hU := subset_nonempty (leOfHom f.unop) hV.down
          have := hV.down
          have he : X.S.germToFunctionField V.unop (X.S.presheaf.map f c) =
              X.S.germToFunctionField U.unop c :=
            TopCat.Presheaf.germ_res_apply' _ _ _ _ _
          exact congrArg (fun z : X.F => z * s.val ⟨hU⟩) he.symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem generic {U : X.S.Opens} (h : Nonempty U) : genericPoint X.S ∈ U := by
  obtain ⟨⟨x,hx⟩⟩ := h
  exact ((genericPoint_spec X.S).specializes (Set.mem_univ x)).mem_open U.isOpen hx

theorem gluing {ι : Type u} (U : ι → X.S.Opens) (s : ∀ i, space hx D (U i))
    (h : ∀ i j, restrict hx D (show U i ⊓ U j ≤ U i from inf_le_left) (s i) =
      restrict hx D inf_le_right (s j)) :
    ∃! t : space hx D (⨆ i, U i), ∀ i, restrict hx D (le_iSup U i) t = s i := by
  have compat (i j) (hi : Nonempty (U i)) (hj : Nonempty (U j)) :
      (s i).val ⟨hi⟩ = (s j).val ⟨hj⟩ :=
    congrArg (fun z : space hx D (U i ⊓ U j) =>
      z.val ⟨⟨⟨genericPoint X.S,generic hi,generic hj⟩⟩⟩) (h i j)
  have ht (h : Nonempty (⨆ i, U i : X.S.Opens)) : ∃ i, Nonempty (U i) := by
    obtain ⟨⟨x,hx⟩⟩ := h
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i,⟨⟨x,hi⟩⟩⟩
  choose a ha using ht
  let z := fun u : PLift (Nonempty (⨆ i, U i : X.S.Opens)) => (s (a u.down)).val ⟨ha u.down⟩
  have hz (u) : IsSection D (⨆ i, U i) 1 (z u) := by
    by_cases h0 : z u = 0
    · exact Or.inl h0
    apply (unroundedSectionTest _ _ _ _ h0).mpr
    intro P hp
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hp
    have h' : IsSection D (U i) 1 (z u) := by
      rw [show z u = (s i).val ⟨⟨⟨P.val,hi⟩⟩⟩ from compat _ _ _ _]
      exact (s i).property _
    exact (unroundedSectionTest _ _ _ _ h0).mp h' P hi
  refine ⟨⟨z,hz⟩,fun i => Subtype.ext (funext fun u => compat _ _ _ u.down),fun t ht => ?_⟩
  exact Subtype.ext (funext fun u =>
    congrArg (fun y : space hx D (U (a u.down)) => y.val ⟨ha u.down⟩) (ht (a u.down)))

def sheaf : SheafOfModules.{u} X.S.ringCatSheaf := by
  refine ⟨presheaf hx D,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  exact fun _ U s hs => gluing hx D U s hs

def frame {U : X.S.Opens} {f : X.F} (hf : f ≠ 0)
    (h : ∀ P : Prime X, P.val ∈ U → D P = (ord P f : ℝ)) :
    (sheaf hx D).val.obj (op U) := by
  refine (⟨fun _ => f⁻¹,fun _ => ?_⟩ : space hx D U)
  apply (unroundedSectionTest _ _ _ _ (inv_ne_zero hf)).mpr
  intro P hp
  simp [h P hp,ord]

theorem trivial {U : X.S.Opens} {f : X.F} (hf : f ≠ 0)
    (h : ∀ P : Prime X, P.val ∈ U → D P = (ord P f : ℝ)) (V : X.S.Opens) (hv : V ≤ U) :
    Function.Bijective fun c : Γ(X.S,V) =>
      c • (sheaf hx D).val.map (homOfLE hv).op (frame hx D hf h) := by
  by_cases hn : Nonempty V
  · constructor
    · intro c c' he
      have h' : X.S.germToFunctionField V c * f⁻¹ = X.S.germToFunctionField V c' * f⁻¹ :=
        congrArg (fun y : space hx D V => y.val ⟨hn⟩) he
      exact X.S.germToFunctionField_injective V (mul_right_cancel₀ (inv_ne_zero hf) h')
    · intro y
      let z : space hx D V := y
      have hreg (P : Prime X) (hp : P.val ∈ V) : 0 ≤ ord P (z.val ⟨hn⟩ * f) := by
        by_cases h0 : z.val ⟨hn⟩ = 0
        · simp [h0,ord]
        have h' := (unroundedSectionTest _ _ _ _ h0).mp (z.property ⟨hn⟩) P hp
        rw [h P (hv hp),Nat.cast_one,one_mul,← Int.cast_add] at h'
        rw [ord,Scheme.ord_mul h0 hf]
        exact_mod_cast h'
      obtain ⟨c,hc,_⟩ := regularInCodimensionOne hx V _ hreg
      refine ⟨c,Subtype.ext (funext fun _ => ?_)⟩
      change X.S.germToFunctionField V c * f⁻¹ = z.val ⟨hn⟩
      rw [hc,mul_inv_cancel_right₀ hf]
  · have he : V = ⊥ := bot_unique (fun x h => (hn ⟨⟨x,h⟩⟩).elim)
    subst V
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨0,Subtype.ext (funext fun hu => (hn hu.down).elim)⟩⟩

theorem invertible (hc : Cartier D) :
    Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property (sheaf hx D) := by
  choose U f hu hf h using hc
  refine Stacks.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit
    X.S.presheaf X.S.ringCatSheaf.property _ (X := U) ?_ ?_
  · refine (Opens.coversTop_iff (X.S : Type u) U).2 (IsOpenCover.mk ?_)
    exact eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ⟨z,hu z⟩
  · intro x
    exact ⟨Stacks.SheafOfModules.isoUnitOver (X := X.S.toRingedSpace) (sheaf hx D)
      (U x) (frame hx D (hf x) (h x)) (trivial hx D (hf x) (h x))⟩

end BCHM.Foundations.Rational
