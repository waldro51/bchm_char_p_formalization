module

public import BCHM.Session5.PencilSections
import BCHM.Session1.FrameRelations

/-! A pencil in a generated multiple, with one section nonvanishing at
the zeros of the other on the curve. The model and the curve may both
map into the support of the original divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Session1 NV NV.GeneralFibre
variable {k : Type u} [Field k] {X Y T C U : Variety k} {D : Divisor Y}
  {ρ : Y.S ⟶ U.S} {f : T.S ⟶ Y.S} {g : C.S ⟶ Y.S}

theorem earlier {s : Y.F} {x y : Y.S} (h : x ⤳ y) (hs : GeneratesAt D 1 s y) :
    GeneratesAt D 1 s x := by
  obtain ⟨hn,V,hV,he⟩ := hs
  exact ⟨hn,V,h.mem_open V.isOpen hV,he⟩

private theorem ratio (hy : IsNormal Y.S) {E : Divisor T} {s t : Y.F}
    (he : InFrame f D s⁻¹ E) {V : Y.S.Opens} (hv : ∀ x, f x ∈ V)
    (ht : IsSection D V 1 t) (hg : GeneratesAt D 1 t (f (genericPoint T.S))) :
    ∃ y : T.F, RestrictsFunction f (t/s) y ∧ y ≠ 0 ∧ IsSection E ⊤ 1 y ∧
      ∀ P : Prime T, GeneratesAt D 1 t (f P.val) → (ord P y : ℝ) + E P = 0 := by
  obtain ⟨z,hz,hz'⟩ := restrict_ratio hy (f := f) (inverseFrame hg) he.2.2.1
  refine ⟨z⁻¹,?_,inv_ne_zero hz',?_,?_⟩
  · simpa only [inv_inv_div_inv] using restrict_inv hz hz'
  · apply (unroundedSectionTest _ _ _ _ (inv_ne_zero hz')).mpr
    intro P _
    rw [Nat.cast_one,one_mul,ord,Scheme.ord_inv,Int.cast_neg,neg_add_eq_sub,sub_nonneg]
    exact he.nonneg hy hv ht hz hz' hg.1 P
  intro P hP
  obtain ⟨O,hO,_,ho⟩ := he.order hy (inverseFrame hP) hz hz'
  simp [ho P hO,ord]

theorem pencilOnFibre [Infinite k] (hy : IsNormal Y.S) (hd : SemiampleQ ρ D)
    (hfg : f (genericPoint T.S) ⤳ g (genericPoint C.S))
    (hf : ∀ x y, ρ (f x) = ρ (f y)) (hg : ∀ x y, ρ (g x) = ρ (g y))
    (he : ρ (f (genericPoint T.S)) = ρ (g (genericPoint C.S))) :
    ∃ (m : ℕ) (J : Divisor T) (B : Divisor C) (u : Y.F) (y : T.F) (r : C.F),
      0 < m ∧ RestrictsCartier f (m • D) J ∧ RestrictsCartier g (m • D) B ∧
      (∀ x : T.S, ∃ z, IsSection J ⊤ 1 z ∧ GeneratesAt J 1 z x) ∧
      RestrictsFunction f u y ∧ RestrictsFunction g u r ∧
      IsSection J ⊤ 1 1 ∧ IsSection J ⊤ 1 y ∧ r ≠ 0 ∧
      0 ≤ B ∧ ∀ P ∈ B.support, (ord P r : ℝ) + B P = 0 := by
  let η := genericPoint C.S
  obtain ⟨m,hm,hm'⟩ := hd
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show ρ (g η) ∈ (⊤ : U.S.Opens) from trivial)
  let A := ρ ⁻¹ᵁ V
  have hf' (x) : f x ∈ A := by
    change ρ (f x) ∈ V
    rwa [hf x (genericPoint T.S),he]
  have hg' (x) : g x ∈ A := by
    change ρ (g x) ∈ V
    rwa [hg x η]
  obtain ⟨s,hs,hsg⟩ := hm'.2 ⟨V,hV⟩ (g η) hv
  obtain ⟨J,hJ⟩ := InFrame.exists hy hm'.1 (f := f) (inverseFrame (earlier hfg hsg))
  obtain ⟨B,hB⟩ := InFrame.exists hy hm'.1 (f := g) (inverseFrame hsg)
  let z : Option B.support → Y.S
    | none => g η
    | some P => g P.val.val
  have hz (i) : z i ∈ A := by cases i <;> exact hg' _
  obtain ⟨t,ht,ht'⟩ := simultaneous hy z hz (fun i => hm'.2 ⟨V,hV⟩ _ (hz i))
  obtain ⟨y,hy',_,hys,_⟩ := ratio hy hJ hf' ht (earlier hfg (ht' none))
  obtain ⟨r,hr,hr',_,hp⟩ := ratio hy hB hg' ht (ht' none)
  refine ⟨m,J,B,t/s,y,r,hm,hJ.restrict,hB.restrict,
    hJ.generated hy hf' (fun x => hm'.2 ⟨V,hV⟩ _ (hf' x)),hy',hr,?_,hys,hr',
    hB.actual hy hg' hs hsg.1,fun P hP => hp P (ht' (some ⟨P,hP⟩))⟩
  apply (unroundedSectionTest _ _ _ _ one_ne_zero).mpr
  intro P _
  simpa [ord] using (show 0 ≤ J P from hJ.actual hy hf' hs hsg.1 P)

end BCHM.NR.Projection
end
