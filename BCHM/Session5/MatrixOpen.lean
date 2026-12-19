module

public import BCHM.Session5.MatrixRows
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Projectivity makes the no-base-point condition open in coefficient space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV
variable {k : Type u} [Field k] {X W B : Variety k} {n d : ℕ} {Y : Scheme.{u}}
attribute [local instance] Variety.scalars

def expansion (v : Fin d → X.F) (c : Fin n → Fin n → Fin d → Γ(B.S,⊤))
    (b : Spec (.of k) ⟶ B.S) (N : Fin n → Fin n → X.F) : Prop :=
  ∀ i j, (∑ l, (Scheme.ΓSpecIso (.of k)).hom (b.appTop (c i j l)) • v l) = N i j

variable {v : Fin d → X.F} {c : Fin n → Fin n → Fin d → Γ(B.S,⊤)}

theorem nonvanish (hn : IsNormal X.S) {D : Divisor X} (hv : ∀ l, IsSection D ⊤ 1 (v l))
    {b : Spec (.of k) ⟶ B.S} (hb : b ≫ B.toSpec = 𝟙 _)
    {N : Fin n → Fin n → X.F} (he : expansion v c b N)
    (f : Y ⟶ X.S) (g : Y ⟶ B.S) (h : f ≫ X.toSpec = g ≫ B.toSpec)
    (y : Y) (hy : g y = b (genericPoint _)) (i j)
    (hi : GeneratesAt D 1 (N i j) (f y)) :
    ∃ H : Chart v, y ∈ Y.basicOpen (H.row.family f g (c i j)) := by
  obtain ⟨H,hH⟩ := chartAt hn hv _ _ (he i j) hi
  exact ⟨H,(H.row.preimage f g (c i j) h b hb y hy).mpr hH⟩

theorem family_comp (H : Chart v) (a : W.S ⟶ Y) (f : Y ⟶ X.S) (g : Y ⟶ B.S)
    (c : Fin d → Γ(B.S,⊤)) :
    a.app _ (H.row.family f g c) = H.row.family (a ≫ f) (a ≫ g) c := by
  have e : g.appLE ⊤ (f ⁻¹ᵁ H.U) (by simp) ≫ a.app (f ⁻¹ᵁ H.U) =
      (a ≫ g).appLE ⊤ (a ⁻¹ᵁ f ⁻¹ᵁ H.U) (by simp) := by
    rw [a.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  unfold Row.family
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  exact congrArg (fun z => z * a.app _ (f.app H.U (H.q i)))
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (c i))

theorem goodOpen (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {D : Divisor X} (hv : ∀ l, IsSection D ⊤ 1 (v l))
    (c : Fin n → Fin n → Fin d → Γ(B.S,⊤)) :
    ∃ U : B.S.Opens,
      (∀ (b : Spec (.of k) ⟶ B.S), b ≫ B.toSpec = 𝟙 _ →
        ∀ N, expansion v c b N → RankOneMatrix D N → b (genericPoint _) ∈ U) ∧
      ∀ {W : Variety k} (f : W.S ⟶ X.S) (g : W.S ⟶ B.S),
        f ≫ X.toSpec = g ≫ B.toSpec → Set.range g ⊆ U →
        ∀ (σ : X.F →ₐ[k] W.F), FieldMap f σ → ∀ w : W.S,
          ∃ i j, Pivot (fun a b => value g σ v (c a b)) w i j := by
  let Y := pullback X.toSpec B.toSpec
  let p := pullback.fst X.toSpec B.toSpec
  let q := pullback.snd X.toSpec B.toSpec
  let O : Set Y := ⋃ (i : Fin n) (j : Fin n) (H : Chart v),
    (Y.basicOpen (H.row.family p q (c i j)) : Set Y)
  have ho : IsOpen O := isOpen_iUnion fun i => isOpen_iUnion fun j =>
    isOpen_iUnion fun H => (Y.basicOpen (H.row.family p q (c i j))).isOpen
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let U : B.S.Opens := ⟨(q '' Oᶜ)ᶜ,(q.isClosedMap _ ho.isClosed_compl).isOpen_compl⟩
  refine ⟨U,?_,?_⟩
  · rintro b hb N he hm ⟨y,hy,hy'⟩
    obtain ⟨i,j,hij⟩ := hm.2.2.2 (p y)
    obtain ⟨H,hH⟩ := nonvanish hn hv hb he p q pullback.condition y hy' i j hij
    exact hy (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨H,hH⟩⟩⟩)
  intro W f g h hr σ hf w
  let a := pullback.lift f g h
  have ha : a w ∈ O := by
    by_contra hz
    exact hr (Set.mem_range_self (f := g) w)
      ⟨a w,hz,by rw [← Scheme.Hom.comp_apply,show a ≫ q = g from pullback.lift_snd _ _ _]⟩
  obtain ⟨i,j,H,hH⟩ := Set.mem_iUnion.mp ha |>.imp fun i h =>
    (Set.mem_iUnion.mp h).imp fun j h => Set.mem_iUnion.mp h
  refine ⟨i,j,pivot_of_chart H f g hf c w i j ?_⟩
  change w ∈ a ⁻¹ᵁ Y.basicOpen (H.row.family p q (c i j)) at hH
  rw [Scheme.Hom.preimage_basicOpen,family_comp] at hH
  exact (congrArg₂ (fun (l : W.S ⟶ X.S) (m : W.S ⟶ B.S) =>
    w ∈ W.S.basicOpen (H.row.family l m (c i j)))
    (show a ≫ p = f from pullback.lift_fst _ _ _)
    (show a ≫ q = g from pullback.lift_snd _ _ _)).mp hH

end BCHM.NR.Matrices
end
