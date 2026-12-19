module

public import BCHM.Session1.ResidueFibres

/-! Detection of divisibility in all fibres by a family of Kummer
labels. The coefficients in degree two have to be finite only at
the first level and at the sampling points. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w
namespace BCHM.Session1.Lattice.Sequence
variable {D : Type u} [Category.{v} D] [Abelian D] {A : ℕ → ℕ → D}
    (a : Sequence A) {G : D} {I : Type*} [AddCommGroup I]
    {X : Type*} (F : X → D ⥤ AddCommGrpCat.{w})
    [∀ x, (F x).Additive] [∀ x, PreservesFiniteLimits (F x)]
    [∀ x, PreservesFiniteColimits (F x)] (s : ∀ x, I →+ (F x).obj G)
    (δ : ∀ n, G ⟶ A n 2)

def label (T : Set X) (n : ℕ) (i : I) (x : T) : (F x.val).obj (A n 2) :=
  (F x.val).map (δ n) (s x.val i)

include a in
theorem divisibility (ℓ : ℕ)
    (hδ : ∀ n x, ∀ b : (F x).obj G, (F x).map (δ n) b = 0 →
      ∃ y : (F x).obj G, ℓ^n • y = b)
    {T : Set X}
    (hT : ∀ x, ∃ y ∈ T, ∃ e : F x ⟶ F y,
      (∀ q, q ≤ 2 → Function.Bijective (e.app (A 1 q))) ∧
      ∀ i, e.app G (s x i) = s y i)
    (n : ℕ) (hn : 0 < n) (i j : I)
    (he : label F s δ T n i = label F s δ T n j) (x : X) :
    ∃ b : (F x).obj G, ℓ^n • b = s x (i-j) := by
  obtain ⟨y,hy,e,hq,hs⟩ := hT x
  apply hδ
  let c := a.compare (F x) (F y) e
  have hi : Function.Injective (e.app (A n 2)) :=
    (c.through_two hq n hn).1 2 le_rfl
  apply hi
  have hnat := congr($(e.naturality (δ n)) (s x (i-j)))
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [map_zero,hnat,hs,map_sub,map_sub,sub_eq_zero]
  exact congrFun he ⟨y,hy⟩

end BCHM.Session1.Lattice.Sequence
end
