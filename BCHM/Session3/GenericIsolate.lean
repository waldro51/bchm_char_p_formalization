module

public import BCHM.Session3.GenericTower

/-! Passing between coordinates on the initial chart and coordinates
on a smooth model of the isolated prime. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic.WideTower
variable {k : Type u} [Field k] {T M W : Variety k} {Z : Chart T}
    {R : WideTower Z} {v : T.F → ℝ} {J : Prime M} {Θ : Divisor M}

theorem Recorded.transfer (h : R.Recorded v)
    (e : T.F ≃+* M.F) (a : Modification M W) (D : Prime W)
    (he : ∀ f, e f ∈ Complement a D ↔ f ∈ (R.Y 0).C)
    (he' : ∀ f, primeWeight J Θ (e f) = v f)
    (hs : ∀ w, (R.Y 0).Q (w ∘ e) 1 ↔ ∃ l, Scores J Θ w 1 l)
    (F : Finset M.F) (hF : (F : Set M.F) ⊆ Complement a D) (hz : 0 ∉ F)
    (hi : ∀ w l, Scores J Θ w 1 l → (∀ x ∈ F, w x = primeWeight J Θ x) →
      Proportional w (primeWeight J Θ)) :
    ∃ G : Finset M.F, (∀ x : G, ∃ i, e (R.f i) = x.val) ∧
      ∀ w l, Scores J Θ w 1 l → (∀ x ∈ G, w x = primeWeight J Θ x) →
        Proportional w (primeWeight J Θ) := by
  have hmem : (↑(F.image e.symm) : Set T.F) ⊆ (R.Y 0).C \ {0} := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨(he _).mp (by rw [e.apply_symm_apply];exact hF hy),?_⟩
    exact (map_ne_zero_iff e.symm e.symm.injective).mpr (fun h => hz (h ▸ hy))
  have htest (w : T.F → ℝ) (hw : (R.Y 0).Q w 1)
      (hw' : ∀ x ∈ F.image e.symm, w x = v x) : Proportional w v := by
    have heq : (w ∘ e.symm) ∘ e = w := by ext; simp
    obtain ⟨l,hl⟩ := (hs (w ∘ e.symm)).mp (by rwa [heq])
    have eq (x) (hx : x ∈ F) : (w ∘ e.symm) x = primeWeight J Θ x := by
      rw [Function.comp_apply,hw' _ (Finset.mem_image_of_mem _ hx),← he',e.apply_symm_apply]
    obtain ⟨r,hr,hr'⟩ := hi _ l hl eq
    exact ⟨r,hr,fun x => by simpa only [Function.comp_apply,e.symm_apply_apply,he'] using hr' (e x)⟩
  obtain ⟨G,hG,hg⟩ := h.isolate _ hmem htest
  refine ⟨G.image e,fun x => ?_,fun w l hscore hw => ?_⟩
  · obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp x.property
    obtain ⟨i,rfl⟩ := hG hy
    exact ⟨i,heq⟩
  obtain ⟨r,hr,hr'⟩ := hg (w ∘ e) ((hs w).mpr ⟨l,hscore⟩)
    (fun x hx => (hw _ (Finset.mem_image_of_mem _ hx)).trans (he' x))
  refine ⟨r,hr,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [he']
  exact hr' y

end BCHM.Graphs.Generic.WideTower
end
