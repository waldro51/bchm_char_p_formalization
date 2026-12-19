module

public import BCHM.Session4.ConeEval
public import BCHM.Session4.ConePull

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y Z : Scheme.{u}} (L : Line X)

instance (i : L.I) : IsOpenImmersion (L.chart i) :=
  (Cone.data L).isOpenImmersion_ι i

/-- Vector with prescribed base morphism and scalar in the selected chart. -/
def atVector (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (t : Γ(Y,⊤)) : Y ⟶ L.total :=
  Cone.vector (L:=L) f h t ≫ L.chart i

@[reassoc (attr := simp)]
theorem atVector_proj (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (t : Γ(Y,⊤)) :
    L.atVector i f h t ≫ L.proj = f := by
  rw [atVector,Category.assoc,chart_proj,Cone.vector_proj]

theorem atVector_injective (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) :
    Function.Injective (L.atVector i f h) := by
  intro t u he
  have he' : Cone.vector (L:=L) f h t = Cone.vector (L:=L) f h u :=
    (cancel_mono (L.chart i)).mp he
  rw [← Cone.vector_coord (L:=L) (i:=i) f h t,he',Cone.vector_coord]

theorem existsUnique_atVector (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i)
    (w : Y ⟶ L.total) (he : w ≫ L.proj = f) :
    ∃! t, L.atVector i f h t = w := by
  have hr : Set.range f ⊆ Set.range (L.V i).ι := by
    rw [(L.V i).range_ι]
    rintro _ ⟨y,rfl⟩
    exact h y
  let b := IsOpenImmersion.lift (L.V i).ι f hr
  have hb : b ≫ (L.V i).ι = w ≫ L.proj := (IsOpenImmersion.lift_fac _ _ _).trans he.symm
  let a := (L.chartPullback i).lift b w hb
  have ha : a ≫ L.chart i = w := (L.chartPullback i).lift_snd _ _ _
  let t := a.appTop (Cone.coord L i)
  have ht : L.atVector i f h t = w := by
    have hv : Cone.vector (L:=L) (i:=i) f h t = a := by
      apply Cone.piece_ext L
      · rw [Cone.vector_proj,← chart_proj,← Category.assoc,ha,he]
      exact Cone.vector_coord _ _ _
    rw [atVector,hv,ha]
  exact ⟨t,ht,fun u hu => L.atVector_injective i f h (hu.trans ht.symm)⟩

theorem atVector_eval {m : ℕ} (s : PatchSection L (𝟙 X) m)
    (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (t : Γ(Y,⊤)) :
    (L.atVector i f h t).appTop (L.eval s) = Cone.localCoeff L s i f h * t ^ m := by
  change (Cone.vector (L:=L) (i:=i) f h t).appTop ((L.chart i).appTop (L.eval s)) = _
  rw [chart_eval,Cone.polynomial_pull,Cone.vector_coord]
  exact congrArg (fun a : Γ(Y,⊤) => a * t^m)
    (Cone.localCoeff_congr L s (Cone.vector_proj (L:=L) (i:=i) f h t)
      (hf:=Cone.inside L (Cone.vector (L:=L) (i:=i) f h t)) (hg:=h))

theorem atVector_change (i j : L.I) (f : Y ⟶ X)
    (hi : ∀ y, f y ∈ L.V i) (hj : ∀ y, f y ∈ L.V j) (t : Γ(Y,⊤)) :
    L.atVector i f hi t = L.atVector j f hj (t * Cone.factor L i j f hi hj) := by
  apply Cone.Move.chart_eq L
  refine ⟨by rw [Cone.vector_proj,Cone.vector_proj],?_⟩
  rw [Cone.vector_coord,Cone.vector_coord]
  congr 1
  exact Cone.factor_congr (Cone.vector_proj _ _ _).symm

theorem atVector_comp (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (t : Γ(Y,⊤))
    (a : Z ⟶ Y) :
    a ≫ L.atVector i f h t = L.atVector i (a ≫ f) (fun z => h (a z)) (a.appTop t) := by
  unfold atVector
  rw [← Category.assoc]
  congr 1
  apply Cone.piece_ext L
  · rw [Category.assoc,Cone.vector_proj]
    exact (Cone.vector_proj _ _ _).symm
  exact (congrArg a.appTop (Cone.vector_coord (L:=L) (i:=i) f h t)).trans
    (Cone.vector_coord _ _ _).symm

theorem atVector_mapTotal (i : L.I) (g : Y ⟶ X) (f : Z ⟶ Y)
    (h : ∀ z, f z ∈ (L.pull g).V i) (t : Γ(Z,⊤)) :
    (L.pull g).atVector i f h t ≫ L.mapTotal g =
      L.atVector i (f ≫ g) (fun z => h z) t := by
  unfold atVector
  rw [Category.assoc,chart_mapTotal,← Category.assoc]
  congr 1
  apply Cone.piece_ext L
  · rw [Category.assoc,Cone.mapChart_proj,← Category.assoc]
    exact (congrArg (fun v => v ≫ g) (Cone.vector_proj (L:=L.pull g) (i:=i) f h t)).trans
      (Cone.vector_proj _ _ _).symm
  exact (congrArg (Cone.vector (L:=L.pull g) (i:=i) f h t).appTop
    (Cone.mapChart_coord L g i)).trans ((Cone.vector_coord (L:=L.pull g) (i:=i) f h t).trans
      (Cone.vector_coord _ _ _).symm)

end BCHM.BPF.Line
end
