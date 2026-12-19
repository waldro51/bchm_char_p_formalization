module

public import BCHM.Session5.Residues

/-! Transport the same units and cocycle across a modification. The
equations in the function fields correspond via pullback, including
when the image in the base has positive codimension. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X Y W U : Variety k}

theorem upTwist (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {π : X.S ⟶ U.S} {D : Divisor X} (h : BaseTwist π D) :
    ∃ G, BaseTwist (a.f ≫ π) G ∧ PullsTo a D G := by
  obtain ⟨hd,I,V,t,hV,ht,g,hg,hgt⟩ := h
  obtain ⟨G,hp,hc⟩ := hd.pull hx a
  refine ⟨G,⟨hc,I,V,fun i => a.pull (t i),hV,?_,g,hg,?_⟩,hp⟩
  · intro i
    refine ⟨(map_ne_zero_iff _ a.pull.injective).mpr (ht i).1, fun E he => ?_⟩
    exact (hp E).unique ((ht i).pullCoeff a E he) hx
  · intro i j h
    obtain ⟨y,hy'⟩ := Classical.arbitrary ((a.f ≫ π) ⁻¹ᵁ (V i ⊓ V j))
    have : Nonempty (π ⁻¹ᵁ (V i ⊓ V j)) := ⟨⟨a.f y,hy'⟩⟩
    change Residues.scalar (a.f ≫ π) (V i ⊓ V j) (g i j).val = a.pull (t i) / a.pull (t j)
    rw [← Residues.scalarPull a, ← map_div₀]
    exact congrArg a.pull (hgt i j)

theorem downTwist (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {π : X.S ⟶ U.S} {G : Divisor Y} (h : BaseTwist (a.f ≫ π) G) :
    ∃ D, BaseTwist π D ∧ PullsTo a D G := by
  obtain ⟨_,I,V,t,hV,ht,g,hg,hgt⟩ := h
  obtain ⟨D,hd,_⟩ := pushforwardUnique a hx hy G
  have hcover (x : X.S) : ∃ i, x ∈ π ⁻¹ᵁ V i := by
    change ∃ i, π x ∈ V i
    exact Opens.mem_iSup.mp (show π x ∈ iSup V by rw [hV]; trivial)
  have he (i : I) : EquationOn D (π ⁻¹ᵁ V i) (a.pull.symm (t i)) := by
    refine ⟨(map_ne_zero_iff _ a.pull.symm.injective).mpr (ht i).1, fun P hP => ?_⟩
    obtain ⟨E,hE,_⟩ := a.primeOver hx P
    have h' : a.f E.val ∈ π ⁻¹ᵁ V i := by rwa [hE]
    rw [← hd P E hE, (ht i).2 E h', ← a.ord_pull hx hy E P hE, a.pull.apply_symm_apply]
  refine ⟨D,⟨?_,I,V,fun i => a.pull.symm (t i),hV,he,g,hg,?_⟩,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := hcover x
    exact ⟨_,_,hi,he i⟩
  · intro i j _
    have := Residues.pulledNonempty (π := π) (V := V i ⊓ V j) a
    change Residues.scalar π (V i ⊓ V j) (g i j).val = a.pull.symm (t i) / a.pull.symm (t j)
    apply a.pull.injective
    rw [Residues.scalarPull a, map_div₀, a.pull.apply_symm_apply, a.pull.apply_symm_apply]
    exact hgt i j
  · intro E
    obtain ⟨i,hi⟩ := hcover (a.f E.val)
    have h' := (he i).pullCoeff a E hi
    rwa [a.pull.apply_symm_apply, ← (ht i).2 E hi] at h'


theorem sumPull {ι : Type*} (s : Finset ι) (c : ι → ℝ) {a : Modification Y X}
    {D : ι → Divisor X} {G : ι → Divisor Y} (h : ∀ i, PullsTo a (D i) (G i)) :
    PullsTo a (∑ i ∈ s, c i • D i) (∑ i ∈ s, c i • G i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact fun E => ⟨⊤, 0, Fin.elim0, Fin.elim0, trivial, fun i => Fin.elim0 i,
      fun _ _ => by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • G i)]
    exact pullbackLinear a _ _ _ _ ih (h i) _

theorem transportRelation {π : X.S ⟶ U.S} (hx : IsNormal X.S)
    (φ : BirationalContraction π) {D H : Divisor X} {D' H' : Divisor φ.Y}
    (he : RelLinEq π D H) (hd : TransformsTo φ D D') (hh : TransformsTo φ H H') :
    RelLinEq φ.ρ D' H' ∧
      ∃ L, PullsTo φ.a (D-H) L ∧ PullsTo φ.b (D'-H') L := by
  obtain ⟨n,c,A,ha,hA⟩ := he
  choose L hl hL using fun i => upTwist φ.a hx φ.normalW (ha i)
  rw [φ.overBase] at hl
  choose B hb hB using fun i => downTwist φ.b φ.normal φ.normalW (π := φ.ρ) (hl i)
  have hp : PullsTo φ.a (D-H) (∑ i, c i • L i) := by
    rw [hA]
    exact sumPull _ _ hL
  have hq := sumPull Finset.univ c hB
  have ht : D'-H' = ∑ i, c i • B i := by
    ext Q
    obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
    let P : Prime X := ⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    rw [← hq.pushesTo φ.normal φ.normalW Q E hE, hp.pushesTo hx φ.normalW P E rfl,
      Finsupp.sub_apply, Finsupp.sub_apply, hd E P Q rfl hE, hh E P Q rfl hE]
  exact ⟨⟨n,c,B,hb,ht⟩,_,hp,by rw [ht]; exact hq⟩

end BCHM.Session5
end
end
