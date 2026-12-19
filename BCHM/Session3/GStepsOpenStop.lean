module

public import BCHM.Session3.GStepsOpenChoice

/-!
# The stopping argument after choosing one fixed spread

For an ample perturbation, extend its divisor on the fixed spread
by zero on the initial model. All later transforms have the prescribed
marking. Hence ampleness persists when two different choices of window
are restricted to their intersection. A strict change detected over
the generic point separates these two markings.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Cuts.Sequence
open Session3 SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U W V : Variety k} {f : W.S ⟶ U.S} {D : Sequence f}

attribute [local instance] op Fixed.op Portion.op OnOpen.op

variable {H : Fixed D V} {i j n : ℕ}

def Fixed.extend (H : Fixed D V) (E : Divisor H.R.X) : Divisor (D.S 0).X :=
  E.embDomain (Open.prime H.source.i)

theorem Window.extends_divisor (L : Window H n) (E : Divisor H.R.X) :
    Open.divisor L.base.source.i (H.extend E) = Open.divisor L.part.i E := by
  ext P
  change (H.extend E) (Open.prime (L.part.i ≫ H.source.i) P) = E (Open.prime L.part.i P)
  exact Finsupp.embDomain_apply_self (Open.prime H.source.i) E (Open.prime L.part.i P)

theorem Window.ample_on (L : Window H i) {ha : IsAffineHom L.O.ι}
    {E : Divisor H.R.X} (h : (L.marked ha).ample E) :
    Ample L.atLast.R.π (Open.divisor L.atLast.part.i (D.trace (H.extend E) i)) := by
  obtain ⟨A,hA,hamp⟩ := h
  have h' := L.atLast.mark (H.extend E)
  rw [L.extends_divisor] at h'
  have he := (transformUnique L.base.A.normal L.atLast.p.mark _).unique h' hA
  rw [he]
  exact hamp

theorem Window.further (L : Window H i) {ha : IsAffineHom L.O.ι}
    {E : Divisor H.R.X} (h : (L.marked ha).ample E)
    (J : Window H n) (hle : J.O ≤ L.O) (s : At J.base i) :
    ∃ A, TransformsTo s.p.mark (Open.divisor J.part.i E) A ∧ Ample s.p.mark.ρ A := by
  have hm := s.mark (H.extend E)
  rw [J.extends_divisor] at hm
  have := Base.open_lift s.base
  have := Base.open_lift L.atLast.base
  refine ⟨_,hm,Portion.ample L.atLast.part s.part ?_ (L.ample_on h)⟩
  rintro _ ⟨x,rfl⟩
  let y : L.O.toScheme := ⟨x.val,hle x.property⟩
  refine ⟨y,(D.j i).isOpenEmbedding.injective ?_⟩
  change (L.atLast.v ≫ D.j i) y = (s.v ≫ D.j i) x
  rw [L.atLast.base,s.base]
  rfl

theorem Window.separated (L : Window H i) (J : Window H j)
    {ha : IsAffineHom L.O.ι} {hb : IsAffineHom J.O.ι} (hi : D.changes i) (hij : i < j)
    (E F : Divisor H.R.X) (he : (L.marked ha).ample E) (hf : (J.marked hb).ample F) :
    DifferOnOpen H.R.π E F := by
  let Q := L.common J
  obtain ⟨s⟩ := exists_at (L := Q.base) (i := i) (fun m hm => Q.stage' m (hm.trans hij.le))
  obtain ⟨t,ht⟩ := s.later hij Q.stage'
  exact ⟨Q.O,Q.nonempty,Q.preimage,s.p.mark,t.p.mark,s.p.small,t.p.small,
    L.further he Q inf_le_left s,J.further hf Q inf_le_right t,_,s.differs t hi ht⟩

theorem Fixed.stops (H : Fixed D V) (hp : p.Prime)
    (K B : Divisor H.R.X) (cover : Cover H.R.π K)
    (hk : KltPair K B) (hb : Big H.R.π B) (rem : Removing H.R.π H.g D.z)
    (hz : ∀ P : Prime H.R.X, ¬ (H.R.π ≫ H.g) P.val ⤳ D.z → NumEq H.R.π P.divisor 0)
    (r : ℕ → ℝ) {t : ℝ} (ht : Tendsto r atTop (𝓝 t))
    (he : NumEq H.R.π (K+B) (H.R.D+t • H.R.C))
    (hn : ∀ i, Nef (D.S i).π ((D.S i).D + r i • (D.S i).C)) :
    ∀ᶠ i in atTop, ¬ D.changes i := by
  choose L ha using H.windows
  obtain ⟨c⟩ := numericalLattice H.R.π H.R.proj hk.1.1
  let A (x : ℝ) := H.R.D + x • H.R.C
  have hcont : Continuous (fun x : ℝ => c.coord (A x)) := by
    refine continuous_pi fun i => ?_
    simp only [A,map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have heq : c.coord (K+B) = c.coord (A t) :=
    (c.detects _ _ hk.1.2.2 (realCartierOfFactorial H.R.fac _)).mp he
  have hlim : Tendsto (fun i => c.coord (A (r i))) atTop (𝓝 (c.coord (K+B))) := by
    rw [heq]
    exact (hcont.tendsto t).comp ht
  exact stops_varying hp H.R.proj H.R.fac c K B cover hk hb rem hz
    (fun i => (L i).marked (ha i)) (fun i => A (r i)) (fun i => (L i).nef (ha i) (hn i))
    hlim D.changes (fun i hi j hij => (L i).separated (L j) hi hij)

end BCHM.Graphs.Cuts.Sequence
end
