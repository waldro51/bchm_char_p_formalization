module

public import BCHM.Session2.ResolutionFanProjective
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Away from the crossing the local equations generate the unit ideal.
At all remaining points there are charts in the Cartier multiples. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}

theorem Initial.full {R S : Type u} [CommRing R] [IsLocalRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsLocalRing S] [IsDomain S] (f : R →+* S) [IsLocalHom f]
    (hf : Function.Injective f) (h : Initial f ⊤) : Function.Surjective f := by
  let e := RingEquiv.ofBijective f.rangeRestrict ⟨fun x y he =>
    hf (congrArg (fun t : f.range => t.val) he), fun z => by
      obtain ⟨x,hx⟩ := z.property
      exact ⟨x,Subtype.ext hx⟩⟩
  have := e.isLocalRing
  have := IsIntegrallyClosed.of_equiv e
  have : IsLocalHom f.range.subtype := by
    constructor
    intro z hz
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ((isUnit_map_iff f x).mp hz).map e
  have hs := h.2 f.range f.rangeRestrict rfl ⟨1,one_ne_zero,by simp [Ideal.map_top]⟩
  intro z
  obtain ⟨y,rfl⟩ := hs z
  exact y.property

theorem valueInRing {P : Prime X} (hx : IsNormal X.S) (h : Cartier (N • P.divisor))
    (x : X.S) : ∃ v : X.S.presheaf.stalk x,
      LocalEquation (N • P.divisor) x (algebraMap _ X.S.functionField v) ∧ v ≠ 0 ∧
      (x ∉ P.locus → v = 1) := by
  by_cases hp : x ∈ P.locus
  case neg => exact ⟨1,by rw [map_one];exact away _ hp _,one_ne_zero,fun _ => rfl⟩
  obtain ⟨U,t,hu,ht,he⟩ := h x
  obtain ⟨I,hI⟩ := supported hx P N
  obtain ⟨v,hv,_⟩ := hI x t ⟨U,hu,ht,he⟩
  refine ⟨v,?_,?_,fun h => (h hp).elim⟩
  · rw [hv]
    exact ⟨U,hu,ht,he⟩
  intro h
  exact ht (by rw [← hv,h,map_zero])

theorem stalk_injective (a : Modification Y X) (y : Y.S) :
    Function.Injective (a.f.stalkMap y).hom := by
  intro x z h
  apply IsFractionRing.injective _ X.S.functionField
  apply a.pull.injective
  rw [← a.pull_stalk,← a.pull_stalk,h]

theorem powers {D : Divisor X} {x : X.S} {v : X.S.presheaf.stalk x}
    (h : LocalEquation D x (algebraMap _ X.S.functionField v)) (n : ℕ) :
    LocalEquation (n • D) x (algebraMap _ X.S.functionField (v^n)) := by
  obtain ⟨U,hu,hv,he⟩ := h
  rw [map_pow]
  refine ⟨U,hu,pow_ne_zero _ hv,fun P hp => ?_⟩
  simp [Finsupp.smul_apply,he _ hp,nsmul_eq_mul,ord]

structure Model (D : TwoFloors X W) (F : Fan m) (a : Modification Y X) (N : ℕ) : Prop where
  normal : IsNormal Y.S
  positive : N ≠ 0
  first : Cartier (N • D.S.divisor)
  second : Cartier (N • D.A.divisor)
  charts : Charts D F a N

theorem model (D : TwoFloors X W) (F : Fan m) :
    ∃ (Y : Variety k) (a : Modification Y X) (N : ℕ), Model D F a N := by
  obtain ⟨n,hn,hS⟩ := D.factorial _ (primeIntegral D.S)
  obtain ⟨l,hl,hA⟩ := D.factorial _ (primeIntegral D.A)
  obtain ⟨Y,a,hy,ha⟩ := projectiveModel D F (l*n)
  exact ⟨Y,a,l*n,hy,(Nat.mul_pos hl hn).ne',by rw [mul_smul];exact cartierNat hS _,
    by rw [Nat.mul_comm,mul_smul];exact cartierNat hA _,ha⟩

variable {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

theorem Model.away (h : Model D F a N) (y : Y.S)
    (hy : a.f y ∉ D.S.locus ∩ D.A.locus) :
    Function.Bijective (a.f.stalkMap y).hom := by
  have hx := D.dlt.1.2.1.1
  have := hx.stalk_normal (a.f y)
  obtain ⟨s,hs,_,hs'⟩ := valueInRing hx h.first (a.f y)
  obtain ⟨t,ht,_,ht'⟩ := valueInRing hx h.second (a.f y)
  refine ⟨stalk_injective a y,Initial.full _ (stalk_injective a y) ?_⟩
  have he := h.charts y s t 1 (by rwa [pow_one]) (by rwa [pow_one])
  have he' : total F s t 1 = ⊤ := by
    have hs'' : s = 1 ∨ t = 1 := by
      by_cases h : a.f y ∈ D.S.locus
      · exact Or.inr (ht' (fun h' => hy ⟨h,h'⟩))
      exact Or.inl (hs' h)
    rcases hs'' with rfl|rfl <;> simp [total,binomial,Ideal.span_insert]
  rwa [he'] at he

end BCHM.Comparison.FanBlowup
end
end

