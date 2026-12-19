module

public import BCHM.Session2.LatticeDivisor
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel

/-! Uniform annihilation of the cokernel of a rational restriction.
On each affine chart the ideal of multipliers of a fixed section contains
a power of the equation of the bad divisor, by the radical criterion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.ResiduePower
open Frobenius Lattice
variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X} {ν : Normalization L Y}
    {D : Divisor X} {G B : Divisor Y} {y : Y.S} {a b : Y.F}

theorem liftRegular (hν : IsClosedImmersion ν.ι) (h : Reg y a) :
    ∃ t : X.F, Reg (ν.ι y) t ∧ RestrictsFunction ν.ι t a := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨v,rfl⟩ := ν.ι.stalkMap_surjective y z
  exact ⟨_,⟨v,rfl⟩,Session1.restrict_germ _ y v⟩

theorem mul (hν : IsClosedImmersion ν.ι) (ha : Reg y a)
    (hb : b ∈ LocalImage ν D (ν.ι y)) : a*b ∈ LocalImage ν D (ν.ι y) := by
  obtain ⟨t,ht,h⟩ := liftRegular hν ha
  obtain ⟨u,hu,he⟩ := hb
  exact ⟨t*u,by simpa using localMul (localOfReg ht) hu,restrictMul h he⟩

theorem add (hx : IsNormal X.S) (ha : a ∈ LocalImage ν D (ν.ι y))
    (hb : b ∈ LocalImage ν D (ν.ι y)) : a+b ∈ LocalImage ν D (ν.ι y) := by
  obtain ⟨t,ht,h⟩ := ha
  obtain ⟨u,hu,he⟩ := hb
  exact ⟨t+u,localAdd hx ht hu,restrictAdd h he⟩

theorem zero : (0 : Y.F) ∈ LocalImage ν D (ν.ι y) :=
  ⟨0,.inl rfl,0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩

theorem sum (hx : IsNormal X.S) {l : ℕ} (b : Fin l → Y.F)
    (hb : ∀ i, b i ∈ LocalImage ν D (ν.ι y)) : ∑ i, b i ∈ LocalImage ν D (ν.ι y) := by
  suffices ∀ J : Finset (Fin l), ∑ i ∈ J, b i ∈ LocalImage ν D (ν.ι y) from this _
  intro J
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i J hi ih => rw [Finset.sum_insert hi]; exact add hx (hb i) ih

theorem power (hx : IsNormal X.S) (hν : IsClosedImmersion ν.ι)
    {U : X.S.Opens} (hu : IsAffineOpen U) [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)]
    (t : Γ(Y.S,ν.ι ⁻¹ᵁ U)) (s : Y.F)
    (hs : ∀ y ∈ Y.S.basicOpen t, s ∈ LocalImage ν D (ν.ι y)) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ y ∈ ν.ι ⁻¹ᵁ U,
      (Y.S.germToFunctionField _ t)^m * s ∈ LocalImage ν D (ν.ι y) := by
  let V := ν.ι ⁻¹ᵁ U
  let φ := Y.S.germToFunctionField V
  let I : Ideal Γ(Y.S,V) := {
    carrier := {z | ∀ y ∈ V, φ z*s ∈ LocalImage ν D (ν.ι y)}
    zero_mem' := fun y hy => by rw [map_zero,zero_mul]; exact zero
    add_mem' := fun {a b} ha hb y hy => by rw [map_add,add_mul]; exact add hx (ha y hy) (hb y hy)
    smul_mem' := fun a b hb y hy => by
      rw [smul_eq_mul,map_mul,mul_assoc]; exact mul hν (regSection hy a) (hb y hy) }
  have ht : t ∈ I.radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro J ⟨hle,hJ⟩
    have hv := hu.preimage ν.ι
    obtain ⟨y,hy⟩ := hv.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(Y.S,V))
    have hj : (hv.primeIdealOf ⟨y.val,y.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal hy
    rw [← hj] at hle ⊢
    by_contra hn
    have hyt := (hv.mem_basicOpen_iff_notMem_primeIdealOf ⟨y.val,y.property⟩ t).mpr hn
    obtain ⟨b,hb,hr⟩ := hs y.val hyt
    obtain ⟨W,hw,hW⟩ := onNear hb
    obtain ⟨f,hfw,hf⟩ := hu.exists_basicOpen_le (V := W) ⟨ν.ι y.val,hw⟩ y.property
    have hf0 : f ≠ 0 := fun h => by simp [h] at hf
    obtain ⟨n,h⟩ := clearInput hx one_pos f hf0 (D := D) (b := b) (fun x h => hW x (hfw h))
    rw [pow_one] at h
    let g := ν.ι.app U f
    have hgy : y.val ∈ Y.S.basicOpen g := by
      rw [show Y.S.basicOpen g = ν.ι ⁻¹ᵁ X.S.basicOpen f from (ν.ι.preimage_basicOpen f).symm]
      exact hf
    have hg := (hv.mem_basicOpen_iff_notMem_primeIdealOf ⟨y.val,y.property⟩ g).mp hgy
    have hr' := Session1.restrict_germ ν.ι y.val (X.S.presheaf.germ U (ν.ι y.val) y.property f)
    erw [X.S.algebraMap_germ_eq_germToFunctionField (U := U) (x := ν.ι y.val) y.property,
      ν.ι.germ_stalkMap_apply U y.val y.property f,Y.S.algebraMap_germ_eq_germToFunctionField (U := ν.ι ⁻¹ᵁ U) (x := y.val) y.property] at hr'
    apply hg
    apply (hv.primeIdealOf ⟨y.val,y.property⟩).isPrime.mem_of_pow_mem n
    apply hle
    intro z hz
    rw [map_pow]
    exact ⟨_,h _ hz,restrictMul (restrictPow hr' n) hr⟩
  obtain ⟨n,hn⟩ := ht
  refine ⟨n,fun m hm y hy => ?_⟩
  have h' : t^m ∈ I := Ideal.pow_mem_of_pow_mem _ hn hm
  simpa only [φ,map_pow] using h' y hy

theorem cost (hx : IsNormal X.S) (hν : IsClosedImmersion ν.ι)
    (hb : Cartier B) (he : 0 ≤ B)
    (h : ∀ y : Y.S, y ∉ support B → ∀ f : Y.F,
      Local G y f → f ∈ LocalImage ν D (ν.ι y)) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ y : Y.S, ∀ f : Y.F,
      Local (G-m • B) y f → f ∈ LocalImage ν D (ν.ι y) := by
  have aux (x : Y.S) : ∃ (V : Y.S.Opens) (n : ℕ), x ∈ V ∧ ∀ m ≥ n, ∀ y ∈ V,
      ∀ f : Y.F, Local (G-m • B) y f → f ∈ LocalImage ν D (ν.ι y) := by
    obtain ⟨W,t,hw,ht,hW⟩ := hb x
    let O : X.S.Opens := ⟨(ν.ι '' (W : Set Y.S)ᶜ)ᶜ,
      (ν.ι.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
    have ho : ν.ι x ∈ O := by
      rintro ⟨y,hy,he⟩
      exact hy (ν.ι.isClosedEmbedding.injective he ▸ hw)
    obtain ⟨U,hu,hx',hsub⟩ := exists_isAffineOpen_mem_and_subset ho
    let V := ν.ι ⁻¹ᵁ U
    have : Nonempty U := ⟨⟨_,hx'⟩⟩
    have : Nonempty V := ⟨⟨x,hx'⟩⟩
    have hv : V ≤ W := by
      intro y hy
      by_contra hn
      exact hsub hy ⟨y,hn,rfl⟩
    obtain ⟨s,hs⟩ := onRegular ν.normal (U := V) (b := t)
      (onOfOrd fun P hp => by rw [Finsupp.zero_apply,add_zero,← hW P (hv hp)]; exact he P)
    have ho' (y : Y.S) (hy : y ∈ Y.S.basicOpen s) : y ∉ support B := by
      rintro hm
      obtain ⟨P,hP,hpy⟩ := Set.mem_iUnion₂.mp hm
      have hp := (specializes_iff_mem_closure.mpr hpy).mem_open (Y.S.basicOpen s).isOpen hy
      have hp' : P.val ∈ V := Y.S.basicOpen_le s hp
      have hz : Scheme.ord (Y.S.germToFunctionField V s) P.val = 0 :=
        Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,hp'⟩ hp
      rw [hs] at hz
      exact (Finsupp.mem_support_iff.mp hP) (by rw [hW P (hv hp'),ord,hz,Int.cast_zero])
    obtain ⟨l,b,hb',hl⟩ := localFamily ν.normal G (hu.preimage ν.ι)
    choose n hn using fun i : Fin l => power hx hν hu s (b i)
      (fun y hy => h y (ho' y hy) _ (hb' i y (Y.S.basicOpen_le s hy)))
    refine ⟨V,Finset.univ.sup n,hx',fun m hm y hy f hf => ?_⟩
    have ht' : LocalEquation B y t := ⟨W,hv hy,ht,hW⟩
    have hloc : Local G y (f*(t^m)⁻¹) := by
      simpa only [sub_add_cancel] using localMul hf (invertLocal (eqnPow ht' m))
    obtain ⟨c,hc,hc'⟩ := hl y hy _ hloc
    have heq : f = ∑ i, c i * (Y.S.germToFunctionField V s ^ m * b i) := by
      rw [hs]
      calc
        f = t^m * (f*(t^m)⁻¹) := by rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one]
        _ = _ := by rw [hc',Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [heq]
    exact sum hx _ fun i => mul hν (hc i) (hn i m ((Finset.le_sup (Finset.mem_univ i)).trans hm) y hy)
  choose V n hv hn using aux
  have := Y.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y => (V y : Set Y.S)) (fun y => (V y).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hv y⟩)
  refine ⟨s.sup n,fun m hm y => ?_⟩
  obtain ⟨x,hx',hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact hn x m ((Finset.le_sup hx').trans hm) y hxy

end BCHM.Comparison.ResiduePower
end
