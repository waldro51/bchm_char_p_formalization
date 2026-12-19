module

public import BCHM.Session2.ChartResolve
import BCHM.Session4.ExDimension
import BCHM.Session1.Linear
import BCHM.Session3.GStepsSupport
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! All requirements on the unmodified locus can be imposed over a
single principal open of the affine base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Refinement
open Resolution
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {A : Setup k n}

theorem shrinkIso (a : Modification Y X) (W : Y.S.Opens) (hw : genericPoint Y.S ∈ W) :
    ∃ V : X.S.Opens, genericPoint X.S ∈ V ∧ IsIso (a.f ∣_ V) ∧ a.f ⁻¹ᵁ V ≤ W := by
  obtain ⟨U,hu,hi⟩ := iso_generic a
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let V : X.S.Opens := ⟨_,(a.f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hv : genericPoint X.S ∈ V := by
    rintro ⟨y,hy,e⟩
    let y' : a.f ⁻¹ᵁ U := ⟨y,show a.f y ∈ U by rwa [e]⟩
    let t : a.f ⁻¹ᵁ U := ⟨genericPoint Y.S,show a.f _ ∈ U by rw [generic];exact hu⟩
    have hh : y' = t := by
      apply (a.f ∣_ U).isOpenEmbedding.injective
      exact Subtype.ext ((morphismRestrict_base_coe a.f U y').trans
        ((e.trans (generic a).symm).trans (morphismRestrict_base_coe a.f U t).symm))
    have heq : y = genericPoint Y.S := congrArg Subtype.val hh
    exact hy (heq.symm ▸ hw)
  exact ⟨U ⊓ V,⟨hu,hv⟩,iso_of_local _ _ fun x h => ⟨U,h.1,hi⟩,
    fun y hy => by_contra fun hn => hy.2 ⟨y,hn,rfl⟩⟩

theorem primeOutside {P : Prime X} {D : Divisor X} (h : D P = 0) : P.val ∉ support D := by
  intro hh
  obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp hh
  have hle : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hPQ
  have hne : P.val ≠ Q.val := fun e => Finsupp.mem_support_iff.mp hQ
    ((show P = Q from Subtype.ext e) ▸ h)
  have hc := Order.coheight_add_one_le (lt_iff_le_not_ge.mpr ⟨hle,fun e => hne
    ((Scheme.le_iff_specializes.mp e).antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩)
  rw [P.property,Q.property] at hc
  norm_num at hc

def ambientGood (A : Setup k n) (x : A.S.S) : Prop :=
  SNCAt A.L.divisor (A.ν.ι x) ∧ IsoAt A.smallMap.f (A.smallMap.f (A.ν.ι x)) ∧
    A.ν.ι x ∉ support A.P

theorem ambientOpen [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (A : Setup k n) :
    ∃ U : A.U.S.Opens, genericPoint A.U.S ∈ U ∧ IsIso (A.g.f ∣_ U) ∧
      ∀ x : A.S.S, A.g.f x ∈ U → ambientGood A x := by
  obtain ⟨V,hv,hv'⟩ := snc_at_prime hp A.normalX A.L A.L.divisor
  let P : Prime A.W := ⟨A.smallMap.f A.L.val,A.small A.L⟩
  obtain ⟨W,hw,hw'⟩ := A.smallMap.isoAtPrime A.normalW P
  let O := A.ν.ι ⁻¹ᵁ (V ⊓ A.smallMap.f ⁻¹ᵁ W ⊓ clearOpen A.P)
  have ho : genericPoint A.S.S ∈ O := by
    change A.ν.ι (genericPoint A.S.S) ∈ (V ⊓ A.smallMap.f ⁻¹ᵁ W ⊓ clearOpen A.P)
    rw [A.ν.generic]
    exact ⟨⟨hv,hw⟩,primeOutside A.Pavoids⟩
  obtain ⟨U,hu,hi,hle⟩ := shrinkIso A.g O ho
  refine ⟨U,hu,hi,fun x hx => ?_⟩
  have h : x ∈ O := hle hx
  exact ⟨hv' _ h.1.1,⟨W,h.1.2,hw'⟩,h.2⟩

def toBase (M : Envelope A) := compose A.g (compose M.r M.μ)

structure Base (M : Envelope A) (V : M.V.S.Opens) (U : A.U.S.Opens) where
  D : Divisor A.U
  f : A.U.F
  principal : Principal D f
  eff : 0 ≤ D
  reg : ∀ x ∈ clearOpen D, IsRegularLocalRing (A.U.S.presheaf.stalk x)
  sys : clearOpen D ≤ U
  iv : IsIso ((toBase M).f ∣_ clearOpen D)
  iz : IsIso ((compose A.g M.r).f ∣_ clearOpen D)
  isS : IsIso (A.g.f ∣_ clearOpen D)
  free : (toBase M).f ⁻¹ᵁ clearOpen D ≤ V
  bound : (compose A.g M.r).f ⁻¹ᵁ clearOpen D ≤ clearOpen M.ΔZ
  good : ∀ x : A.S.S, A.g.f x ∈ clearOpen D → ambientGood A x

theorem baseExists [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) [IsAffine A.U.S]
    (M : Envelope A) {V : M.V.S.Opens} (hv : genericPoint M.V.S ∈ V)
    {U : A.U.S.Opens} (hu : genericPoint A.U.S ∈ U) : Nonempty (Base M V U) := by
  obtain ⟨V',hv',hi,hvV⟩ := shrinkIso (toBase M) V hv
  obtain ⟨Z,hz,hi',hzZ⟩ := shrinkIso (compose A.g M.r) (clearOpen M.ΔZ)
    (Session3.genericOutside _)
  obtain ⟨S,hs,hi'',hsS⟩ := ambientOpen hp A
  have : LocallyOfFiniteType A.U.toSpec := by
    obtain ⟨m,i,_,_,e⟩ := A.U.quasiProjective
    rw [← e]
    infer_instance
  let R : A.U.S.Opens := ⟨_,(Scheme.isJ2_of_locallyOfFiniteType_over_field k
    A.U.toSpec).isOpen_regularLocus (𝟙 A.U.S)⟩
  have hr : genericPoint A.U.S ∈ R := inferInstanceAs (IsRegularLocalRing A.U.S.functionField)
  obtain ⟨D,f,hf,hd,h⟩ := shrink A.normalU (U ⊓ (V' ⊓ (Z ⊓ (S ⊓ R))))
    ⟨hu,hv',hz,hs,hr⟩
  exact ⟨⟨D,f,hf,hd,fun x hx => (h x hx).2.2.2.2,fun x hx => (h x hx).1,
    iso_of_local _ _ (fun x hx => ⟨V',(h x hx).2.1,hi⟩),
    iso_of_local _ _ (fun x hx => ⟨Z,(h x hx).2.2.1,hi'⟩),
    iso_of_local _ _ (fun x hx => ⟨S,(h x hx).2.2.2.1,hi''⟩),
    fun y hy => hvV (h _ hy).2.1,fun z he => hzZ (h _ he).2.2.1,
    fun x hx => hsS x (h _ hx).2.2.2.1⟩⟩

theorem frame (K : Divisor X) (hk : IsCanonical K)
    (hd : topologicalKrullDim X.S = n) : ∃ F : Frame X n, F.K = K := by
  obtain ⟨m,hm,w,hw,h⟩ := hk
  have eq : m = n := by exact_mod_cast hm.symm.trans hd
  subst m
  exact ⟨⟨hd,w,hw,K,h⟩,rfl⟩

end BCHM.Comparison.Refinement
end
