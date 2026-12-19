module

public import BCHM.Session2.ChartSystems
public import BCHM.Session2.DilutionStrata
import BCHM.Session2.ResolutionOpen
import BCHM.Session3.Crossings
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! First principalize the two ideals, preserving their regular complement.
Resolve the reduced inverse image of the prime in a second step. This
separates preservation of a strict crossing point from any openness
theorem for the set of strict crossing points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution
variable {k : Type u} [Field k] {X Y Z : Variety k}

theorem strictPrime {L : Prime X} {x : X.S} (hm : x ∈ L.locus)
    (hs : SNCAt L.divisor x) : StrictAt X.S (Closeds.closure {L.val}) x := by
  obtain ⟨hr,n,t,hd,ht,j,_,he⟩ := hs
  have hl : L.divisor L ≠ 0 := by simp [Prime.divisor]
  let q := j ⟨L,hl,hm⟩
  have hreg := Dilution.paramQuotient hd t ht {q}
  rw [Finset.coe_singleton,Set.image_singleton] at hreg
  have he' := Dilution.branchStalk L (specializes_iff_mem_closure.mpr hm) (t q)
    (he ⟨L,hl,hm⟩)
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  refine ⟨hr,⟨U,hU⟩,hx,n,t,{q},hd,ht,?_⟩
  rw [Finset.prod_singleton]
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx] at he'
  exact he'

theorem isoOver (a : Modification Y X) (b : Modification Z Y) {x : X.S}
    (ha : IsoAt a.f x) (hb : ∀ y, a.f y = x → IsoAt b.f y) :
    IsoAt (b.f ≫ a.f) x := by
  obtain ⟨U,hx,hi⟩ := ha
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let W : Y.S.Opens := ⟨{y | IsoAt b.f y},isOpen_iff_forall_mem_open.mpr (by
    rintro y ⟨V,hy,hV⟩
    exact ⟨V,fun t ht => ⟨V,ht,hV⟩,V.isOpen,hy⟩)⟩
  let V : X.S.Opens := ⟨_,(a.f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hv : x ∈ V := by
    rintro ⟨y,hy,e⟩
    exact hy (hb y e)
  refine ⟨U ⊓ V,⟨hx,hv⟩,restrict_comp _ _ _
    (iso_of_local _ _ ?_) (iso_of_local _ _ fun t ht => ⟨U,ht.1,hi⟩)⟩
  intro y hy
  exact show y ∈ W from Classical.byContradiction fun hn => hy.2 ⟨y,hn,rfl⟩

structure Resolved (L : Prime X) (I J : X.S.IdealSheafData) where
  Y : Variety k
  g : Modification Y X
  normal : IsNormal Y.S
  snc : ∀ y, StrictAt Y.S ((Closeds.closure {L.val}).preimage g.f.continuous) y
  left : ∀ y, InvertibleAt (I.comap g.f) y
  right : ∀ y, InvertibleAt (J.comap g.f) y
  iso : ∀ x ∈ L.locus, SNCAt L.divisor x → x ∉ I.support → x ∉ J.support → IsoAt g.f x
  E : Divisor Y
  cartier : Cartier E
  eff : 0 ≤ E
  ample : Ample g.f (-E)
  exc : ∀ Q, E Q ≠ 0 ↔ Exceptional g Q

theorem resolve [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (L : Prime X) (I J : X.S.IdealSheafData)
    (hI : L.val ∉ I.support) (hJ : L.val ∉ J.support) :
    Nonempty (Resolved L I J) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨n,i,_,_,hi⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  have : LocallyOfFiniteType X.toSpec := by rw [← hi]; infer_instance
  have hopen := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  let U : X.S.Opens := ⟨_,hopen⟩
  let V := U ⊓ I.support.compl ⊓ J.support.compl
  have hn (K : X.S.IdealSheafData) (h : K ∈ ({I,J} : Finset _)) : L.val ∉ K.support := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact hI
    · exact hJ
  let M : Markings X := ⟨∅,by simp,{I,J},fun K h e => hn K h (by rw [e];trivial),∅,∅,by simp⟩
  have hm : M.closedUnion = I.support ⊔ J.support := by
    simp [M,Markings.closedUnion,Finset.sup_insert]
  have hv : M.GoodOn V := by
    refine ⟨fun x h => strictAway ?_ h.1.1,?_,by simp [M],by simp [M]⟩
    · rw [hm]
      exact fun h' => h'.elim h.1.2 h.2
    · intro K h x hx
      apply Refinement.offIdeal
      simp only [M,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hx.1.2
      · exact hx.2
  obtain ⟨T,a,ha,ht,_,_,hids,⟨_,_,_,hs⟩,D,hc,he,hpD,hD⟩ := simultaneousResolution hr hx M V hv
  have hreg (y : T.S) := (hs y).1
  let C := (Closeds.closure {L.val}).preimage a.f.continuous
  have hC : C ≠ ⊤ := by
    intro e
    obtain ⟨t,ht'⟩ := Resolution.surjective a (genericPoint X.S)
    have h : a.f t ∈ L.locus := show t ∈ C by rw [e];trivial
    rw [ht'] at h
    apply Session3.genericOutside L.divisor
    exact Set.mem_iUnion₂.mpr ⟨L,by simp [Prime.divisor],h⟩
  obtain ⟨_,Y,b,_,_,hstrict,hib⟩ := strictLogResolution hr T C hC (fun t _ => hreg t)
  let g := compose a b
  have hreg' (y : Y.S) := (hstrict y).1
  obtain ⟨E,hc',he',ha',hs'⟩ := compositePolarization hx a b g rfl hreg hreg' D hc he hpD
    (fun Q hQ => (hD Q).mp (Finsupp.mem_support_iff.mp hQ))
  have hid (K) (hk : K ∈ M.ideals) : ∀ y, InvertibleAt (K.comap g.f) y := by
    change ∀ y, InvertibleAt (K.comap (b.f ≫ a.f)) y
    rw [Scheme.IdealSheafData.comap_comp]
    exact invertible_pull b _ (hids K hk)
  refine ⟨⟨Y,g,normal_of_regular hreg',hstrict,hid I (by simp [M]),hid J (by simp [M]),
    ?_,E,hc',he',ha',hs'⟩⟩
  intro x hm hx hi hj
  have hv : x ∈ V := ⟨⟨hx.1,hi⟩,hj⟩
  apply isoOver a b ⟨V,hv,ha⟩
  rintro y rfl
  exact hib y (strictRestrict a.f V ha (fun _ _ => Iff.rfl) y hv (strictPrime hm hx))

end BCHM.Comparison.Ambient
end
