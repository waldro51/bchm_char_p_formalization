module
public import BCHM.Types.Comparison
public import BCHM.Types.BasePointFree
import BCHM.Session2.Sections
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Geometry of the normalized two-floor cut. An intersection of two floor
components on the normalization would yield a smaller stratum of a pair
whose only two floor components already contain either one. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.CrossingLocal
variable {k : Type u} [Field k] {X Y V : Variety k}

theorem primeSpecializes {P Q : Prime X} (h : P.val ⤳ Q.val) : P = Q := by
  by_contra hne
  have hlt : Q.val < P.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
    (fun h' => hne (Subtype.ext (h.antisymm (Scheme.le_iff_specializes.mp h')).eq))
  have := Order.coheight_add_one_le hlt
  rw [P.property,Q.property] at this
  norm_num at this

private theorem stratumAt (Θ : Divisor Y) (P Q : Prime Y)
    (hP : Θ P = 1) (hQ : Θ Q = 1) (x : Y.S) (hx : x ∈ P.locus ∩ Q.locus) :
    ∃ Z, Stratum Θ Z ∧ Z ⊆ P.locus ∩ Q.locus := by
  let I := P.locus ∩ Q.locus
  let A := irreducibleComponent (⟨x,hx⟩ : I)
  let Z := Subtype.val '' A
  have hz : Z ⊆ I := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  refine ⟨Z,⟨{P,Q},Finset.insert_nonempty _ _,?_,
    isIrreducible_irreducibleComponent.image _ continuous_subtypeVal.continuousOn,?_,?_⟩,hz⟩
  · simp [hP,hQ]
  · intro R hR
    simp only [Finset.mem_insert,Finset.mem_singleton] at hR
    rcases hR with rfl|rfl
    · exact fun _ h => (hz h).1
    exact fun _ h => (hz h).2
  · intro T ht ht' h
    have hi : T ⊆ I := fun _ he => ⟨ht' P (by simp) he,ht' Q (by simp) he⟩
    have : IrreducibleSpace T := isIrreducible_iff_irreducibleSpace.mp ht
    let f : T → I := fun t => ⟨t.val,hi t.property⟩
    have hcont : Continuous f := continuous_subtypeVal.subtype_mk _
    have hsub : A ⊆ f '' Set.univ := fun y hy =>
      ⟨⟨y.val,h ⟨y,hy,rfl⟩⟩,Set.mem_univ _,rfl⟩
    have he := eq_irreducibleComponent
      ((IrreducibleSpace.isIrreducible_univ T).image f hcont.continuousOn).2 hsub
    exact fun y hy => ⟨f ⟨y,hy⟩,he.le ⟨_,Set.mem_univ _,rfl⟩,rfl⟩

theorem floorLocus (D : TwoFloors X V) :
    FloorLocus (D.A.divisor + D.B) = D.A.locus := by
  ext x
  constructor
  · intro hx
    obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hx
    have he : D.A = P := by
      by_contra hn
      exact (D.floor.2.2.2 P).ne (by simpa [Prime.divisor,hn] using hP)
    rwa [he]
  · exact fun h => Set.mem_iUnion₂.mpr ⟨D.A,by simp [Prime.divisor,D.floor.2.2.1],h⟩

theorem disjoint (D : TwoFloors X V) (ν : Y.S ⟶ X.S) (hi : Function.Injective ν)
    (hr : Set.range ν = D.S.locus) (Θ : Divisor Y)
    (hs : ∀ Z, Stratum Θ Z → Stratum (D.S.divisor + (D.A.divisor+D.B)) (ν '' Z))
    (hf : FloorLocus Θ = ν ⁻¹' D.A.locus)
    (P Q : Prime Y) (hP : Θ P = 1) (hQ : Θ Q = 1)
    (x : Y.S) (hp : x ∈ P.locus) (hq : x ∈ Q.locus) : P = Q := by
  obtain ⟨Z,hZ,h⟩ := stratumAt Θ P Q hP hQ x ⟨hp,hq⟩
  obtain ⟨J,_,hJ,_,_,hmax⟩ := hs Z hZ
  have hr' (R : Prime X) (hR : R ∈ J) : ν '' P.locus ⊆ R.locus := by
    rintro _ ⟨y,hy,rfl⟩
    by_cases hS : D.S = R
    · rw [← hS,← hr]
      exact Set.mem_range_self _
    by_cases hA : D.A = R
    · rw [← hA]
      exact show y ∈ ν ⁻¹' D.A.locus by rw [← hf]; exact Set.mem_iUnion₂.mpr ⟨P,hP,hy⟩
    exact False.elim ((D.floor.2.2.2 R).ne (by simpa [Prime.divisor,hS,hA] using hJ R hR))
  have hle : ν '' P.locus ⊆ ν '' Z :=
    hmax _ (isIrreducible_singleton.closure.image _ ν.continuous.continuousOn)
      hr' (Set.image_mono (h.trans Set.inter_subset_left))
  obtain ⟨y,hy,e⟩ := hle ⟨P.val,subset_closure (Set.mem_singleton _),rfl⟩
  have hh := (h hy).2
  rw [hi e] at hh
  exact (primeSpecializes (specializes_iff_mem_closure.mpr hh)).symm

theorem floorCartier (Θ G : Divisor Y) (hq : QCartier G)
    (h : ∀ P : Prime Y, 0 ≤ G P ∧ (0 < G P ↔ Θ P = 1))
    (hd : ∀ P Q : Prime Y, Θ P = 1 → Θ Q = 1 → ∀ x : Y.S,
      x ∈ P.locus → x ∈ Q.locus → P = Q) : QCartier (BPF.Floor Θ) := by
  obtain ⟨n,hn,hG⟩ := hq
  choose l hl using integralOfCartier hG
  have hl' (P : Prime Y) (hp : P ∈ G.support) : 0 < l P := by
    have hp' := lt_of_le_of_ne (h P).1 (Finsupp.mem_support_iff.mp hp).symm
    have he : (0 : ℝ) < l P := by rw [← hl]; simp [nsmul_eq_mul,hn,hp']
    exact_mod_cast he
  let r := ∏ P ∈ G.support, (l P).toNat
  have hr : 0 < r := Finset.prod_pos fun P hp => by have h := hl' P hp; omega
  have hz (P : Prime Y) (hp : P ∉ G.support) : G P = 0 ∧ BPF.Floor Θ P = 0 := by
    have ho := Finsupp.notMem_support_iff.mp hp
    have ht : Θ P ≠ 1 := fun e => ((h P).2.mpr e).ne' ho
    exact ⟨ho,by simp [BPF.Floor,ht]⟩
  refine ⟨r,hr,fun y => ?_⟩
  by_cases hy : y ∈ support G
  · obtain ⟨P,hp,hPy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem (fun R : Prime Y => (l R).toNat) hp
    let Z := ⋃ Q ∈ G.support.erase P, Q.locus
    have hclosed : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have ht (R : Prime Y) (hr : R ∈ G.support) : Θ R = 1 :=
      (h R).2.mp (lt_of_le_of_ne (h R).1 (Finsupp.mem_support_iff.mp hr).symm)
    have hyv : y ∈ Zᶜ := by
      intro hy'
      obtain ⟨Q,hQ,hyQ⟩ := Set.mem_iUnion₂.mp hy'
      obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hQ
      exact hne (hd Q P (ht _ hq) (ht _ hp) y hyQ hPy)
    obtain ⟨U,t,hu,ht',he⟩ := cartierNat hG c y
    refine ⟨U ⊓ ⟨Zᶜ,hclosed.isOpen_compl⟩,t,⟨hu,hyv⟩,ht',fun Q hQ => ?_⟩
    rw [← he Q hQ.1]
    by_cases hq : Q ∈ G.support
    · have hh : Q = P := by
        by_contra e
        exact hQ.2 (Set.mem_iUnion₂.mpr ⟨Q,Finset.mem_erase.mpr ⟨e,hq⟩,subset_closure rfl⟩)
      subst Q
      unfold r
      rw [Finsupp.nsmul_apply,Finsupp.nsmul_apply,hl,hc]
      have hc' : ((l P).toNat : ℝ) = (l P : ℝ) := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (hl' P hp).le]
      simp [BPF.Floor,ht _ hp,nsmul_eq_mul,hc',mul_comm]
    simp [(hz Q hq).1,(hz Q hq).2]
  have hcl : IsClosed (support G) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨(support G)ᶜ,hcl.isOpen_compl⟩,1,hy,one_ne_zero,fun P hp => ?_⟩
  have he : P ∉ G.support := fun hP =>
    hp (Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure rfl⟩)
  simp [(hz P he).2,ord]

theorem uniqueCut (D : TwoFloors X V) (ν : Y.S ⟶ X.S)
    (hr : Set.range ν = D.S.locus) (hc : IsClosedMap ν)
    (Θ : Divisor Y) (hf : FloorLocus Θ = ν ⁻¹' D.A.locus)
    (hd : ∀ P Q : Prime Y, Θ P = 1 → Θ Q = 1 → ∀ x : Y.S,
      x ∈ P.locus → x ∈ Q.locus → P = Q)
    (he : ∀ P : Prime Y, Order.coheight (ν P.val) = 2)
    (y : V.S) (hs : D.f.f ⁻¹' {y} ⊆ D.S.locus) (ha : y ∈ D.f.f '' D.A.locus)
    (h : IsPreconnected (FloorLocus Θ ∩ (ν ≫ D.f.f) ⁻¹' {y})) :
    ∃ U : V.S.Opens, y ∈ U ∧ IsAffineOpen U ∧ ∃ x : X.S, Order.coheight x = 2 ∧
      D.f.f x ∈ U ∧ x ∈ D.S.locus ∩ D.A.locus ∧
      ∀ t : X.S, D.f.f t ∈ U → t ∈ D.S.locus ∩ D.A.locus → x ⤳ t := by
  obtain ⟨x,hx,e⟩ := ha
  have hxS := hs (show x ∈ D.f.f ⁻¹' {y} from e)
  rw [← hr] at hxS
  obtain ⟨z,rfl⟩ := hxS
  have hz : z ∈ FloorLocus Θ := by rw [hf]; exact hx
  obtain ⟨P,hp,hz'⟩ := Set.mem_iUnion₂.mp hz
  let J := (Θ.support.erase P).filter fun Q => Θ Q = 1
  let Z := ⋃ Q ∈ J, Q.locus
  have hZ : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hJ (Q : Prime Y) (hq : Θ Q = 1) (hne : Q ≠ P) : Q ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hne,Finsupp.mem_support_iff.mpr (by rw [hq]; exact one_ne_zero)⟩,hq⟩
  have hsub : FloorLocus Θ ⊆ P.locus ∪ Z := by
    intro t ht
    obtain ⟨Q,hq,ht'⟩ := Set.mem_iUnion₂.mp ht
    by_cases hq' : Q = P
    · exact .inl (hq' ▸ ht')
    exact .inr (Set.mem_iUnion₂.mpr ⟨Q,hJ Q hq hq',ht'⟩)
  have hν := isProper_of_isProjectiveMorphism _ D.f.projective.1
  have hτ : IsClosedMap (ν ≫ D.f.f) := D.f.f.isClosedMap.comp hc
  have hy : y ∈ ((ν ≫ D.f.f) '' Z)ᶜ := by
    rintro ⟨w,hw,e'⟩
    obtain ⟨Q,hq,hw'⟩ := Set.mem_iUnion₂.mp hw
    have hwΘ : w ∈ FloorLocus Θ :=
      Set.mem_iUnion₂.mpr ⟨Q,(Finset.mem_filter.mp hq).2,hw'⟩
    obtain ⟨u,_,hu,hu'⟩ := isPreconnected_closed_iff.mp h _ _ isClosed_closure hZ
      (Set.inter_subset_left.trans hsub) ⟨z,⟨hz,e⟩,hz'⟩ ⟨w,⟨hwΘ,e'⟩,hw⟩
    obtain ⟨R,hr,huR⟩ := Set.mem_iUnion₂.mp hu'
    obtain ⟨hr',hr''⟩ := Finset.mem_filter.mp hr
    exact (Finset.mem_erase.mp hr').1 (hd R P hr'' hp u huR hu)
  obtain ⟨_,⟨U,hU,rfl⟩,hyU,hU'⟩ :=
    V.S.isBasis_affineOpens.exists_subset_of_mem_open hy (hτ _ hZ).isOpen_compl
  have hη : P.val ∈ FloorLocus Θ := Set.mem_iUnion₂.mpr ⟨P,hp,subset_closure rfl⟩
  rw [hf] at hη
  refine ⟨U,hyU,hU,ν P.val,he P,?_,⟨by rw [← hr]; exact Set.mem_range_self _,hη⟩,?_⟩
  · exact ((specializes_iff_mem_closure.mpr hz').map (ν ≫ D.f.f).continuous).mem_open
      U.isOpen (show D.f.f (ν z) ∈ U from e.symm ▸ hyU)
  · rintro t ht ⟨hS,hA⟩
    rw [← hr] at hS
    obtain ⟨w,rfl⟩ := hS
    rcases hsub (show w ∈ FloorLocus Θ from (by rw [hf]; exact hA)) with hw|hw
    · exact (specializes_iff_mem_closure.mpr hw).map ν.continuous
    exact False.elim (hU' ht ⟨w,hw,rfl⟩)

end BCHM.Comparison.CrossingLocal
end
end
