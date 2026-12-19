module

public import BCHM.Session4.ConeSeparate
public import BCHM.Session4.ConeSteinZero
public import BCHM.Session4.ConeCoefficient
public import BCHM.Session4.ConeGenerators
public import BCHM.Session4.FiniteDescentProblem

/-! Finite descent with fibrewise semiampleness. A function on the total
space separating a vector from zero has a positive-degree coefficient
nonzero at the base point. The degree need not be the same at all points. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF

variable {k K : Type u} [Field k] [Field K] {X Y N : Scheme.{u}}

private theorem projFiniteType (L : Line X) : LocallyOfFiniteType L.proj := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Line.Cone.data L).toGlueData.openCover
  intro i
  change L.I at i
  change LocallyOfFiniteType (L.chart i ≫ L.proj)
  rw [L.chart_proj]
  unfold Line.Cone.proj Line.Cone.base Line.Cone.Piece
  infer_instance

private theorem vectorUnit {W : Scheme.{u}} (q r : Spec (.of K) ⟶ W)
    (a : Γ(W,⊤)) (hq : ConeStein.point q a ≠ 0) (hr : ConeStein.point r a = 0)
    (z : Spec (.of K)) :
    IsUnit ((Spec (.of K)).presheaf.germ ⊤ z trivial (q.appTop a - r.appTop a)) := by
  apply IsUnit.map
  let e := Scheme.ΓSpecIso (.of K)
  have he : IsUnit (e.hom (q.appTop a - r.appTop a)) := by
    rw [map_sub]
    change IsUnit (ConeStein.point q a - ConeStein.point r a)
    rw [hr,sub_zero]
    exact isUnit_iff_ne_zero.mpr hq
  have h := he.map e.inv.hom
  change IsUnit (e.inv (e.hom _)) at h
  rwa [← CommRingCat.comp_apply,Iso.hom_inv_id,ConcreteCategory.id_apply] at h

private theorem pointOver (x : X) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (y : Spec (.of K) ⟶ X),
      ∀ z, y z = x := by
  let F := X.residueField x
  let K := AlgebraicClosure F
  refine ⟨K,inferInstance,inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ X.fromSpecResidueField x,?_⟩
  intro z
  exact Scheme.fromSpecResidueField_apply x _

set_option maxHeartbeats 1000000 in
theorem affineFiniteDescent {p : ℕ} [CharP k p] (hp : p.Prime) : AffineFiniteDescent k := by
  intro X Y N b _ _ π _ L h g _ hg hgen
  obtain ⟨ι,_,m,hm,s,hs⟩ := L.generatorsUpstairs π g hgen
  let H := L.pull g
  let f := H.coordinates s (g ≫ π)
  let v := L.mapTotal g
  let q := 𝔸(ι; Y) ↘ Y
  have : IsProper f := H.properEval s (g ≫ π) hm hs
  have : Surjective g := ⟨hg⟩
  have : AlgebraicGeometry.IsFinite v := MorphismProperty.of_isPullback
    (L.mapTotalPullback g).flip (inferInstance : AlgebraicGeometry.IsFinite g)
  have : Surjective v := MorphismProperty.of_isPullback
    (L.mapTotalPullback g).flip (inferInstance : Surjective g)
  have := projFiniteType L
  have hcomm : v ≫ (L.proj ≫ π) ≫ b = f ≫ q ≫ b := by
    have hpv : v ≫ L.proj = H.proj ≫ g := (L.mapTotalPullback g).w
    have hpf : f ≫ q = H.proj ≫ g ≫ π := H.coordinates_proj s _
    rw [← Category.assoc f,hpf,Category.assoc,Category.assoc,
      ← Category.assoc v,hpv,Category.assoc,Category.assoc g]
  have hfib : ConeStein.FibreMaps (L.proj ≫ π) :=
    fun y => L.properCoordinatesAt π h y
  have : LocallyOfFiniteType q := by unfold q; infer_instance
  have : IsAffine 𝔸(ι; Y) := by infer_instance
  have hZ : (ConeStein.graph (q ≫ b) f v).Stable (H.zeroIdeal s) :=
    L.zeroIdeal_stable g s hm hs (q ≫ b) f
  apply L.ofPointwise π
  intro x
  obtain ⟨K,_,_,y,hy⟩ := pointOver x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, L.V i from by rw [L.cover]; trivial)
  have hw (z : Spec (.of K)) : y z ∈ L.V i := hy z ▸ hi
  let c := L.atVector i y hw 1
  let d := L.atVector i y hw 0
  obtain ⟨a,ha,ha'⟩ := ConeStein.separate hp (q ≫ b) f v ((L.proj ≫ π) ≫ b) hcomm
    (L.proj ≫ π) hfib _ hZ c d
    (fun r hr ht => L.not_zeroVector_atVector_one i y hw (by
      rw [← show r ≫ L.mapTotal g = L.atVector i y hw 1 from hr]
      exact (L.zeroIdeal_mapTotal_iff g s hm hs r).mp ht))
    (fun r hr => (L.zeroIdeal_mapTotal_iff g s hm hs r).mpr (by
      rw [show r ≫ L.mapTotal g = L.atVector i y hw 0 from hr]
      exact L.zeroVector_atVector i y hw))
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨n,hn,hn'⟩ := L.exists_nonzero_coefficient a y i hw 1 z (vectorUnit c d a ha ha' z)
  exact ⟨n,hn,L.coefficient a n,by rwa [hy] at hn'⟩

end BCHM.BPF
end
