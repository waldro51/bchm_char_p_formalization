module

public import BCHM.Session4.ConeSteinGraph

/-!
The correspondence on the affinization of the total space has finite
geometric orbits. The morphism to an affine scheme used to prove this
is allowed to depend on the geometric base point.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
universe u
namespace BCHM.BPF.ConeStein
variable {k K : Type u} [Field k] [Field K] {E T P Y W Z : Scheme.{u}}

/-- On a geometric fibre the total space admits a proper map to an
affine scheme, supplied by the sections of the bundle on that fibre. -/
def FibreMaps (h : T ⟶ Y) : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ Y),
    ∃ (W Z : Scheme.{u}) (i : W ⟶ T) (l : W ⟶ Spec (.of K)) (q : W ⟶ Z),
      IsPullback i l h y ∧ IsAffine Z ∧ IsProper q

theorem point_toSpec {a a' : Spec (.of K) ⟶ E} (he : point a = point a') :
    a ≫ E.toSpecΓ = a' ≫ E.toSpecΓ := by
  rw [← specMap_point,← specMap_point,he]

/-- Two lifts of one point of the affinization have the same value
under any affine-valued map on the geometric fibre containing them. -/
private theorem sameValue [IsProper E.toSpecΓ] [GeometricallyConnected E.toSpecΓ]
    (v : E ⟶ T) (h : T ⟶ Y) [IsAffine Y]
    {y : Spec (.of K) ⟶ Y} {i : W ⟶ T} {l : W ⟶ Spec (.of K)}
    (hs : IsPullback i l h y) (q : W ⟶ Z) [IsAffine Z]
    {a a' : Spec (.of K) ⟶ E} (he : point a = point a')
    (r : Spec (.of K) ⟶ W) (hr : r ≫ i = a ≫ v) (hl : r ≫ l = 𝟙 _) :
    ∃ r' : Spec (.of K) ⟶ W, r' ≫ i = a' ≫ v ∧ r' ≫ l = 𝟙 _ ∧ r' ≫ q = r ≫ q := by
  let u := a ≫ E.toSpecΓ
  let H := pullback E.toSpecΓ u
  let m : H ⟶ E := pullback.fst _ _
  let n : H ⟶ Spec (.of K) := pullback.snd _ _
  have : ConnectedSpace H :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have hbase : a ≫ v ≫ h = y := by
    rw [← Category.assoc,← hr,Category.assoc,hs.w,← Category.assoc,hl,Category.id_comp]
  have hm : m ≫ E.toSpecΓ = n ≫ u := pullback.condition
  have hy : (m ≫ v) ≫ h = n ≫ y := by
    rw [Category.assoc,← hbase]
    apply (cancel_mono Y.toSpecΓ).mp
    rw [Category.assoc m (v ≫ h),Category.assoc n (a ≫ v ≫ h),
      Category.assoc a (v ≫ h),Scheme.toSpecΓ_naturality (v ≫ h),
      ← Category.assoc,hm]
    simp only [u,Category.assoc]
  let w := hs.lift (m ≫ v) n hy
  let s : Spec (.of K) ⟶ H := pullback.lift a (𝟙 _) (by simp [u])
  let s' : Spec (.of K) ⟶ H := pullback.lift a' (𝟙 _) (by simp [u,point_toSpec he])
  have sn : s ≫ n = 𝟙 _ := pullback.lift_snd _ _ _
  have sn' : s' ≫ n = 𝟙 _ := pullback.lift_snd _ _ _
  have sw : s ≫ w = r := by
    apply hs.hom_ext
    · rw [Category.assoc,hs.lift_fst,← Category.assoc,hr]
      exact congrArg (· ≫ v) (pullback.lift_fst _ _ _)
    · rw [Category.assoc,hs.lift_snd,hl,sn]
  refine ⟨s' ≫ w,?_,?_,?_⟩
  · rw [Category.assoc,hs.lift_fst,← Category.assoc]
    exact congrArg (· ≫ v) (pullback.lift_fst _ _ _)
  · rw [Category.assoc,hs.lift_snd,sn']
  · rw [← sw,Category.assoc,Category.assoc]
    exact image_eq n (w ≫ q) s' s sn' sn

/-- A whole orbit is contained in the image of a single proper fibre.
The affine-valued map need only be given on this one geometric fibre. -/
theorem finiteOrbits (b : P ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsAffine P]
    (f : E ⟶ P) [IsProper f] (v : E ⟶ T) [IsFinite v] [IsAffine Y]
    (h : T ⟶ Y) (hh : FibreMaps h) : (graph b f v).FiniteOrbits := by
  have := proper b f
  have := connected b f
  intro F _ _ x
  obtain ⟨a,ha⟩ := lift b f x
  have hx : point a = x := congrArg CommRingCat.Hom.hom ha
  let y := a ≫ v ≫ h
  obtain ⟨W,Z,i,l,q,hs,hZ,hq⟩ := hh y
  let r := hs.lift (a ≫ v) (𝟙 _) (by simp [y])
  let t := r ≫ q
  let p := pullback.snd v i ≫ q
  let m := pullback.fst p t ≫ pullback.fst v i
  let n := pullback.snd p t
  have aux (z : Γ(E,⊤) →+* F) (hz : (graph b f v).Path x z) :
      ∃ (c : Spec (.of F) ⟶ E) (s : Spec (.of F) ⟶ W),
        point c = z ∧ s ≫ i = c ≫ v ∧ s ≫ l = 𝟙 _ ∧ s ≫ q = t := by
    induction hz with
    | refl => exact ⟨a,r,hx,hs.lift_fst _ _ _,hs.lift_snd _ _ _,rfl⟩
    | tail _ e ih =>
      obtain ⟨c,s,hc,hsi,hsl,hsq⟩ := ih
      obtain ⟨d,d',hd,hc',hd'⟩ := (edge_iff b f v _ _).mp e
      obtain ⟨s',hi,hl,hq⟩ := sameValue v h hs q (hc.trans hc'.symm) s hsi hsl
      exact ⟨d',s',hd',hi.trans hd,hl,hq.trans hsq⟩
  refine (finitePointImage n m).subset ?_
  intro z hz
  obtain ⟨c,s,hc,hsi,hsl,hsq⟩ := aux z hz
  let d := pullback.lift c s hsi.symm
  have hd : d ≫ p = 𝟙 _ ≫ t := by
    unfold d p
    rw [pullback.lift_snd_assoc,hsq,Category.id_comp]
  refine ⟨pullback.lift d (𝟙 _) hd,pullback.lift_snd _ _ _,?_⟩
  unfold m d
  rw [pullback.lift_fst_assoc,pullback.lift_fst,hc]

end BCHM.BPF.ConeStein
end
