module

public import BCHM.Session2.WallProjection
public import BCHM.Session2.WallLift
public import BCHM.Session2.WallJets
public import BCHM.Session2.WallTransport

/-! A single old generating system works on the first wall for every
regular fan. Its degree and the common Cartier denominator are fixed
before choosing the fan. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {B : View R i Y} {S : Side C D.S} {G : Cut C}

theorem initialWeight (C : Crossing D) {S : Side C D.S} (hs : S.Valid) :
    ∃ n : ℕ, 0 < n ∧ Cartier (n • C.P) ∧ CommonSections S.H n := by
  have := D.affine
  have hP : IntegralDiv C.P := by
    intro P
    obtain ⟨a,ha⟩ := primeIntegral D.S P
    have h := C.divt.2 P
    rw [Finsupp.sub_apply,ha] at h
    exact ⟨a - ord P C.t,by rw [Int.cast_sub]; linarith⟩
  obtain ⟨d,hd,hc⟩ := D.factorial C.P hP
  obtain ⟨n,hn,hg⟩ := finiteSpans hs.2.1 hs.1
  exact ⟨n*d,Nat.mul_pos hn hd,by rw [mul_smul];exact cartierNat hc _,
    hg _ (dvd_mul_right _ _)⟩

abbrev initialBase [IsAlgClosed k] (A : Polar B C) (a : InitialMap C R p)
    (hi : i.val = 0) (pos : 0 ≤ D.ρ) (M : Marked S G)
    (π : S.T.S ⟶ Y.S) (hp : ProjectiveOver π) (he : π (genericPoint S.T.S) = B.E.val)
    (hf : π ≫ B.π = S.π)
    (hr : ∀ (f : X.F) (s : S.U.F), RestrictsFunction S.ν.ι f s ↔
      RestrictsFunction π (B.move D f) (S.field s)) : WallBase Y := by
  have hbir (s : S.T.F) : ∃ f : Y.F, RestrictsFunction π f s := by
    obtain ⟨t,rfl⟩ := S.field.surjective s
    obtain ⟨f,hf⟩ := S.ν.birational t
    exact ⟨_,(hr _ _).mp hf⟩
  have hu (l : ℤ) (f : Y.F) (s : S.T.F) (h : f ∈ Sections (l • A.P))
      (ht : RestrictsFunction π f s) : s ∈ Sections (l • S.H) := by
    obtain ⟨g,rfl⟩ := (B.move D).surjective f
    obtain ⟨b,rfl⟩ := S.field.surjective s
    exact upper A a hi M h ((hr _ _).mpr ht)
  exact ⟨B.affine,B.normal,B.E,A.P,A.integral,(A.avoids a).1,weight C (F.v i.succ),C.h,⟨positiveAt C _ (slopeNext F i pos),C.positive⟩,
      A.regradeAt a (slopeNext F i pos),S.T,S.normal,π,hp,he,hbir,S.H,
      ⟨M.valid.1,ampleProject S.normal hp S.projective hf M.valid.2.1⟩,hu⟩

theorem firstJet [IsAlgClosed k] (A : Polar B C) (a : InitialMap C R p)
    (hi : i.val = 0) (pos : 0 ≤ D.ρ) (M : Marked S G)
    (hl : ∀ (x : X.S), D.S.val ⤳ x → Order.coheight x = 2 → ∀ b : S.U.F,
      (∀ Q : Prime S.U, S.ν.ι Q.val = x → 0 ≤ ord Q b) → b ∈ LocalImage S.ν 0 x)
    {n : ℕ} (hn : 0 < n) (hc : Cartier (n • C.P)) (hg : CommonSections S.H n) :
    ∃ H : WallBase Y, H.E = B.E ∧ H.d = weight C (F.v i.succ) ∧
      H.e = C.h ∧ H.Jets n 1 := by
  have := D.affine
  obtain ⟨π,hp,he,hf,hr⟩ := projection A a hi M
  let H := initialBase A a hi pos M π hp he hf hr
  refine ⟨H,rfl,rfl,rfl,?_⟩
  obtain ⟨hc',l,g,hg,hgen⟩ := hg
  apply jetsOne H hn hc' g hgen
  intro y hy hE j
  have hy' := imageHeight B hp (by rw [hf]; exact S.projective) he y hy hE
  obtain ⟨x,hx,hxs,ht⟩ := transport A a hi y hy' hE
  obtain ⟨s,hs⟩ := S.field.surjective (g j)
  obtain ⟨f,hf,hr'⟩ := oldLift M.valid hn hc hl x hx hxs s (by rw [hs]; exact hg j)
  exact ⟨_,ht n f hf,hs ▸ (hr _ _).mp hr'⟩

theorem weightBound (C : Crossing D) (pos : 0 < D.ρ) (v : Ray) : v.1 ≤ weight C v := by
  rw [C.slope] at pos
  have h : (0 : ℚ) < C.h := Nat.cast_pos.mpr C.positive
  have hl := (lt_div_iff₀ h).mp pos
  rw [zero_mul] at hl
  have hl' : 0 < C.l := by exact_mod_cast hl
  apply Int.ofNat_le.mp
  rw [weight,Int.toNat_of_nonneg (add_nonneg (by positivity) (by positivity))]
  exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (by positivity) (by omega))

end BCHM.Comparison.WallChart
end
