module

public import BCHM.Session2.WallChartBase
import BCHM.Session2.WallSideSource
import BCHM.Session2.WallJets
import BCHM.Session2.WallPoint
import BCHM.Session2.WallPolar
import BCHM.Session2.Sections

/-! Lifting jets through the common residue field on the open bundle. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint.Coordinates
open Session3 Lattice
variable {k : Type u} [Field k] {X W Y Z S : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}
  {B : View R o Z}

variable (L : Coordinates G T ν) {π : L.chart.S ⟶ Z.S}


variable [IsAlgClosed k]

theorem sideLift (hc : Retained C) (hg : G.Valid) (A : Polar B C)
    (he : π (genericPoint L.chart.S) = B.E.val) (hπ : L.Leads B π)
    (x : L.chart.S) {d : ℕ} {t : Z.F} (ht : LocalEquation (d • A.P) (π x) t)
    {m e h : ℕ} (hd : d ∣ e) {g b : X.F} {v : G.G.F}
    (hg' : g ∈ Sections ((m + h * e) • C.P)) (hb : b ∈ Sections (e • C.P))
    (hr : G.reduces b v) (hv : GeneratesAt G.H e v (L.U.π (L.j x))) :
    Local (m • A.P) (π x) (B.move D (g/b^h)) := by
  have hu := L.denominator hc hg A he hπ x ht hd hb hr hv
  have hh := localMul (T.fromOld A hg' (π x)) (localPow hu h)
  rw [add_smul,mul_smul,smul_neg,add_neg_cancel_right] at hh
  rw [map_div₀,map_pow,div_eq_mul_inv,← inv_pow]
  exact hh

abbrev boxAt (hc : Retained C) (hg : G.Valid) (pos : 0 < slope D.ρ (F.v o.succ)) (A : Polar B C)
    (hp : ProjectiveOver π) (he : π (genericPoint L.chart.S) = B.E.val)
    (hπ : L.Leads B π) : WallBase Z := by
  have := D.affine
  have := B.affine
  have hbir (s : L.chart.F) : ∃ f : Z.F, RestrictsFunction π f s := by
    obtain ⟨t,rfl⟩ := L.field.surjective s
    obtain ⟨f,hf⟩ := ν.birational t
    obtain ⟨u,rfl⟩ := p.pull.surjective f
    exact ⟨_,hπ _ _ hf⟩
  exact ⟨B.affine,B.normal,B.E,A.P,A.integral,(A.avoids T.start).1,weight C (F.v o.succ),C.h,
    ⟨positiveAt C _ pos,C.positive⟩,A.regradeAt T.start pos,L.chart,L.chartNormal,
    π,hp,he,hbir,L.H₀,ampleChart L.U G.normal L.pol hg.2.2.1 hg.2.1 L.j
      (show L.j.opensRange = L.U.U₀ from Scheme.Opens.opensRange_ι _) π,
    L.upperLeading hc hg A hπ⟩

theorem jetTestAt (hc : Retained C) (hg : G.Valid) (pos : 0 < slope D.ρ (F.v o.succ)) (A : Polar B C)
    (hp : ProjectiveOver π) (he : π (genericPoint L.chart.S) = B.E.val)
    (hπ : L.Leads B π)
    (hindex : ∀ x : Z.S, Order.coheight x < 3 → ∃ (d : ℕ) (t : Z.F),
      0 < d ∧ LocalEquation (d • A.P) x t)
    {J : Prime X} {S' : Side C J} (W' : Cuts.Witness S' G G.H)
    (hoff : ∀ y : G.G.S, Order.coheight y ≤ 1 → W'.ν.ι y ∉ S'.I.support)
    {m : ℕ} (hpos : 0 < m) (hS : SourceWeight G S' m)
    {t : X.F} {M : Divisor X} (hm : C.x ∉ support M) (ht : Principal (J.divisor-M) t)
    {d : ℕ} (hd : ord (R.E o.castSucc) (p.pull t) = d) :
    (L.boxAt hc hg pos A hp he hπ).Jets m d := by
  have := B.affine
  obtain ⟨n,a,s,hs,hgen,hl⟩ := representatives W' hS hoff
  apply jets (L.boxAt hc hg pos A hp he hπ) hpos (L.openCartier hS.2.1)
    (fun i => L.constant (s i)) _ (fun i z => ∃ f, B.move D f = z ∧ Represents S' (a i) f)
  · rintro i _ ⟨f,rfl,hf⟩
    exact hπ _ _ (L.res (hf.reduce W' (hs i)))
  · rintro i _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg'⟩
    exact T.difference A hm ht hd hf hg'
  · intro x hx hE i
    obtain ⟨z,hz,hsmall⟩ := smallCenter L.chartNormal π B.E he hp L.U L.j
      (fun y => y.property) x hx hE
    obtain ⟨b,t,hb,ht⟩ := hindex x hx
    obtain ⟨e,h,g,w,v,hdiv,hg',hw,hr,hv,hrep⟩ := hl _ hsmall b hb i
    rw [← hz] at ht ⊢
    exact ⟨_,L.sideLift hc hg A he hπ z ht hdiv hg' hw hr hv,_,rfl,hrep⟩
  · intro y
    obtain ⟨i,hi⟩ := hgen (L.U.π (L.j y))
    exact ⟨i,L.liftGenerator hi⟩

end BCHM.Comparison.WallChart.Joint.Coordinates
end
