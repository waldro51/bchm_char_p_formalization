module

public import BCHM.Session4.SmallPerturb
public import BCHM.Session4.SmallSections
public import BCHM.Session4.DirSNC
public import BCHM.Session4.DirAmple
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Types.BasePointFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {K B : Divisor X} {L G : Divisor Y} {π : X.S ⟶ U.S}

private theorem pushSmallInjective (a : Modification Y X) (hs : Small a)
    {D : Divisor X} {H J : Divisor Y} (hh : PushesTo a H D) (hj : PushesTo a J D) : H = J :=
  Finsupp.ext fun E => (hh ⟨_,hs E⟩ E rfl).trans (hj ⟨_,hs E⟩ E rfl).symm

private theorem smallFloor (a : Modification Y X) (hs : Small a)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QCartier (BPF.Floor B))
    (h : PushesTo a G B) : PullsTo a (BPF.Floor B) (BPF.Floor G) := by
  obtain ⟨m,hm,hm'⟩ := hf
  have hr := realSmul (realCartier hm') (m:ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at hr
  obtain ⟨D,hD,_,hd⟩ := pullbackExists hx hy a _ hr
  have hg : PushesTo a (BPF.Floor G) (BPF.Floor B) := by
    intro P E he
    change (if G E = 1 then (1:ℝ) else 0) = if B P = 1 then 1 else 0
    rw [h P E he]
  rwa [pushSmallInjective a hs hd hg] at hD

theorem ampleMemberOnSmall {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hu : IsAffine U.S) (h : Dlt K B) {D : Divisor X} {J : Divisor Y} (hr : RationalDiv D)
    (ha : Ample π D) (a : Modification Y X) (hs : Small a)
    (hy : IsNormal Y.S) (hl : PushesTo a L K) (hG : Dlt L G)
    (hpull : PullsTo a (K+B) (L+G)) (hpJ : PullsTo a D J) (H : Divisor Y) (hh : Cartier H) :
    ∃ (m : ℕ) (F : Divisor Y), 0 ≤ F ∧ Cartier F ∧ LinEq F (-H + m • J) ∧
      ∀ (W : Variety k), IsNormal W.S → ∀ (r : Modification W Y)
      (E : Prime W), LogDiscrepancy r L G E 0 → r.f E.val ∉ support F := by
  have hx := h.1.2.1
  obtain ⟨u,hu',hA⟩ := ampleMultiple hr ha
  obtain ⟨v,hv,hg⟩ := Directed.ample_multiple hx.1 _ hA
  let A := v • u • D
  let A' := v • u • J
  have hpA : PullsTo a A A' := by
    simpa only [neg_one_smul,Nat.cast_smul_eq_nsmul ℝ] using
      pullsSmul a (pullsSmul a hpJ (u:ℝ)) (v:ℝ)
  have hA' := cartierPull a hx.1 hy hg.1 hpA
  have hpush := pullPush a hx.1 hy (realCartier hg.1) hpA
  obtain ⟨S,hS,hzero⟩ := zeroCentres hp h
  choose i hi using (Resolution.surjective a)
  have hreg (y) (hy : y ∈ S.image i) : IsRegularLocalRing (X.S.presheaf.stalk (a.f y)) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [hi]
    exact (hS x hx).1
  obtain ⟨n,F,hF,he,havoid⟩ := smallSections a hx.1 hy hs hu (natAmpleCartier hA hv) hg
    hA' hpush H hh (S.image i) hreg
  have hcart : Cartier F := by
    obtain ⟨s,hs'⟩ := he
    have hcn (r : ℕ) : Cartier (r • A') := by
      induction r with
      | zero => rw [zero_smul]; exact (restrict_zero (𝟙 Y.S)).1
      | succ n ih => rw [succ_nsmul]; exact cartier_add ih hA'
    simpa only [sub_add_cancel] using cartier_add (BPF.cartierPrincipal hs')
      (cartier_add (cartier_neg hh) (hcn n))
  refine ⟨n*(v*u),F,hF,hcart,by simpa only [mul_smul,A'] using he,?_⟩
  intro W hw r E hd
  have hz := hzero W hw (composeModification r a) E ((crepantDiscrepancy a r
    (composeModification r a) rfl hw K B L G hx hG.1.2.1 hl hpull E 0).mp hd)
  change a.f (r.f E.val) ∈ S at hz
  have hIso := smallIsoAt a hy hx.1 hs _ (.inr (hS _ hz).1)
  exact havoid _ (Finset.mem_image.mpr ⟨_,hz,(Directed.iso_injective a hIso (hi _)).symm⟩)

/-- The pullback of the negative adjoint is nef. Subtract a small rational
multiple of a member that misses the zero discrepancy centres, leaving
an ample class with the original reduced floor. -/
theorem smallNegative {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hu : IsAffine U.S) (h : Dlt K B) (hq : RationalDiv B)
    (hf : QCartier (BPF.Floor B)) (ha : Ample π (-(K+B)))
    (a : Modification Y X) (hs : Small a) (hy : IsNormal Y.S) (hfac : QFactorial Y) :
    ∃ L G : Divisor Y, PushesTo a L K ∧ RationalDiv G ∧ Dlt L G ∧
      PullsTo a (BPF.Floor B) (BPF.Floor G) ∧ Ample (a.f ≫ π) (-(L+G)) := by
  have hx := h.1.2.1
  have hpj : ProjectiveOver (a.f ≫ π) := ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,a.projective.2]⟩
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift a hx.1 hy K hx.2.1
  obtain ⟨D,hD,_,hd⟩ := pullbackExists hx.1 hy a _ hx.2.2
  let G := D-L
  have hpull : PullsTo a (K+B) (L+G) := by simpa [G] using hD
  have hg := Directed.dlt_small a hy hs h hL hl hpull
  have hpush : PushesTo a G B := by
    intro P E he
    simp [G,hd P E he,hl P E he]
  have hr : RationalDiv G := by
    intro E
    rw [hpush ⟨_,hs E⟩ E rfl]
    exact hq _
  have hn : Nef (a.f ≫ π) (-(L+G)) :=
    NV.nefAlong a hx.1 hy _ hpj _ hπ (𝟙 _) (Category.comp_id _) (nefOfAmple ha)
      (by simpa only [neg_one_smul] using pullsSmul a hpull (-1))
  obtain ⟨H,hH,_⟩ := effectiveAmple hy hpj
  have hrat : RationalDiv (-(K+B)) := by
    intro P
    obtain ⟨q,hq'⟩ := ratAdd (ratOfCanonical hx.2.1) hq P
    exact ⟨-q,by rw [Finsupp.neg_apply,hq',Rat.cast_neg]⟩
  obtain ⟨m,F,hF,hc,he,havoid⟩ := ampleMemberOnSmall hp hπ hu h hrat ha a hs hy hl hg hpull
    (J := -(L+G)) (by simpa only [neg_one_smul] using pullsSmul a hpull (-1)) H hH.1
  obtain ⟨t,ht,hlt⟩ := lcInterval hp hfac hg havoid
  obtain ⟨q,hq₀,hq₁⟩ := exists_rat_btwn (lt_min ht (show (0:ℝ) < 1 / ((m:ℝ)+1) by positivity))
  have hqt := hq₁.trans_le (min_le_left ..)
  have hqm : (q : ℝ) * m ≤ 1 := by
    have hlt' := (lt_div_iff₀ (by positivity : (0:ℝ) < (m:ℝ)+1)).mp (hq₁.trans_le (min_le_right ..))
    linarith
  have hqF : RationalDiv ((q : ℝ) • F) := by
    intro P
    obtain ⟨c,hc'⟩ := ratOfQC (D := F) ⟨1,one_pos,by simpa using hc⟩ P
    exact ⟨q*c,by rw [Finsupp.smul_apply,smul_eq_mul,hc',Rat.cast_mul]⟩
  refine ⟨L,G+(q:ℝ) • F,hl,ratAdd hr hqF,
    Directed.dlt_interior hfac hg hF hlt hq₀.le hqt,?_,?_⟩
  · have heq : BPF.Floor (G+(q:ℝ) • F) = BPF.Floor G := by
      ext P
      change (if (G+(q:ℝ) • F) P = 1 then (1:ℝ) else 0) = if G P = 1 then 1 else 0
      simp only [preserveUnits hg hF hq₀ hqt hlt P]
    rw [heq]
    exact smallFloor a hs hx.1 hy hf hpush
  · rw [← add_assoc,neg_add,← sub_eq_add_neg]
    exact ampleDifference hy hpj hn hH he hq₀ hqm

end BCHM.Session4
end
end
