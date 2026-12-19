module

public import BCHM.Types.Graphs
public import BCHM.Dilution
import BCHM.Session2.DilutionDescent
import BCHM.Session3.AmpleModels
import BCHM.Session3.Frames
import BCHM.Session1.JetLength
import BCHM.Session4.DirAmple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! An effective rational representative of the anti-adjoint on the affine
base yields a crepant plt completion. We first perturb by twice the class,
then take the midpoint to preserve all strict discrepancy inequalities. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Completion
open Dilution
variable {k : Type u} [Field k] {X W Y : Variety k} {p : ℕ}
attribute [local instance] Variety.scalars

lemma free_ample (a : Modification X W) (hw : IsAffine W.S)
    (hx : IsNormal X.S) {D : Divisor X} (hd : RationalDiv D) (ha : Ample a.f D) :
    FreeRational D := by
  obtain ⟨m,hm,hA⟩ := Session3.Models.ampleMultiple hd ha
  obtain ⟨n,hn,hN⟩ := Directed.ample_multiple hx _ hA
  rw [← mul_smul] at hN
  let H := (n*m) • D
  have h (x : X.S) : ∃ f : X.F, IsSection H ⊤ 1 f ∧ GeneratesAt H 1 f x := by
    obtain ⟨f,hf,hg⟩ := hN.2 ⟨⊤,isAffineOpen_top _⟩ x trivial
    exact ⟨f,hf,hg⟩
  choose s hs hz V hv he using h
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (V x : Set X.S)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  let J := I.image s
  have hsub : (J : Set X.F) ⊆ {f | IsSection H ⊤ 1 f} := by
    intro f hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
    exact hs x
  refine ⟨n*m,⟨H,hN.1,Submodule.span k (J : Set X.F),Module.Finite.span_of_finite _ J.finite_toSet,
    fun f hf => Session1.section_span_mem hx H f (Submodule.span_mono hsub hf),?_⟩,
    Nat.mul_pos hn hm,rfl⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  exact ⟨s y,Submodule.subset_span (Finset.mem_image_of_mem s hy),hz y,V y,hxy,he y⟩

/-- The simultaneous average estimate of the dilution theorem, on a single
free system. No avoidance of further marked points is required. -/
private lemma twice_smooth [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hx : Smooth X.toSpec) {K B R H : Divisor X}
    (hr : ReducedSNC R) (hb : SubLC K B) (hle : B ≤ R) (hh : FreeRational H) :
    ∃ G : Divisor X, 0 ≤ G ∧ RationalDiv G ∧ QLinEq G ((2 : ℝ) • H) ∧ SubLC K (B+G) := by
  obtain ⟨m,M,hm,hM⟩ := hh
  obtain ⟨d,hdim,-⟩ := hb.1.2.1
  obtain ⟨b,hbp,hall⟩ :=
    simultaneousAverage hp hx hdim K R hb.1.2.1 hr (fun _ : Fin 1 => M)
  obtain ⟨r,N,hrp,hrb,he⟩ := averageMultiplicities m b hm hbp 2 (by norm_num)
  obtain ⟨D,hD,-,-,hbound⟩ := hall (fun _ => N)
  let S := ∑ j, D 0 j
  have hs : 0 ≤ S := Finset.sum_nonneg fun j _ => (hD 0 j).1
  obtain ⟨hq,hl⟩ := averagePrincipal M.D H M.cartier m hM N r hrp 2 he (D 0)
    (fun i => by obtain ⟨t,_,ht⟩ := (hD 0 i).2; exact ⟨t,ht⟩)
  have hr0 : 0 ≤ R := by
    intro P
    rcases hr.1 P with h | h <;> simp [h]
  have hcar := realCartierOnRegular hb.1.1 (fun x => (hr.2 x).1)
  have hpert := perturbByBound K B R S hb hle hr0 hs hcar b r hbp hrb (by
    intro T ht a E δ v hδ hv
    exact hbound T ht a E δ v hδ (by simpa only [Fin.sum_univ_one] using hv))
  refine ⟨(r:ℝ)⁻¹ • S,smul_nonneg (by positivity) hs,hq,⟨r,hrp,?_⟩,hpert.2.1⟩
  simpa only [Rat.cast_ofNat] using hl

lemma twice [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    {K B H : Divisor X} (hb : SubLC K B) (hh : FreeRational H) :
    ∃ J : Divisor X, 0 ≤ J ∧ RationalDiv J ∧ QLinEq J ((2 : ℝ) • H) ∧ SubLC K (B+J) := by
  obtain ⟨W,a,L,E,R,hsm,hsub,hlc,hpush,hpull,hle,_,hr⟩ := resolveBoundary hp hb.1 hb
  obtain ⟨m,M,hm,he⟩ := hh
  obtain ⟨A,ha,hca⟩ := M.cartier.pull hb.1.1 a
  have := M.finite
  obtain ⟨V,hv,hs,hf⟩ := pullSystem a hb.1.1 ha M.V M.sections M.free
  let D := (m:ℝ)⁻¹ • A
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have hfree : FreeRational D := by
    refine ⟨m,⟨A,hca,V,hv,hs,hf⟩,hm,?_⟩
    change A = m • ((m:ℝ)⁻¹ • A)
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hm0]
  have hde : (m:ℝ)⁻¹ • M.D = H := by
    rw [he,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm0]
  have hc : RCartier H := hde ▸ Session1.realSmul (Session1.realCartier M.cartier) (m:ℝ)⁻¹
  have hD : PullsTo a H D := by
    have h := scalePull ha (m:ℝ)⁻¹
    rwa [hde] at h
  obtain ⟨G,hg,hq,⟨r,hrp,hlin⟩,hsg⟩ := twice_smooth hp hsm hr hlc hle hfree
  obtain ⟨J,hj,hjq,hjl,hjc,hjp⟩ := descendRational hb.1.1 hsub.1
    (Session1.realSmul hc 2) (scalePull hD 2) hg hq r hrp hlin
  have hsub' : SubPair K (B+J) :=
    ⟨hb.1.1,hb.1.2.1,by rw [← add_assoc]; exact Session1.realAdd hb.1.2.2 hjc⟩
  have hp' : PullsTo a (K+(B+J)) (L+(E+G)) := by
    simpa [add_assoc] using pullbackLinear a _ _ _ _ hpull hjp 1
  exact ⟨J,hj,hjq,⟨r,hrp,hjl⟩,(subLcCrepant a hsub' hsg.1 hpush hp').mpr hsg⟩


private lemma unique_log [PerfectField k] {K B : Divisor X} (h : SubPair K B)
    {T : Variety k} (ht : IsNormal T.S) {a : Modification T X} {E : Prime T} {d e : ℝ}
    (hd : LogDiscrepancy a K B E d) (he : LogDiscrepancy a K B E e) : d = e := by
  obtain ⟨L,hL,hp,hq⟩ := hd
  obtain ⟨M,hM,hr,hs⟩ := he
  have heq := (canonicalLift a h.1 ht K h.2.1).unique ⟨hL,hp⟩ ⟨hM,hr⟩
  subst M
  exact sub_right_injective (hq.unique hs h.1)

private lemma halfway [IsAlgClosed k] {K C J : Divisor X} (hx : QFactorial X)
    (h : Plt K C) (hj : 0 ≤ J) (hl : SubLC K (C+J)) : Plt K (C+(1/2:ℝ) • J) := by
  have hs : SubPair K (C+(1/2:ℝ) • J) :=
    ⟨h.1.2.1.1,h.1.2.1.2.1,realCartierOfFactorial hx _⟩
  have H (T : Variety k) (ht : IsNormal T.S) (a : Modification T X) (E : Prime T) :
      ∃ d, LogDiscrepancy a K (C+(1/2:ℝ) • J) E d ∧ 0 ≤ d ∧
        (Order.coheight (a.f E.val) ≠ 1 → 0 < d) := by
    obtain ⟨r,hr,hr0⟩ := h.1.2.2 T ht a E
    obtain ⟨s,hs',hs0⟩ := hl.2 T ht a E
    have hr' := h.2 T ht a E
    refine ⟨(r+s)/2,?_,by linarith,fun hE => by linarith [hr' hE r hr]⟩
    obtain ⟨L,hL,hp,hq⟩ := hr
    obtain ⟨M,hM,hp',hq'⟩ := hs'
    have heq := (canonicalLift a hs.1 ht K hs.2.1).unique ⟨hL,hp⟩ ⟨hM,hp'⟩
    subst M
    have hz : PullbackCoeff a 0 E 0 :=
      ⟨⊤,0,0,0,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
    have hmid := (hz.add_smul hq (1/2)).add_smul hq' (1/2)
    rw [show (0 : Divisor X) + (1/2:ℝ) • (K+C) + (1/2:ℝ) • (K+(C+J)) =
      K+(C+(1/2:ℝ) • J) by module,
      show (0:ℝ) + 1/2 * (1 + L E - r) + 1/2 * (1 + L E - s) =
        1 + L E - (r+s)/2 by ring] at hmid
    exact ⟨L,hL,hp,hmid⟩
  refine ⟨⟨add_nonneg h.1.1 (smul_nonneg (by norm_num) hj),hs,fun T ht a E => ?_⟩,
    fun T ht a E hE d hd => ?_⟩
  · obtain ⟨d,hd,h0,-⟩ := H T ht a E
    exact ⟨d,hd,h0⟩
  · obtain ⟨e,he,-,he'⟩ := H T ht a E
    exact (unique_log hs ht hd he).symm ▸ he' hE

private lemma canonical_push [PerfectField k] (a : Modification X W)
    (hw : IsNormal W.S) (hx : IsNormal X.S) {K : Divisor X} (hk : IsCanonical K) :
    ∃ L : Divisor W, IsCanonical L ∧ PushesTo a K L := by
  obtain ⟨Z,hZ⟩ := canonicalExists W hw
  obtain ⟨Y,⟨hY,hp⟩,-⟩ := canonicalLift a hw hx Z hZ
  obtain ⟨u,hu⟩ := canonicalFrames hx K Y hk hY
  obtain ⟨t,rfl⟩ := a.pull.surjective u
  obtain ⟨F,hF,-⟩ := principalExists t ((map_ne_zero_iff _ a.pull.injective).mp hu.1)
  refine ⟨Z+F,hZ.changeFrame hF,fun P E he => ?_⟩
  have h := hu.2 E
  rw [Finsupp.sub_apply,hp P E he,a.ord_pull hw hx E P he] at h
  rw [Finsupp.add_apply,hF.2]
  linarith

/-- On a small modification every upstairs prime maps to a divisor.
Consequently all exceptional places downstairs are already exceptional
when their discrepancies are computed over the upstairs pair. -/
private lemma plt_small [IsAlgClosed k] (a : Modification X W) (ha : Small a)
    {L D : Divisor W} (hd : SubPair L D) (he : 0 ≤ D)
    {K B : Divisor X} (h : Plt K B) (hk : PushesTo a K L) (hg : PullsTo a (L+D) (K+B)) :
    Plt L D := by
  refine ⟨⟨he,(subLcCrepant a hd h.1.2.1 hk hg).mpr h.1.2⟩,?_⟩
  intro Y hy b E hE d hlog
  obtain ⟨T,c,e,ht,he⟩ := commonModel hd.1 a b
  let f := Resolution.compose a c
  have hf : e.f ≫ b.f = f.f := he.symm
  obtain ⟨F,hF,-⟩ := e.primeOver hy E
  have hex : Order.coheight (c.f F.val) ≠ 1 := by
    intro hcod
    apply hE
    have h' := ha ⟨c.f F.val,hcod⟩
    change Order.coheight ((c.f ≫ a.f) F.val) = 1 at h'
    rwa [he,Scheme.Hom.comp_apply,hF] at h'
  apply h.2 T ht c F hex d
  apply (crepantDiscrepancy a c f rfl ht L D K B hd h.1.2.1 hk hg F d).mpr
  obtain ⟨M,hM,hp,hq⟩ := hlog
  obtain ⟨N,⟨hN,hk'⟩,-⟩ := canonicalLift e hy ht M hM
  obtain ⟨G,hG,hcart,-⟩ := pullbackExists hd.1 hy b (L+D) hd.2.2
  obtain ⟨A,hA,-,hpush⟩ := pullbackExists hy ht e G hcart
  refine ⟨N,hN,PushesTo.compose hf hd.1 hy hp hk',?_⟩
  apply (pullCoeffComposite hf hd.1 hy hd.2.2 hG F _).mp
  rw [hk' E F hF,hq.unique (hG E) hd.1,← hpush E F hF]
  exact hA F

private lemma descend [IsAlgClosed k] (a : Modification X W) (ha : Small a)
    (hw : IsNormal W.S) {K C : Divisor X} (h : Plt K C)
    (m : ℕ) (hm : 0 < m) {f : X.F} (hf : Principal (m • (K+C)) f) :
    ∃ L D : Divisor W, Plt L D ∧ PushesTo a K L ∧ PushesTo a C D ∧
      PullsTo a (L+D) (K+C) ∧ LinEq (m • (L+D)) 0 := by
  have hx := h.1.2.1.1
  obtain ⟨L,hL,hk⟩ := canonical_push a hw hx h.1.2.1.2.1
  obtain ⟨D,hD,-⟩ := pushforwardUnique a hw hx C
  have he : 0 ≤ D := by
    intro P
    obtain ⟨E,hE,-⟩ := a.primeOver hw P
    rw [Finsupp.zero_apply,← hD P E hE]
    exact h.1.1 E
  obtain ⟨u,rfl⟩ := a.pull.surjective f
  have hu : Principal (m • (L+D)) u := by
    refine ⟨(map_ne_zero_iff _ a.pull.injective).mp hf.1,fun P => ?_⟩
    obtain ⟨E,hE,-⟩ := a.primeOver hw P
    have h' := hf.2 E
    rw [Finsupp.smul_apply,Finsupp.add_apply,hk P E hE,hD P E hE,a.ord_pull hw hx E P hE] at h'
    rwa [Finsupp.smul_apply,Finsupp.add_apply]
  have hc : Cartier (m • (L+D)) := fun _ => ⟨⊤,u,trivial,hu.1,fun P _ => hu.2 P⟩
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have hrc := Session1.realSmul (Session1.realCartier hc) (m:ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm0] at hrc
  have hd : SubPair L D := ⟨hw,hL,hrc⟩
  obtain ⟨A,hA,-,hp⟩ := pullbackExists hw hx a (L+D) hrc
  have heq : A = K+C := by
    ext E
    let P : Prime W := ⟨_,ha E⟩
    rw [hp P E rfl,Finsupp.add_apply,Finsupp.add_apply,hk P E rfl,hD P E rfl]
  subst A
  exact ⟨L,D,plt_small a ha hd he h hk hA,hk,hD,hA,u,by rwa [sub_zero]⟩


theorem complete [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (a : Modification X W) (hw : IsAffine W.S) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) :
    ∃ (G : Divisor X) (L Θ : Divisor W), 0 ≤ G ∧ RationalDiv G ∧ G S = 0 ∧
      Plt K (S.divisor+B+G) ∧ Plt L Θ ∧ PushesTo a K L ∧
      PushesTo a (S.divisor+B+G) Θ ∧ PullsTo a (L+Θ) (K+S.divisor+B+G) ∧
      ∃ m : ℕ, 0 < m ∧ LinEq (m • (L+Θ)) 0 := by
  obtain ⟨hx,hplt,hB,hs,-,ha,hcon,-,-,ham⟩ := h
  let C := S.divisor+B
  have hrat : RationalDiv (-(K+C)) := by
    intro E
    obtain ⟨_,_,_,_,hK⟩ := hplt.1.2.1.2.1
    obtain ⟨z,hz,-⟩ := hK E
    obtain ⟨q,hq⟩ := hB E
    refine ⟨-((z:ℚ) + ((if S = E then 1 else 0) + q)),?_⟩
    by_cases he : S = E <;> simp [C,hz,hq,Prime.divisor,he]
  have hfree := free_ample a hw hplt.1.2.1.1 hrat (by simpa [C,add_assoc] using ham)
  obtain ⟨J,hj,hjr,⟨m,hm,f,hf⟩,hl⟩ := twice hp hplt.1.2 hfree
  let G := (1/2:ℝ) • J
  have hg : 0 ≤ G := smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hj
  have hg0 : G S = 0 := by
    have h := hl.bound S
    simp [Prime.divisor,hs] at h
    unfold G
    rw [Finsupp.smul_apply,smul_eq_mul]
    linarith [show 0 ≤ J S from hj S]
  have hgr : RationalDiv G := by
    intro P
    obtain ⟨q,hq⟩ := hjr P
    exact ⟨1/2*q,by simp [G,hq]⟩
  have hplt' : Plt K (C+G) := halfway hx hplt hj hl
  have hf' : Principal ((2*m) • (K+(C+G))) f := by
    have heq : (2*m) • (K+(C+G)) = m • J - m • (2:ℝ) • (-(K+C)) := by
      simp only [G,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,Nat.cast_ofNat]
      module
    rw [heq]
    exact hf
  obtain ⟨L,D,hlD,hk',hd',hp',hlin⟩ := descend a ha hcon.2.1 hplt'
    (2*m) (by positivity) hf'
  refine ⟨G,L,D,hg,hgr,hg0,hplt',hlD,hk',hd',?_,2*m,by positivity,hlin⟩
  simpa only [C,add_assoc] using hp'

end BCHM.Graphs.Completion
end

