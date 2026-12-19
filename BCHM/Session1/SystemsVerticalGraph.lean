module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsVertical
public import BCHM.Session1.SystemsHorizontalMap
import BCHM.Session1.SystemsOpenRows
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsPlace
import BCHM.Session1.Linear
import BCHM.Session2.ResolutionOpen
import BCHM.Session2.ResolutionGraph
import BCHM.Session3.OpenModel
import BCHM.Session3.FlipPositivity
import BCHM.Session4.DirIso
import BCHM.Session4.ContractionIso
import BCHM.Session5.SteinBase
import BCHM.Session5.MovContractions
import BCHM.Divisors
import BCHM.Numerical
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Modifications in a program supported over one divisor of the base
can be compared by a graph which is itself unchanged on the complement. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Vertical
open Marked Session3.Open Session1
variable {k : Type u} [Field k] {U X Y Z T : Variety k} {π : X.S ⟶ U.S}
    {g : Y.S ⟶ U.S} {K B C : Divisor X} {S : Prime X} {O : U.S.Opens}
    {s t : Stage U} {v c : ℝ} {p : ℕ} [CharP k p]

private theorem isoLeft {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (V : C.Opens)
    (h : IsIso ((f ≫ g) ∣_ V)) (hg : IsIso (g ∣_ V)) :
    IsIso (f ∣_ g ⁻¹ᵁ V) := by
  rw [morphismRestrict_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f ∣_ g ⁻¹ᵁ V) (g ∣_ V) hg h

private theorem normalizes (a : Modification T Z) (hz : IsNormal Z.S)
    (V : Z.S.Opens) (hV : (V : Set Z.S).Nonempty) (ha : IsIso (a.f ∣_ V)) :
    ∃ (W : Variety k) (b : Modification W T), IsNormal W.S ∧ IsIso ((b.f ≫ a.f) ∣_ V) := by
  obtain ⟨W,b,hw,hfin⟩ := Resolution.normalization T
  let L := a.f ⁻¹ᵁ V
  obtain ⟨z,hz'⟩ := hV
  obtain ⟨y,hy⟩ := Resolution.surjective a z
  obtain ⟨x,hx⟩ := Resolution.surjective b y
  have hL : (L : Set T.S).Nonempty := ⟨y,show a.f y ∈ V from hy ▸ hz'⟩
  have hxL : (b.f ⁻¹ᵁ L : Set W.S).Nonempty :=
    ⟨x,show a.f (b.f x) ∈ V by rw [hx,hy];exact hz'⟩
  let A := openPart T L hL
  let i : A.S ⟶ Z.S := (a.f ∣_ V) ≫ V.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion ((a.f ∣_ V) ≫ V.ι))
  have : IsNormal L.toScheme := normalOpen i hz
  have : Nonempty L.toScheme := Set.nonempty_coe_sort.mpr hL
  have : Nonempty (b.f ⁻¹ᵁ L).toScheme := Set.nonempty_coe_sort.mpr hxL
  have := isIntegral_of_isOpenImmersion L.ι
  have := isIntegral_of_isOpenImmersion (b.f ⁻¹ᵁ L).ι
  have : AlgebraicGeometry.IsFinite (b.f ∣_ L) := inferInstance
  have hb := isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (b.birational.morphismRestrict L)
  exact ⟨W,b,hw,Resolution.restrict_comp b.f a.f V hb ha⟩

private theorem compareOpen (a : Modification X Z) (b : Modification Y Z) (hz : IsNormal Z.S)
    (V : Z.S.Opens) (hV : (V : Set Z.S).Nonempty)
    (ha : IsIso (a.f ∣_ V)) (hb : IsIso (b.f ∣_ V)) :
    ∃ (W : Variety k) (r : Modification W X) (q : Modification W Y),
      IsNormal W.S ∧ r.f ≫ a.f = q.f ≫ b.f ∧
      IsIso (r.f ∣_ a.f ⁻¹ᵁ V) ∧ IsIso (q.f ∣_ b.f ⁻¹ᵁ V) := by
  obtain ⟨T,u,v,he,hi⟩ := Resolution.graph a b
  have hu := Resolution.restrict_graph a b u v he hi V hb
  obtain ⟨W,h,hw,h₁⟩ := normalizes (Resolution.compose a u) hz V hV
    (Resolution.restrict_comp u.f a.f V hu ha)
  have hcomm : (h.f ≫ u.f) ≫ a.f = (h.f ≫ v.f) ≫ b.f := by
    rw [Category.assoc,Category.assoc,he]
  change IsIso ((h.f ≫ u.f ≫ a.f) ∣_ V) at h₁
  rw [← Category.assoc] at h₁
  exact ⟨W,Resolution.compose u h,Resolution.compose v h,hw,hcomm,
    isoLeft _ a.f V h₁ ha,isoLeft (h.f ≫ v.f) b.f V (by rwa [← hcomm]) hb⟩

section
variable [IsAlgClosed k]

theorem isoOff {A : Divisor X} (f : X.S ⟶ Z.S) (hf : Contraction f)
    (hx : IsNormal X.S) (ha : Ample f A) (V : Z.S.Opens) (hV : (V : Set Z.S).Nonempty)
    (h : ∀ R : Prime X, f R.val ∈ V → A R = 0) : IsIso (f ∣_ V) := by
  obtain ⟨z,hz⟩ := hV
  have hV : (V : Set Z.S).Nonempty := ⟨z,hz⟩
  obtain ⟨x,hx'⟩ := hf.2.2.1 z
  have hX : ((f ⁻¹ᵁ V) : Set X.S).Nonempty := ⟨x,show f x ∈ V from hx'.symm ▸ hz⟩
  let X' := openPart X (f ⁻¹ᵁ V) hX
  let Z' := openPart Z V hV
  let i : X'.S ⟶ X.S := (f ⁻¹ᵁ V).ι
  let j : Z'.S ⟶ Z.S := V.ι
  let q : X'.S ⟶ Z'.S := f ∣_ V
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (f ⁻¹ᵁ V).ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion V.ι)
  have hq : Contraction q := contractionOpen hf V hV hX
  have hy : IsNormal X'.S := normalOpen i hx
  have hcomm : i ≫ f = q ≫ j := (morphismRestrict_ι f V).symm
  have hr : Set.range i = f ⁻¹' Set.range j := by
    change Set.range (⇑(f ⁻¹ᵁ V).ι) = f ⁻¹' Set.range (⇑V.ι)
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    rfl
  have hb := Session3.Open.ample i j hcomm hr ha
  have hz : divisor i A = 0 := by
    ext R
    exact h (prime i R) R.val.property
  rw [hz] at hb
  have hid := NV.contractionOfModification (Resolution.identity X') hy
  change IsIso q
  refine Session4.isoOfVertical hq hid hq.1 (Category.id_comp _) (fun C hv => ?_)
  exact ((degree_zero hy C).not_gt (NV.amplePositiveDegree hy C hb hv)).elim

private theorem isoWall (w : Wall s t v) {R : Prime s.X}
    (hc : 0 < c) (h : NumEq s.π s.D (-(c • R.divisor))) (hf : Contraction s.π)
    (hO : genericPoint U.S ∈ O) (hR : s.π R.val ∉ O) :
    IsIso (w.f.f ∣_ w.q ⁻¹ᵁ O) ∧ IsIso (w.g.f ∣_ w.q ⁻¹ᵁ O) ∧
    (((w.q ⁻¹ᵁ O) : Set w.Z.S).Nonempty) := by
  have hx := s.pair.1.2.1.1
  have hr := realCartierOfFactorial s.fac
  have hnum : NumEq w.f.f (-s.D) (c • R.divisor) := by
    refine ⟨hr _,fun C hv => ?_⟩
    have h₀ := h.2 C (fun x y => by rw [← w.left]; exact congrArg w.q (hv x y))
    rw [show -s.D-c • R.divisor = -(s.D-(-(c • R.divisor))) by abel]
    simpa only [neg_one_smul] using (degree_smul hx C h.1 (-1)).trans (by rw [h₀,mul_zero])
  have ha := lowerAmple hx w.f.projective w.neg (hr _) hnum
  obtain ⟨x,he⟩ := hf.2.2.1 (genericPoint U.S)
  have hv : ((w.q ⁻¹ᵁ O) : Set w.Z.S).Nonempty :=
    ⟨w.f.f x,show (w.f.f ≫ w.q) x ∈ O by rw [w.left,he]; exact hO⟩
  have he' : IsIso (w.f.f ∣_ w.q ⁻¹ᵁ O) := by
    apply isoOff w.f.f w.cf hx ha _ hv
    intro P hP
    change (w.f.f ≫ w.q) P.val ∈ O at hP
    rw [w.left] at hP
    have hne : R ≠ P := by rintro rfl; exact hR hP
    simp [Prime.divisor,hne]
  exact ⟨he',Resolution.iso_of_local w.g.f _ (fun z hz =>
    Directed.iso_other w z ⟨_,hz,he'⟩),hv⟩

end

/-- Horizontal coefficients are recorded on a comparison over the
punctured base. Coefficients at remaining vertical primes are immaterial. -/
def Comparison (π : X.S ⟶ U.S) (O : U.S.Opens) (C : Divisor X)
    {Y : Variety k} (g : Y.S ⟶ U.S) (F : Divisor Y) : Prop :=
  ∃ (W : Variety k) (a : Modification W X) (b : Modification W Y),
    IsNormal W.S ∧ a.f ≫ π = b.f ≫ g ∧ IsIso (a.f ∣_ π ⁻¹ᵁ O) ∧ IsIso (b.f ∣_ g ⁻¹ᵁ O) ∧
    ∀ (E : Prime W) (P : Prime X) (Q : Prime Y), Horizontal g Q →
      a.f E.val = P.val → b.f E.val = Q.val → F Q = C P

set_option maxHeartbeats 900000 in
theorem compareNext {G : Divisor s.X} {F : Divisor t.X}
    (w : Wall s t v) (hO : genericPoint U.S ∈ O)
    (hV : ((w.q ⁻¹ᵁ O) : Set w.Z.S).Nonempty)
    (hf : IsIso (w.f.f ∣_ w.q ⁻¹ᵁ O)) (hg : IsIso (w.g.f ∣_ w.q ⁻¹ᵁ O))
    (h : Comparison π O C s.π G) (htr : TransformsTo (wallMap w) G F) :
    Comparison π O C t.π F := by
  obtain ⟨T,a,b,hT,he,ha,hb,hh⟩ := h
  have hθ : IsIso ((b.f ≫ w.f.f) ∣_ w.q ⁻¹ᵁ O) :=
    Resolution.restrict_comp b.f w.f.f _ (show IsIso (b.f ∣_ (w.f.f ≫ w.q) ⁻¹ᵁ O) by rwa [w.left]) hf
  obtain ⟨W,r,d,hW,hd,hr,hi⟩ :=
    compareOpen (Resolution.compose w.f b) w.g w.cf.2.1 _ hV hθ hg
  change r.f ≫ b.f ≫ w.f.f = d.f ≫ w.g.f at hd
  change IsIso (r.f ∣_ (b.f ≫ w.f.f) ⁻¹ᵁ w.q ⁻¹ᵁ O) at hr
  change IsIso (r.f ∣_ ((b.f ≫ w.f.f) ≫ w.q) ⁻¹ᵁ O) at hr
  rw [Category.assoc,w.left] at hr
  change IsIso (r.f ∣_ b.f ⁻¹ᵁ s.π ⁻¹ᵁ O) at hr
  change IsIso (d.f ∣_ (w.g.f ≫ w.q) ⁻¹ᵁ O) at hi
  rw [w.right] at hi
  refine ⟨W,Resolution.compose a r,d,hW,?_,?_,hi,?_⟩
  · change (r.f ≫ a.f) ≫ π = d.f ≫ t.π
    rw [Category.assoc,he,← w.left,← w.right,← Category.assoc b.f,← Category.assoc,
      hd,Category.assoc]
  · exact Resolution.restrict_comp _ _ _ (show IsIso (r.f ∣_ (a.f ≫ π) ⁻¹ᵁ O) by rwa [he]) ha
  intro E P Q hQ heP heQ
  have he' : w.f.f (b.f (r.f E.val)) = w.g.f Q.val := by
    change (r.f ≫ b.f ≫ w.f.f) E.val = _
    rw [hd,Scheme.Hom.comp_apply,heQ]
  have hgen : s.π (b.f (r.f E.val)) = genericPoint U.S := by
    rw [← w.left,Scheme.Hom.comp_apply,he',← Scheme.Hom.comp_apply,w.right]; exact hQ
  have hO' : b.f (r.f E.val) ∈ s.π ⁻¹ᵁ O := show s.π _ ∈ O from hgen.symm ▸ hO
  have hp : Order.coheight (b.f (r.f E.val)) = 1 := by
    rw [HorizontalMap.overOpen _ _ hb _ hO',HorizontalMap.overOpen _ _ hr _ hO',E.property]
  let A : Prime s.X := ⟨_,hp⟩
  let L : Prime T := ⟨r.f E.val,by
    rw [HorizontalMap.overOpen _ _ hr _ hO',E.property]⟩
  obtain ⟨E',hE'⟩ := (w.b.primeOver t.pair.1.2.1.1 Q).exists
  have hA : w.a.f E'.val = A.val := by
    refine Eq.symm (HorizontalMap.overUnique _ _ hf _ _ ?_ ?_)
    · change (w.f.f ≫ w.q) A.val ∈ O
      rw [w.left];exact hO'
    rw [← Scheme.Hom.comp_apply w.a.f,w.comm,Scheme.Hom.comp_apply,hE']
    exact he'
  exact (htr E' A Q hA hE').trans (hh L P A hgen heP rfl)

section
variable [IsAlgClosed k] [CharP k p] {J F H : Divisor Y} {R : Prime Y} {D : Prime U}

set_option maxHeartbeats 1200000 in
theorem reduceVertical (hp : p.Prime) (hr : InRange p Y)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim Y.S ≤ n₀) (hf : Contraction g)
    (hq : QFactorial Y) (hft : FanoType g) (hc : Completion g J F)
    (hD : g R.val = D.val) (hR : F R = 1)
    (hH : BaseTwist g H) (hle : R.divisor ≤ H) (hsup : ∀ P : Prime Y, H P ≠ 0 → g P.val ∈ D.locus)
    (hO : (O : Set U.S) = D.locusᶜ) (h : Comparison π O C g F) :
    ∃ (Y : Variety k) (g : Y.S ⟶ U.S) (J G : Divisor Y) (S : Prime Y),
      Contraction g ∧ QFactorial Y ∧ FanoType g ∧ g ⁻¹' D.locus = S.locus ∧
      QRel g S.divisor 0 ∧ (∀ P, ¬Horizontal g P → G P = 0) ∧
      Comparison π O C g G ∧ LC J (S.divisor+G) := by
  have hO' : genericPoint U.S ∈ O := by
    change genericPoint U.S ∈ (O : Set U.S)
    rw [hO]
    intro hη
    have he := ((specializes_iff_mem_closure.mpr hη).antisymm (genericPoint_specializes _)).eq
    have h := D.property
    rw [he,show Order.coheight (genericPoint U.S) = 0 from Order.coheight_top _] at h
    exact zero_ne_one h
  let A (Z : Variety k) (f : Z.S ⟶ U.S) (L : Divisor Z) (P : Prime Z) :=
    f P.val = D.val ∧ ∃ T, Completion f L T ∧ T P = 1 ∧ Comparison π O C f T
  have hs : ∀ P : Prime Y, H P ≠ 0 → g R.val ⤳ g P.val := by
    rw [hD]
    exact fun P hP => specializes_iff_mem_closure.mpr (hsup P hP)
  have hi : A Y g J R := ⟨hD,F,hc,hR,h⟩
  have step {s t : Stage U} {u : ℝ} (w : Wall s t u) {P : Prime s.X} {Q : Prime t.X}
      {c : ℝ} (hc : 0 < c) (hn : NumEq s.π s.D (-(c • P.divisor))) (hf : Contraction s.π)
      (ht : TransformsTo (wallMap w) P.divisor Q.divisor) (he : t.π Q.val = s.π P.val)
      (hi : A s.X s.π s.K P) : A t.X t.π t.K Q := by
    obtain ⟨hP,G,hG,h₁,h₂⟩ := hi
    obtain ⟨L,hL,_⟩ := transformUnique s.pair.1.2.1.1 (wallMap w) G
    refine ⟨he.trans hP,L,transportedCompletion (wallMap w) hf t.fac t.pair.1.2.1.2.1
      w.canonical hL hG,?_,?_⟩
    · obtain ⟨E,Z,ha,hb⟩ := lifted (wallMap w) Q
      have hZ : P = Z := by
        by_contra h'
        have hh := ht E Z Q ha hb
        simp [Prime.divisor,h'] at hh
      rw [hL E Z Q ha hb,← hZ,h₁]
    have hmiss : s.π P.val ∉ O := by
      change s.π P.val ∉ (O : Set U.S)
      rw [hP,hO]
      exact fun h => h (subset_closure (Set.mem_singleton _))
    obtain ⟨h₃,h₄,h₅⟩ := isoWall w hc hn hf hO' hmiss
    exact compareNext w hO' h₅ h₃ h₄ h₂ hL
  obtain ⟨Z,f,L,P,hf',hq',hft',hD',ht,hP,G,hG,h₁,h₂⟩ :=
    verticalProgram hp hr pr hd₀ hf hq hc.2.1.2.1.2.1 hft hH hle hs A hi step
  rw [hD] at hD'
  let B := G.filter (Horizontal f)
  have hp' := (verticalPoint hf' (D := D) hD').2
  have hne : 0 ≤ B := by
    intro T
    by_cases h : Horizontal f T
    · simpa [B,h] using hG.2.1.1 T
    simp [B,h]
  refine ⟨Z,f,L,B,P,hf',hq',hft',hD',ht,fun T hT => by simp [B,hT],?_,
    Computing.lowerLC hG.2.1 hq' (add_nonneg (primeNN P) hne) ?_⟩
  · obtain ⟨W,a,b,hw,he,ha,hb,hh⟩ := h₂
    refine ⟨W,a,b,hw,he,ha,hb,fun E A Q hQ h₁ h₂ => ?_⟩
    simp [B,hQ,hh E A Q hQ h₁ h₂]
  intro T
  by_cases e : P = T
  · subst T
    simp [Prime.divisor,B,hp',h₁]
  by_cases hv : Horizontal f T
  · simp [Prime.divisor,e,B,hv]
  simpa [Prime.divisor,e,B,hv] using hG.2.1.1 T

end

end BCHM.Bounded.Vertical
end
