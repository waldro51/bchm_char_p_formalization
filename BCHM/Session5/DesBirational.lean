module

public import BCHM.Session5.DesAbsolute
public import BCHM.Session5.DesTwist
import BCHM.Session5.DesArithmetic
import BCHM.Session1.BoundedAmple
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! A birational mixed-degree inequality from two moving sections.
The overlap of their multiples is bounded downstairs where the base
locus has no divisorial component. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open BB Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X T : Variety k}

lemma pullAlg (a : Modification T X) : ∃ e : X.F ≃ₐ[k] T.F, ∀ s, e s = a.pull s := by
  letI := a.pull.toRingHom.toAlgebra
  have hc : Standard.Compat a.f := fun x u => (a.pull_stalk x u).symm
  exact ⟨AlgEquiv.ofCommutes a.pull (hc.scalar a.projective.2),fun _ => rfl⟩

lemma sectionsUp (hx : IsNormal X.S) (a : Modification T X)
    {D : Divisor X} {H : Divisor T} (h : PullsTo a D H)
    {s : X.F} (hs : IsSection D ⊤ 1 s) : IsSection H ⊤ 1 (a.pull s) := by
  by_cases hz : s = 0
  · exact Or.inl (by rw [hz,map_zero])
  obtain ⟨Q,hQ,_⟩ := principalExists s hz
  obtain ⟨P,hP,_⟩ := principalExists (a.pull s) ((map_ne_zero _).mpr hz)
  have hp : PullsTo a Q P := fun F => by
    rw [hP.2]
    exact EquationOn.pullCoeff (V := ⊤) ⟨hz,fun E _ => hQ.2 E⟩ a F trivial
  have hD : 0 ≤ Q+D := by
    intro E
    rw [Finsupp.add_apply,hQ.2]
    exact (sectionOrder hz).mp hs E
  have hH := pullbackLinear a _ _ _ _ hp h 1
  rw [one_smul,one_smul] at hH
  apply (sectionOrder ((map_ne_zero a.pull).mpr hz)).mpr
  intro F
  rw [← hP.2]
  exact (hH F).nonneg hx hD

lemma twoSections (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification T X) (ht : IsNormal T.S) (hq : IsHProjective T.toSpec)
    (D B : Divisor X) (A G : Divisor T) (hA : PullsTo a D A)
    (s t : X.F) (hs : s ≠ 0) (hr : t ≠ 0)
    (hs' : IsSection G ⊤ 1 (a.pull s)) (hr' : IsSection G ⊤ 1 (a.pull t))
    (h : ∀ P : Prime X, (ord P s : ℝ) + B P = 0 ∨ (ord P t : ℝ) + B P = 0) :
    hZero D + hZero D ≤ hZero (A+G) + hZero (D-B) := by
  obtain ⟨e,he⟩ := pullAlg a
  let L := sectionSpace hx D
  let U := Units.mulLeftLinearEquiv k X.F (Units.mk0 s hs)
  let V := Units.mulLeftLinearEquiv k X.F (Units.mk0 t hr)
  let Z := Units.mulLeftLinearEquiv k X.F (Units.mk0 (s*t) (mul_ne_zero hs hr))
  let H := (sectionSpace ht (A+G)).map e.symm.toLinearMap
  have : Module.Finite k L := finiteSections hx hp _
  have : Module.Finite k (sectionSpace hx (D-B)) := finiteSections hx hp _
  have : Module.Finite k (sectionSpace ht (A+G)) := finiteSections ht hq _
  have hsec (x y : X.F) (hx' : x ∈ L) (h' : IsSection G ⊤ 1 (a.pull y)) : y*x ∈ H := by
    refine ⟨e (y*x),?_,e.symm_apply_apply _⟩
    rw [he,map_mul]
    change IsSection _ ⊤ 1 _
    by_cases hz : a.pull y = 0
    · exact Or.inl (by rw [hz,zero_mul])
    by_cases hz' : a.pull x = 0
    · exact Or.inl (by rw [hz',mul_zero])
    apply (sectionOrder (mul_ne_zero hz hz')).mpr
    intro P
    have hu := (sectionOrder hz').mp (sectionsUp hx a hA hx') P
    have hv := (sectionOrder hz).mp h' P
    simp only [ord,Scheme.ord_mul hz hz',Int.cast_add,Finsupp.add_apply] at *
    linarith
  have hsup : L.map U.toLinearMap ⊔ L.map V.toLinearMap ≤ H := by
    apply sup_le
    · rintro _ ⟨x,hx,rfl⟩
      exact hsec x s hx hs'
    rintro _ ⟨x,hx,rfl⟩
    exact hsec x t hx hr'
  have hinf : L.map U.toLinearMap ⊓ L.map V.toLinearMap ≤
      (sectionSpace hx (D-B)).map Z.toLinearMap := by
    rintro z ⟨⟨x,hx',he⟩,⟨y,hy',he'⟩⟩
    let u := Z.symm z
    have hu : s*t*u = z := Z.apply_symm_apply z
    refine ⟨u,?_,hu⟩
    by_cases hz : u = 0
    · exact Or.inl hz
    have hf : IsSection D ⊤ 1 (s*u) := by
      rw [show s*u = y by
        apply mul_left_cancel₀ hr
        rw [← mul_assoc,mul_comm t s,hu]
        exact he'.symm]
      exact hy'
    have hg : IsSection D ⊤ 1 (t*u) := by
      rw [show t*u = x by
        apply mul_left_cancel₀ hs
        rw [← mul_assoc,hu]
        exact he.symm]
      exact hx'
    apply (sectionOrder hz).mpr
    intro P
    have hf' := (sectionOrder (mul_ne_zero hs hz)).mp hf P
    have hg' := (sectionOrder (mul_ne_zero hr hz)).mp hg P
    rw [Finsupp.sub_apply]
    specialize h P
    simp only [ord,Scheme.ord_mul hs hz,Scheme.ord_mul hr hz,Int.cast_add] at h hf' hg' ⊢
    rcases h with h|h <;> linarith
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq (L.map U.toLinearMap) (L.map V.toLinearMap)
  have hle := Nat.add_le_add (Submodule.finrank_mono hsup) (Submodule.finrank_mono hinf)
  unfold H at hle
  rw [hrank,U.finrank_map_eq,V.finrank_map_eq,e.symm.toLinearEquiv.finrank_map_eq,
    Z.finrank_map_eq] at hle
  simpa only [hZero_eq hx,hZero_eq ht,L] using hle

variable {A K G : Divisor T} {D H B : Divisor X} {n : ℕ}

private lemma absAddNef (ht : IsNormal T.S) (ha : AbsAmple K) (hb : AbsNef A) (m : ℕ) :
    AbsAmple (m • A + K) := by
  obtain ⟨U,π,hi,hπ,h⟩ := ha
  have hn := (nefCurveCriterion π hπ ht _ (realSmul hb.1 (m:ℝ))).mpr (by
    intro C _
    rw [degree_smul ht C hb.1]
    exact mul_nonneg (Nat.cast_nonneg _) (hb.2 C))
  refine ⟨U,π,hi,hπ,?_⟩
  simpa only [one_smul,Nat.cast_smul_eq_nsmul] using hn.2 K h 1 one_pos

lemma compareUpper (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification T X) (ht : IsNormal T.S) (hq : IsHProjective T.toSpec)
    (hA : PullsTo a H A) (hh : AbsAmple H) (K : Divisor T) :
    ∃ c : ℕ, ∀ (m j : ℕ), hZero (j • (m • A + K)) ≤ hZero (j • ((m+c) • H)) := by
  choose F hF using fun Q => liftPrime a hx Q
  have hf : Function.Injective F := fun i l h => Subtype.ext
    ((hF i).symm.trans ((congrArg (fun E => a.f E.val) h).trans (hF l)))
  let E : Divisor X := Finsupp.comapDomain F K hf.injOn
  obtain ⟨c,s,hs,h⟩ := (Bounded.ampleDominates hx hh E).exists
  obtain ⟨e,he⟩ := pullAlg a
  refine ⟨c,fun m j => ?_⟩
  let w := Units.mulLeftLinearEquiv k X.F (Units.mk0 (s^j) (pow_ne_zero _ hs))
  let L := e.symm.toLinearEquiv.trans w
  let R := sectionSpace hx (j • ((m+c) • H))
  let S := sectionSpace ht (j • (m • A + K))
  have hle : S.map L.toLinearMap ≤ R := by
    rintro _ ⟨x,hx',rfl⟩
    by_cases hz : x = 0
    · simp [hz]
    let t := e.symm x
    have ht' : t ≠ 0 := (map_ne_zero _).mpr hz
    apply (sectionOrder (mul_ne_zero (pow_ne_zero j hs) ht')).mpr
    intro Q
    have hq := (sectionOrder (D := j • (m • A + K)) hz).mp hx' (F Q)
    have ho := Resolution.ord_pull a hx (F Q).val (by rw [hF,Q.property]) t
    unfold t at ho
    rw [← he,e.apply_symm_apply,hF] at ho
    have h₀ := h Q
    unfold E at h₀
    rw [Finsupp.comapDomain_apply] at h₀
    simp only [Finsupp.smul_apply,Finsupp.add_apply,nsmul_eq_mul,pullPush a hx hA Q (F Q) (hF Q),ord,
      ho] at hq
    simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_add,ord,Scheme.ord_mul
      (pow_ne_zero _ hs) ht',Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    unfold ord at h₀
    linarith only [hq,mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have : Module.Finite k R := finiteSections hx hp _
  have h₁ := Submodule.finrank_mono hle
  rw [L.finrank_map_eq] at h₁
  simpa only [hZero_eq hx,hZero_eq ht,S,R] using h₁

lemma valueShift (I : IntersectionForm T (n+1)) (ha : RCartier A) (hk : RCartier K) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 (((n+1:ℕ):ℝ) * q I K A)) ∧
      ∀ m : ℕ, 0 < m → I.value (fun _ => m • A + K) =
        (m:ℝ)^(n+1) * (I.value (fun _ => A) + (m:ℝ)⁻¹ * g m) := by
  obtain ⟨f,hf,h₀,h⟩ := expandTop I hk ha
  have hlim : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨_,h₀ ▸ (hf.tendsto 0).comp hlim,fun m hm => ?_⟩
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have he : m • A + K = (m:ℝ) • (A + (m:ℝ)⁻¹ • K) := by
    rw [smul_add,smul_inv_smul₀ hm',Nat.cast_smul_eq_nsmul]
  rw [he,scaleTop I (realAdd ha (realSmul hk _)),h]
  rfl

lemma topUpper (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification T X) (ht : IsNormal T.S) (hq : IsHProjective T.toSpec)
    (I : IntersectionForm T (n+1)) (J : IntersectionForm X (n+1))
    (hA : PullsTo a H A) (hh : AbsAmple H) (ch : Cartier H)
    (ha : AbsNef A) (ca : Cartier A) (hk : AbsAmple K) (ck : Cartier K) :
    I.value (fun _ => A) ≤ J.value (fun _ => H) := by
  obtain ⟨c,hc⟩ := compareUpper hx hp a ht hq hA hh K
  obtain ⟨u,hu,hᵤ⟩ := valueShift I ha.1 (realCartier ck)
  obtain ⟨v,hv,hᵥ⟩ := valueShift J (realCartier ch) (realCartier (cartierNat ch c))
  have hlim : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hI := (tendsto_const_nhds (x := I.value fun _ => A)).add (hlim.mul hu)
  have hJ := (tendsto_const_nhds (x := J.value fun _ => H)).add (hlim.mul hv)
  rw [zero_mul,add_zero] at hI hJ
  apply le_of_tendsto_of_tendsto hI hJ
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hle : I.value (fun _ => m • A + K) ≤ J.value (fun _ => (m+c) • H) := by
    apply le_of_tendsto_of_tendsto (I.normalized _ (cartier_add (cartierNat ca _) ck)
      (absAddNef ht hk ha m))
      (J.normalized _ (cartierNat ch _) (absNat hh (by omega)))
    refine Eventually.of_forall (fun j => ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hc m j) (by positivity)) (by positivity)
  rw [add_smul,hᵤ m hm,hᵥ m hm] at hle
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < (m:ℝ)^(n+1))).mp hle

lemma freeRaise (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification T X) (ht : IsNormal T.S) (hq : IsHProjective T.toSpec)
    (hA : PullsTo a H A) (hk : 0 ≤ K) (cg : Cartier G) (hB : PushesTo a G B)
    (hg : ∀ x : T.S, ∃ t, IsSection G ⊤ 1 t ∧ GeneratesAt G 1 t x) (j l m : ℕ) :
    hZero (j • m • H) + hZero (j • m • H) ≤
      hZero (j • (m • A + (K + l • G))) + hZero (j • (m • H + -(l • B))) := by
  obtain ⟨s,hs,hs',_⟩ := avoiding ht cg hg ∅
  let u := a.pull.symm s
  have hu := (map_ne_zero a.pull.symm).mpr hs
  obtain ⟨E,hE,_⟩ := principalExists u hu
  choose F hF using fun Q => liftPrime a hx Q
  obtain ⟨t,ht',ht'',hf⟩ := avoiding ht cg hg ((E+B).support.image F)
  let v := a.pull.symm t
  have hv := (map_ne_zero a.pull.symm).mpr ht'
  have h0 (P : Prime X) : (ord P u : ℝ) + B P = 0 ∨ (ord P v : ℝ) + B P = 0 := by
    by_cases h : P ∈ (E+B).support
    · have h' := hf (F P) (Finset.mem_image.mpr ⟨P,h,rfl⟩)
      have ho := Resolution.ord_pull a hx (F P).val (by rw [hF,P.property]) v
      rw [show a.pull v = t from a.pull.apply_symm_apply t,hF] at ho
      rw [hB P (F P) (hF P),ord,ho] at h'
      exact Or.inr h'
    exact Or.inl (by rw [← hE.2]; exact Finsupp.notMem_support_iff.mp h)
  let r := j*l
  have hh (w : T.F) (hw : w ≠ 0) (h : IsSection G ⊤ 1 w) :
      IsSection (j • (K+l • G)) ⊤ 1 (a.pull (a.pull.symm w ^ r)) := by
    rw [map_pow,a.pull.apply_symm_apply]
    apply (sectionOrder (pow_ne_zero _ hw)).mpr
    intro P
    have h' := (sectionOrder hw).mp h P
    have hnn := mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) h'
    simp only [ord,r,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Finsupp.add_apply,
      Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul] at hnn ⊢
    linarith only [hnn,mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (show 0 ≤ K P from hk P)]
  rw [smul_add,smul_add j _ (-(l • B)),smul_neg,← sub_eq_add_neg,smul_smul j l B]
  refine twoSections hx hp a ht hq _ _ _ _ (pullsMultiple a (pullsMultiple a hA m) j)
    _ _ (pow_ne_zero r hu) (pow_ne_zero r hv) (hh s hs hs') (hh t ht' ht'') ?_
  intro P
  simp only [ord,r,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Finsupp.smul_apply,
    nsmul_eq_mul,← mul_add]
  rcases h0 P with h|h
  · exact Or.inl (mul_eq_zero_of_right _ h)
  exact Or.inr (mul_eq_zero_of_right _ h)

lemma freeLowerSlope (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification T X) (ht : IsNormal T.S) (hq : IsHProjective T.toSpec)
    (I : IntersectionForm T (n+1)) (J : IntersectionForm X (n+1))
    (hA : PullsTo a H A) (hh : AbsAmple H) (ch : Cartier H)
    (ha : AbsNef A) (ca : Cartier A) (hk : AbsAmple K) (ck : Cartier K)
    (hk' : 0 ≤ K) (cg : Cartier G) (cb : Cartier B) (hB : PushesTo a G B)
    (hg : ∀ x : T.S, ∃ t, IsSection G ⊤ 1 t ∧ GeneratesAt G 1 t x) (hn : AbsNef G) (l : ℕ) :
    (l:ℝ) * q J B H ≤ q I K A + (l:ℝ) * q I G A := by
  have ht₀ := topUpper hx hp a ht hq I J hA hh ch ha ca hk ck
  have cB := cartier_neg (cartierNat cb l)
  have cG := cartier_add ck (cartierNat cg l)
  obtain ⟨u,hu,hᵤ⟩ := valueShift I ha.1 (realCartier cG)
  obtain ⟨v,hv,hᵥ⟩ := valueShift J (realCartier ch) (realCartier cB)
  have hK : AbsAmple (K + l • G) := by rw [add_comm]; exact absAddNef ht hk hn _
  have hnn : 0 ≤ (n+1:ℕ) * q I (K+l • G) A + (n+1:ℕ) * q J (-(l • B)) H := by
    apply ge_of_tendsto (hu.add hv)
    filter_upwards [eventually_gt_atTop 0,eventuallyShift hx hh (realCartier cB)] with m hm hB'
    have hle : J.value (fun _ => m • H) + J.value (fun _ => m • H) ≤
        I.value (fun _ => m • A + (K+l • G)) + J.value (fun _ => m • H + -(l • B)) := by
      apply le_of_tendsto_of_tendsto
        ((J.normalized _ (cartierNat ch m) (absNat hh hm)).add
          (J.normalized _ (cartierNat ch m) (absNat hh hm)))
        ((I.normalized _ (cartier_add (cartierNat ca _) cG) (absAddNef ht hK ha m)).add
          (J.normalized _ (cartier_add (cartierNat ch _) cB) hB'))
      refine Eventually.of_forall (fun j => ?_)
      simp only [← add_div,← mul_add]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast freeRaise hx hp a ht hq hA hk' cg hB hg j l m)
          (by positivity)) (by positivity)
    rw [hᵤ m hm,hᵥ m hm,← Nat.cast_smul_eq_nsmul ℝ m H,
      scaleTop J (realCartier ch),← mul_add,← mul_add] at hle
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hle' := (mul_le_mul_iff_right₀ (pow_pos hm' (n+1))).mp hle
    change 0 ≤ u m + v m
    apply nonneg_of_mul_nonneg_right _ (inv_pos.mpr hm')
    linarith only [ht₀,hle']
  have hq : q J (-(l • B)) H = -(l:ℝ) * q J B H := by
    have hz := qLinear J (realCartier ch) (realCartier cb) (realCartier ch) (-(l:ℝ))
    have ha := qLinear J (realCartier ch) (realCartier cB) (realCartier ch) 1
    rw [neg_smul,Nat.cast_smul_eq_nsmul] at hz
    rw [one_smul,one_mul,hz] at ha
    exact (add_left_cancel ha).symm
  rw [hq,← Nat.cast_smul_eq_nsmul ℝ l G,
    qLinear I (realCartier ck) hn.1 ha.1,← mul_add] at hnn
  have h := nonneg_of_mul_nonneg_right hnn (by positivity)
  linarith

lemma freeLower (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification T X) (ht : IsNormal T.S) (hq : IsHProjective T.toSpec)
    (I : IntersectionForm T (n+1)) (J : IntersectionForm X (n+1))
    (hA : PullsTo a H A) (hh : AbsAmple H) (ch : Cartier H)
    (ha : AbsNef A) (ca : Cartier A) (cg : Cartier G) (cb : Cartier B)
    (hB : PushesTo a G B) (hg : ∀ x : T.S, ∃ t, IsSection G ⊤ 1 t ∧ GeneratesAt G 1 t x)
    (hn : AbsNef G) : q J B H ≤ q I G A := by
  obtain ⟨K,hk,hk'⟩ := effectiveAmple ht (overSpec T hq)
  have hK : AbsAmple K := ⟨specBase k,T.toSpec,
    inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),overSpec T hq,ampleOfCartier hk⟩
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt (q I K A / (q J B H - q I G A))
  have hlt := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
  linarith only [hlt, freeLowerSlope hx hp a ht hq I J hA hh ch ha ca hK hk.1 hk' cg cb hB hg hn m]

end BCHM.NV.Increment
end
