module

public import BCHM.Session3.ValValue
public import BCHM.Session3.ValRegular
public import BCHM.Session3.ValCenter
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! The change in discrepancy on subtracting a fixed real Cartier boundary. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {v : X.F → ℝ}

lemma Center.downstairs (a : Modification W X) {x : W.S}
    (h : Center W (v ∘ a.pull.symm) x) : Center X v (a.f x) := by
  intro t ht
  have hnn : a.f.stalkMap x t ≠ 0 := by
    intro he
    have hh := a.pull_stalk x t
    rw [he,map_zero] at hh
    exact (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero ht) hh.symm
  have hh := h _ hnn
  unfold germ at *
  rw [Function.comp_apply,a.pull_stalk, RingEquiv.symm_apply_apply,
    isUnit_map_iff (a.f.stalkMap x).hom] at hh
  exact hh

lemma Test.shift {K B B' : Divisor X} {d d' : ℝ}
    (h : Test K B v d) (hv : Weight X v) (hn : IsNormal X.S) (hd : RCartier (B'-B))
    (hV : Value v (B'-B) d') : Test K B' v (d-d') := by
  obtain ⟨T,hT,a,L,G,hL,hpush,hG,x,r,t,b,hx',hdim,hs,hval,he⟩ := h
  obtain ⟨y,V,m,u,f,hy,hV',hf,hD,hb⟩ := hval
  obtain ⟨z,U,n,w,g,hz,hU,hg,hdelta',hd'⟩ := hV
  rw [hv.center_unique hz (hy.downstairs a)] at hU
  obtain ⟨H,hH,_,_⟩ := pullbackExists hn hT.normal a _ hd
  have hp : PullsTo a (K+B') (G+H) := by
    simpa [add_assoc,add_sub_cancel] using pullbackLinear a _ _ _ _ hG hH 1
  refine ⟨T,hT,a,L,G+H,hL,hpush,hp,x,r,t,b-d',hx',hdim,hs,?_,by linarith⟩
  refine ⟨y,V ⊓ (a.f ⁻¹ᵁ U),m+n,Fin.append u (fun i => -w i),Fin.append f (fun i => a.pull (g i)),
    hy,⟨hV',hU⟩,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hf,hg]
  · intro P hP
    have eq : H P = ∑ i, w i * (ord P (a.pull (g i)) : ℝ) :=
      (hH P).unique ⟨U,n,w,g,hP.2,hg,hdelta',rfl⟩ hn
    rw [← sub_sub, Finsupp.sub_apply, hD P hP.1, eq, Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  · rw [hb,hd',Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]

lemma PairDiscrepancy.subtract {K B B' : Divisor X} {d d' : ℝ}
    (h : PairDiscrepancy K B v d) (hr : Regular X) (hV : Value v (B'-B) d') :
    PairDiscrepancy K B' v (d-d') := by
  have hv := h.2.1.1
  have hzero : Value v (0 : Divisor X) 0 := by
    obtain ⟨x,hx⟩ := h.2.1.2
    exact ⟨x,⊤,0,Fin.elim0,Fin.elim0,hx,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  have hneg : Value v (B-B') (-d') := by simpa using hzero.sub hv hV
  refine ⟨⟨h.1.1,h.1.2.1,hr.realCartier _⟩,h.2.1,?_,?_⟩
  · intro r hr'
    have hh := h.2.2.1 (show Test K B v (r- -d') from
      Test.shift hr' hv h.1.1 (hr.realCartier _) hneg)
    linarith
  · intro s hs
    suffices d ≤ s+d' by linarith
    apply h.2.2.2
    intro r hr'
    have hh := hs (show Test K B' v (r-d') from
      Test.shift hr' hv h.1.1 (hr.realCartier _) hV)
    linarith

variable {r d : ℝ}

lemma Center.rescale {x : X.S} (h : Center X v x) (hr : 0 < r) :
    Center X (fun f => r * v f) x := by
  intro t ht
  exact ⟨mul_nonneg hr.le (h _ ht).1, (mul_pos_iff_of_pos_left hr).trans (h _ ht).2⟩

lemma Value.rescale {D : Divisor X} (h : Value v D d) (hr : 0 < r) :
    Value (fun f => r * v f) D (r * d) := by
  obtain ⟨x,V,n,c,f,hx,hV,hf,hD,hd⟩ := h
  refine ⟨x,V,n,c,f,hx.rescale hr,hV,hf,hD,?_⟩
  rw [hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma Test.rescale {K B : Divisor X} (h : Test K B v d) (hr : 0 < r) :
    Test K B (fun f => r * v f) (r*d) := by
  obtain ⟨Y,hY,a,L,G,hL,hK,hG,x,n,t,b,hx,he,hm,hb,hd⟩ := h
  refine ⟨Y,hY,a,L,G,hL,hK,hG,x,n,t,r*b,hx.rescale hr,he,hm,hb.rescale hr,?_⟩
  rw [hd,mul_add,Finset.mul_sum]

lemma PairDiscrepancy.rescale {K B : Divisor X} (h : PairDiscrepancy K B v d)
    (hr : 0 < r) : PairDiscrepancy K B (fun f => r * v f) (r*d) := by
  obtain ⟨hs,⟨hw,x,hx⟩,hu,hl⟩ := h
  refine ⟨hs,⟨⟨by simp only [hw.1,mul_zero],fun c => by simp only [hw.2.1 c,mul_zero],?_,?_⟩,
    x,hx.rescale hr⟩,?_,?_⟩
  · intro f g hf hg
    simp only [hw.2.2.1 f g hf hg,mul_add]
  · intro f g hf hg hfg
    rw [← mul_min_of_nonneg _ _ hr.le]
    exact mul_le_mul_of_nonneg_left (hw.2.2.2 f g hf hg hfg) hr.le
  · intro s hs
    have h' := Test.rescale hs (inv_pos.mpr hr)
    simp only [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at h'
    exact (inv_mul_le_iff₀ hr).mp (hu h')
  · intro s hs
    apply (le_inv_mul_iff₀ hr).mp
    exact hl fun t ht => (le_inv_mul_iff₀ hr).mpr (hs (Test.rescale ht hr))

lemma PairDiscrepancy.shift_factorial {K B B' : Divisor X} {b : ℝ}
    (h : PairDiscrepancy K B v d) (hf : QFactorial X) (hV : Value v (B'-B) b) :
    PairDiscrepancy K B' v (d-b) := by
  have hv := h.2.1.1
  have hc := realCartierOfFactorial hf
  have hzero : Value v (0 : Divisor X) 0 := by
    obtain ⟨x,hx⟩ := h.2.1.2
    exact ⟨x,⊤,0,Fin.elim0,Fin.elim0,hx,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  have hneg : Value v (B-B') (-b) := by simpa using hzero.sub hv hV
  refine ⟨⟨h.1.1,h.1.2.1,hc _⟩,h.2.1,?_,?_⟩
  · intro s hs
    have h' := h.2.2.1 (show Test K B v (s- -b) from
      Test.shift hs hv h.1.1 (hc _) hneg)
    linarith
  · intro s hs
    suffices d ≤ s+b by linarith
    apply h.2.2.2
    intro t ht
    have h' := hs (show Test K B' v (t-b) from Test.shift ht hv h.1.1 (hc _) hV)
    linarith

lemma Value.boundary_smul {D : Divisor X} (h : Value v D d) (b : ℝ) :
    Value v (b • D) (b*d) := by
  obtain ⟨x,V,n,c,f,hx,hV,hf,hD,hd⟩ := h
  refine ⟨x,V,n,fun i => b*c i,f,hx,hV,hf,?_,?_⟩
  · intro P hP
    simp only [Finsupp.smul_apply,smul_eq_mul,hD P hP,Finset.mul_sum,mul_assoc]
  · simp only [hd,Finset.mul_sum,mul_assoc]

end BCHM.Graphs
end
end

/-! Existence of the centre on each projective birational model. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {v : X.F → ℝ}

lemma Weight.unit_iff (h : Weight X v) (x : h.ring) (hx : x.val ≠ 0) :
    IsUnit x ↔ v x = 0 := by
  refine ⟨h.unit_zero _, fun he => isUnit_iff_dvd_one.mpr ?_⟩
  have hi : x.val⁻¹ ∈ h.ring := by
    change 0 ≤ v x.val⁻¹
    rw [h.inverse,he,neg_zero]
  exact ⟨⟨_,hi⟩,Subtype.ext (mul_inv_cancel₀ hx).symm⟩

set_option maxHeartbeats 900000 in
lemma Weight.center_of_valuative_map (h : Weight X v) (e : W.F ≃+* X.F)
    (f : Spec (CommRingCat.of h.ring) ⟶ W.S)
    (hf : Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F)) ≫ f =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ W.S.fromSpecStalk (genericPoint W.S)) :
    Center W (v ∘ e) (f (IsLocalRing.closedPoint h.ring)) := by
  let x := f (IsLocalRing.closedPoint h.ring)
  have hx : genericPoint W.S ⤳ x := (genericPoint_spec W.S).specializes trivial
  let i : W.S.presheaf.stalk x ⟶ CommRingCat.of h.ring := Scheme.stalkClosedPointTo f
  let g : W.S.presheaf.stalk (genericPoint W.S) ⟶ CommRingCat.of X.F :=
    CommRingCat.ofHom e.toRingHom
  have he : i ≫ CommRingCat.ofHom (algebraMap h.ring X.F) =
      W.S.presheaf.stalkSpecializes hx ≫ g := by
    apply Spec.map_injective
    rw [← cancel_mono (W.S.fromSpecStalk x),Spec.map_comp_assoc,Spec.map_comp_assoc]
    exact ((congrArg (Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F)) ≫ ·)
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk f)).trans hf).trans
      (congrArg (Spec.map g ≫ ·)
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hx)).symm
  intro t ht
  have he' : (i t : h.ring).val = e (germ W x t) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) t
  have ht' : (i t : h.ring).val ≠ 0 :=
    he'.symm ▸ (map_ne_zero e).mpr (Scheme.algebraMap_functionField_ne_zero ht)
  have hnn : 0 ≤ v (i t : h.ring).val := (i t : h.ring).property
  change 0 ≤ v (e (germ W x t)) ∧ (0 < v (e (germ W x t)) ↔ _)
  rw [← he']
  refine ⟨hnn,?_⟩
  have hu : IsUnit (i t : h.ring) ↔ IsUnit t :=
    isUnit_map_iff (Scheme.stalkClosedPointTo f).hom t
  rw [← hu,h.unit_iff _ ht']
  exact ⟨fun hz => hz.ne', fun hz => hnn.lt_of_ne (Ne.symm hz)⟩

lemma Weight.pull (h : Weight X v) (a : Modification W X) :
    Weight W (v ∘ a.pull.symm) := by
  refine ⟨by simp [h.1],?_,?_,?_⟩
  · intro c
    let s := X.toSpec.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
    let x := genericPoint W.S
    have ht : a.f x ∈ (⊤ : X.S.Opens) := trivial
    have : Nonempty (a.f ⁻¹ᵁ (⊤ : X.S.Opens)) := ⟨⟨x, ht⟩⟩
    have h' := a.pull_stalk x (X.S.presheaf.germ ⊤ (a.f x) ht s)
    erw [a.f.germ_stalkMap_apply ⊤ x ht, X.S.algebraMap_germ_eq_germToFunctionField ht,
      W.S.algebraMap_germ_eq_germToFunctionField] at h'
    have he : a.pull (letI := X.scalars; algebraMap k X.F c) =
        (letI := W.scalars; algebraMap k W.F c) := by
      unfold Variety.scalars
      rw [← a.projective.2, Scheme.Hom.comp_appTop]
      exact h'.symm
    rw [Function.comp_apply,← he, RingEquiv.symm_apply_apply]
    exact h.2.1 _
  · intro f g hf hg
    simp only [Function.comp_apply,map_mul]
    exact h.2.2.1 _ _ ((map_ne_zero _).mpr hf) ((map_ne_zero _).mpr hg)
  · intro f g hf hg hfg
    simp only [Function.comp_apply,map_add]
    exact h.2.2.2 _ _ ((map_ne_zero _).mpr hf) ((map_ne_zero _).mpr hg)
      (by rw [← map_add]; exact (map_ne_zero _).mpr hfg)

lemma Centered.pull (h : Centered X v) (a : Modification W X) :
    Centered W (v ∘ a.pull.symm) := by
  obtain ⟨hv,x,hx⟩ := h
  obtain ⟨f,hf,hf'⟩ := hx.valuative_map hv
  have hp := isProper_of_isProjectiveMorphism a.f a.projective.1
  rw [IsProper.eq_valuativeCriterion] at hp
  have hex := ValuativeCriterion.existence hp.1.1.1
  let top : Spec (CommRingCat.of X.F) ⟶ W.S :=
    Spec.map (CommRingCat.ofHom a.pull.symm.toRingHom) ≫ W.S.fromSpecStalk (genericPoint W.S)
  have he : top ≫ a.f = Spec.map (CommRingCat.ofHom (algebraMap hv.ring X.F)) ≫ f := by
    rw [hf']
    unfold top
    rw [Category.assoc,a.generic,← Spec.map_comp_assoc]
    have eq : CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom a.pull.symm.toRingHom =
        𝟙 (CommRingCat.of X.F) := CommRingCat.hom_ext (RingHom.ext (fun t => a.pull.symm_apply_apply t))
    rw [eq,Spec.map_id,Category.id_comp]
  obtain ⟨g,hg,_⟩ := (hex { R := hv.ring, K := X.F,commSq := ⟨he⟩,.. }).exists_lift
  exact ⟨hv.pull a,_,hv.center_of_valuative_map a.pull.symm g hg⟩

end BCHM.Graphs
end
end

/-! Closedness of the space of centred weights on a proper model over an affine base. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {v : X.F → ℝ}

lemma isClosed_weight (X : Variety k) : IsClosed {v | Weight X v} := by
  let := X.scalars
  unfold Weight
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter
    ((isClosed_iInter fun c => isClosed_eq (continuous_apply _) continuous_const).inter
    (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun hf =>
      isClosed_iInter fun hg => isClosed_eq (continuous_apply _)
        ((continuous_apply f).add (continuous_apply g))
  · exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun hf =>
      isClosed_iInter fun hg => isClosed_iInter fun hfg => isClosed_le
        ((continuous_apply f).min (continuous_apply g)) (continuous_apply _)

lemma centered_of_affine_base (a : Modification X W) (ha : IsAffine W.S)
    [Nonempty (⊤ : W.S.Opens)] (h : Weight X v)
    (hs : ∀ s : Γ(W.S,⊤), 0 ≤ v (a.pull (algebraMap Γ(W.S,⊤) W.S.functionField s))) :
    Centered X v := by
  let g := (a.pull.toRingHom.comp (algebraMap Γ(W.S,⊤) W.S.functionField)).codRestrict h.ring hs
  let f : Spec (CommRingCat.of h.ring) ⟶ W.S :=
    Spec.map (CommRingCat.ofHom g) ≫ (isAffineOpen_top W.S).fromSpec
  have hp := isProper_of_isProjectiveMorphism a.f a.projective.1
  rw [IsProper.eq_valuativeCriterion] at hp
  have hex := ValuativeCriterion.existence hp.1.1.1
  have he : X.S.fromSpecStalk (genericPoint X.S) ≫ a.f =
      Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F)) ≫ f := by
    erw [a.generic, ← (isAffineOpen_top W.S).fromSpecStalk_eq_fromSpecStalk
      (x := genericPoint W.S) (Opens.mem_top _)]
    unfold IsAffineOpen.fromSpecStalk
    erw [← Spec.map_comp_assoc]
    unfold f
    erw [← Spec.map_comp_assoc]
    rfl
  obtain ⟨φ,hφ,_⟩ := (hex { R := h.ring, K := X.F,commSq := ⟨he⟩,.. }).exists_lift
  have hg : Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F)) ≫ φ =
      Spec.map (CommRingCat.ofHom (RingEquiv.refl X.F).toRingHom) ≫
        X.S.fromSpecStalk (genericPoint X.S) := by
    change _ = Spec.map (𝟙 X.S.functionField) ≫ _
    rw [Spec.map_id,Category.id_comp]
    exact hφ
  exact ⟨h,_,h.center_of_valuative_map (W := X) (RingEquiv.refl X.F) φ hg⟩

lemma isClosed_centered (a : Modification X W) (ha : IsAffine W.S) :
    IsClosed {v | Centered X v} := by
  have : Nonempty (⊤ : W.S.Opens) := ⟨genericPoint W.S,trivial⟩
  have he : {v | Centered X v} = {v | Weight X v} ∩
      ⋂ s : Γ(W.S,⊤), {v | 0 ≤ v (a.pull (algebraMap Γ(W.S,⊤) W.S.functionField s))} := by
    ext v
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h,x,hx⟩
      refine ⟨h,fun s => ?_⟩
      have hv := hx.nonneg h (a.f.stalkMap x (W.S.presheaf.germ ⊤ (a.f x) (Opens.mem_top _) s))
      unfold germ at hv
      rw [a.pull_stalk,W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _)] at hv
      exact hv
    · exact fun ⟨h,hs⟩ => centered_of_affine_base a ha h hs
  rw [he]
  exact (isClosed_weight X).inter (isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_apply _))

end BCHM.Graphs
end
end
